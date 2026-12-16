module
public import Zolotarev.Book.LatticeLaw
public import Zolotarev.Book.Raw
@[expose] public section

/-! Round up the expected number of successes so zero lies on the
lattice. Rounding enters quadratically through the optimal-bias identity. -/
noncomputable section
namespace Zolotarev.Book.Lattice
open Set Real BerryEsseen

variable {b : ℝ} {n : ℕ}

lemma round_up (hn : 7 ≤ n) :
    ∃ (b : ℝ) (j : ℤ), b ∈ Icc (0:ℝ) (1/6) ∧ n*((1-b)/2) = j ∧
      0 ≤ optimalBias-b ∧ (n:ℝ)*(optimalBias-b) ≤ 2 := by
  let x := (n:ℝ)*((1-optimalBias)/2)
  let k := ⌈x⌉₊
  let b := 1-2*(k:ℝ)/n
  have hn' : 7 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hlo : (1:ℝ)/7 ≤ optimalBias := by
    linarith only [opt_eq,opt_range.1,
      mul_le_mul_of_nonneg_left opt_range.2.le opt_range.1.le]
  have hx : 0 ≤ x := mul_nonneg hp.le (by linarith [opt_range.2])
  have hk : k ≤ n/2 := by
    apply Nat.ceil_le.mpr
    have hc : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    unfold x
    linarith only [hc,hn',mul_le_mul_of_nonneg_left hlo hp.le]
  have hk' : 2*(k:ℝ) ≤ n := by exact_mod_cast (show 2*k ≤ n by omega)
  have he : (n:ℝ)*((1-b)/2) = k := by unfold b;field_simp;ring
  have hu : b ≤ optimalBias := by
    have h : x ≤ k := Nat.le_ceil _
    unfold x at h
    apply le_of_mul_le_mul_left _ hp
    linarith only [he,h]
  have hg : 0 ≤ b := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hk'))
  refine ⟨b,k,⟨hg,hu.trans opt_range.2.le⟩,by simpa using he,?_⟩
  have hd : (n:ℝ)*(optimalBias-b) ≤ 2 := by
    have h : (k:ℝ) < x+1 := Nat.ceil_lt_add_one hx
    unfold x at h
    linarith only [he,h]
  exact ⟨sub_nonneg.mpr hu,hd⟩

open Filter Topology

theorem rounded_sequence :
    ∃ b : ℕ → ℝ, (∀ n, b n ∈ Icc (0:ℝ) (1/6)) ∧ Tendsto b atTop (𝓝 optimalBias) ∧
      ∀ᶠ n : ℕ in atTop, ∃ j : ℤ, (n:ℝ)*((1-b n)/2) = j := by
  have hh (n : ℕ) : ∃ (c : ℝ) (j : ℤ), c ∈ Icc (0:ℝ) (1/6) ∧
      (7 ≤ n → (n:ℝ)*((1-c)/2) = j) ∧ 0 ≤ optimalBias-c ∧ (n:ℝ)*(optimalBias-c) ≤ 2 := by
    by_cases hn : 7 ≤ n
    · obtain ⟨c,j,hc,hj,h⟩ := round_up hn
      exact ⟨c,j,hc,fun _ => hj,h⟩
    exact ⟨optimalBias,0,⟨opt_range.1.le,opt_range.2.le⟩,fun h => (hn h).elim,by simp⟩
  choose b j hb hj hlow hhigh using hh
  refine ⟨b,hb,?_,(eventually_ge_atTop 7).mono (fun n hn => ⟨j n,hj n hn⟩)⟩
  have hi := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x:=optimalBias)).sub hi
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun n => sub_nonneg.mp (hlow n))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact sub_le_comm.mp ((le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    (by rw [mul_comm];exact hhigh n))

end Zolotarev.Book.Lattice
