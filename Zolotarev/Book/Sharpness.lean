module
public import Zolotarev.Book.LatticeRound
public import Zolotarev.Book.Strict
@[expose] public section

/-! Sharpness and strictness from the two sides of the same inversion.
Only the general probability definitions and Fourier facts are needed. -/
noncomputable section
namespace Zolotarev.Book
open Filter Real Set Topology BerryEsseen

theorem sharp_upper : SharpUpperBound :=
  fun n hn => (fixedIndexUpperBound_iff_optimalConstant_le n hn _).mpr
    (zolotarev_strict n hn).le

theorem optimal_limit : OptimalConstantLimit := by
  obtain ⟨b,hb,hlim,hj⟩ := Lattice.rounded_sequence
  have hd := ((tendsto_const_nhds (x:=(1:ℝ))).add (hlim.pow 2)).const_mul (√(2*π))
  have hl := (Lattice.scaled_limit hb hlim).div hd (by positivity)
  have he : (1+optimalBias/3)/(√(2*π)*(1+optimalBias^2)) = esseenConstant := by
    have hh := target_square optimalBias
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hh
    rw [← hh,← target_eq]
    field_simp
  rw [he] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    ((eventually_gt_atTop 0).mono fun n hn => (zolotarev_strict n hn).le)
  filter_upwards [eventually_gt_atTop 0,hj] with n hn hh
  obtain ⟨j,hj⟩ := hh
  simp only [Pi.div_apply]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [Lattice.scaled_lower hn (hb n) hj]

theorem constant_optimal : ConstantOptimality := by
  constructor
  · rintro _ ⟨n,hn,rfl⟩
    exact (zolotarev_strict n hn).le
  intro c hc
  by_contra! h
  have ht : Tendsto optimalConstant atTop (𝓝 esseenConstant) := optimal_limit
  obtain ⟨n,hn,hh⟩ := ((eventually_gt_atTop 0).and (ht.eventually (lt_mem_nhds h))).exists
  exact hh.not_ge (hc ⟨n,hn,rfl⟩)

theorem full : FullManuscriptStatement := ⟨sharp_upper,constant_optimal,optimal_limit⟩

end Zolotarev.Book
