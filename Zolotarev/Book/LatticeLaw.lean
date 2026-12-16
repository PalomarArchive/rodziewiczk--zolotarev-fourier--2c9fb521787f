module
public import Zolotarev.Book.LatticeDCT
public import Zolotarev.Book.LatticeJump
public import Zolotarev.Book.NormalTail
public import Zolotarev.Direct.Single
public import BerryEsseen.Targets
@[expose] public section

/-! Any bias in the given interval is realized by a standardized law.
Read the jump against the definition of the fixed-index supremum. -/
noncomputable section
namespace Zolotarev.Book.Lattice
open Set Real Direct MeasureTheory BerryEsseen Match Phase

variable {b m : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {j : ℤ}

lemma realize {p₀ : ℝ} (hp : p₀ ∈ Ioo (0:ℝ) 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Standard μ ∧ p μ = p₀ := by
  let q₀ := 1-p₀
  let r₀ := √(p₀*q₀)
  have hh := hp.1
  have hq : 0 < q₀ := sub_pos.mpr hp.2
  have hr : 0 < r₀ := by unfold r₀; positivity
  have hr₂ : r₀^2 = p₀*q₀ := sq_sqrt (by positivity)
  have he : p₀+q₀ = 1 := by unfold q₀;ring
  let ν := ENNReal.ofReal p₀ • Measure.dirac (q₀/r₀) +
    ENNReal.ofReal q₀ • Measure.dirac (-(p₀/r₀))
  have hi (f : ℝ → ℝ) :
      (∫ x, f x ∂ν) = p₀*f (q₀/r₀) + q₀*f (-(p₀/r₀)) := by
    unfold ν
    rw [integral_add_measure (int_atom f _ _) (int_atom f _ _)]
    simp [integral_smul_measure, ENNReal.toReal_ofReal hh.le, ENNReal.toReal_ofReal hq.le]
  refine ⟨ν,?_,⟨(int_atom _ _ _).add_measure (int_atom _ _ _),?_,?_⟩,?_⟩
  · constructor
    simp [ν,Measure.add_apply,← ENNReal.ofReal_add hh.le hq.le,he]
  · rw [hi]
    ring
  · rw [hi]
    field_simp
    linarith only [hr₂,congrArg (fun x => p₀*q₀*x) he]
  · rw [p,hi]
    simp only [down,max_eq_right (neg_nonpos.mpr (div_pos hq hr).le),neg_neg,
      max_eq_left (div_pos hh hr).le]
    field_simp
    linarith only [hr₂]

lemma score_at_zero (h : Standard μ) (hn : 0 < n) :
    √(n:ℝ)*((iid μ n).real {x | S x ≤ 0}-1/2) ≤ optimalConstant n*ρ μ := by
  let P : ProbabilityMeasure ℝ := ⟨μ,inferInstance⟩
  have hP : StandardizedLaw P := ⟨h.third,h.mean,h.second⟩
  have he := (fixedIndexUpperBound_iff_optimalConstant_le n hn _).mpr le_rfl P hP 0
  have hs : 0 < √(n:ℝ) := by positivity
  have hh := closedCDF_normalizedSumLaw_raw P n hn 0
  rw [zero_div] at hh
  rw [cdfError,hh,Single.at_zero,le_div_iff₀ hs] at he
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hs.le).trans (by rw [mul_comm];exact he)

lemma mean_units (h : Standard μ) (hc : q μ-p μ = b) (he : m = n*(1-b^2)) :
    π*period μ*unitRate (m/2) = √(2*π)*√(n:ℝ) := by
  have hd : 0 < period μ := by linarith only [Joint.period_ge h]
  have hi : 1-b^2 = 4/period μ^2 := by rw [← hc,← skew_bias h,bias_norm,skew_span h]
  rw [he,hi]
  apply (sq_eq_sq₀ (mul_nonneg (by positivity) (by unfold unitRate;positivity))
    (by positivity)).mp
  rw [mul_pow,mul_pow,unitRate,div_pow,sq_sqrt (by positivity),
    sq_sqrt pi_pos.le,mul_pow,sq_sqrt (by positivity),sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  norm_num

lemma mean_weight (h : Standard μ) (hc : q μ-p μ = b) :
    ρ (binary μ) = period μ*(1+b^2)/2 := by
  rw [h.binary_ρ,B,period,← hc]
  have := h.r_pos
  field_simp
  linarith only [congrArg (fun x : ℝ => x^2) h.p_add_q]

theorem scaled_lower (hn : 0 < n) (hb : b ∈ Icc (0:ℝ) (1/6))
    (hj : n*((1-b)/2) = j) :
    scaled n b ≤ √(2*π)*optimalConstant n*(1+b^2) := by
  obtain ⟨ν,hp,h,he⟩ := realize
    (show (1-b)/2 ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [hb.1,hb.2])
  let _ := h.binary_prob
  have hc : q ν-p ν = b := by linarith only [he,h.p_add_q]
  have hj' : n*p ν = j := by rw [he,hj]
  rw [scaled,mul_assoc,undo_zoom hn hb,jump_eq h hc hj',variance]
  have hu := score_at_zero h.binary_standard hn
  rw [mean_weight h hc] at hu
  have hd : 0 < period ν := by linarith only [Joint.period_ge h]
  have hz := congrArg (fun x => x*((iid (binary ν) n).real {y | S y ≤ 0}-1/2))
    (mean_units h hc (show (n:ℝ)*(1-b^2) = n*(1-b^2) by rfl))
  apply le_of_mul_le_mul_left _ hd
  linarith only [hz,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ √(2*π))]

end Zolotarev.Book.Lattice
