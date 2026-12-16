module
public import Zolotarev.Scale
public import Zolotarev.Energy
public import Mathlib.Analysis.Real.Pi.Bounds
public import BerryEsseen.Analysis.GaussianPhase
public import BerryEsseen.Probability.Reflection
@[expose] public section

/-! Elementary normal comparisons for one observation. -/
noncomputable section
namespace Zolotarev.Direct.Single
open Real Set MeasureTheory ProbabilityTheory Match Phase Frequency Truncation BerryEsseen

variable {P : ProbabilityMeasure ℝ} {x t : ℝ}

lemma at_zero : gaussianCDF 0 = 1/2 := by
  have he := gaussianCDF_neg 0
  rw [neg_zero] at he
  linarith

lemma normal_deriv (x : ℝ) :
    HasDerivAt (fun y => √(2*π)*gaussianCDF y) (exp (-(x^2/2))) x := by
  convert (hasDerivAt_gaussianCDF x).const_mul (√(2*π)) using 1
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,← mul_assoc]
  rw [mul_inv_cancel₀ (by positivity : √(2*π) ≠ 0),one_mul]
  congr 1
  ring

lemma positive (hx : x ∈ Icc (0:ℝ) (1/2)) : 1/2+x/3 ≤ gaussianCDF x := by
  let f (z : ℝ) := √(2*π)*gaussianCDF z - √(2*π)*z/3
  have hd (z : ℝ) : HasDerivAt f (exp (-(z^2/2))-√(2*π)/3) z := by
    convert (normal_deriv z).sub (((hasDerivAt_id' z).const_mul (√(2*π))).div_const 3) using 1
    simp
  have he : √(2*π) ≤ 21/8 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d2]⟩
  have hm : MonotoneOn f (Icc 0 (1/2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).hasDerivWithinAt) ?_
    intro z hz
    obtain ⟨hl,hu⟩ := interior_subset hz
    nlinarith [add_one_le_exp (-(z^2/2))]
  have hh := hm (left_mem_Icc.mpr (by norm_num)) hx hx.1
  dsimp only [f] at hh
  rw [at_zero] at hh
  apply le_of_mul_le_mul_left _ (show 0 < √(2*π) by positivity)
  linarith only [hh]

lemma exp_bound {u : ℝ} (hu : 0 ≤ u) : exp (-u) ≤ 1-u+u^2/2 := by
  let f (z : ℝ) := 1-z+z^2/2-exp (-z)
  have hd (z : ℝ) : HasDerivAt f (z-1+exp (-z)) z := by
    have hh := hasDerivAt_id' z
    convert (((hh.const_sub 1).add ((hh.pow 2).div_const 2)).sub (hh.neg.exp)) using 1
    simp
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt)
    (fun z => by rw [(hd z).deriv]; linarith [add_one_le_exp (-z)])
  have he := hm hu
  simp [f] at he
  linarith

lemma increment {a b k : ℝ} (hab : a ≤ b)
    (hk : ∀ z ∈ Icc a b, exp (-(z^2/2)) ≤ 1-k*z^2) :
    gaussianCDF b-gaussianCDF a ≤ 2/5*((b-a)-k/3*(b^3-a^3)) := by
  let f (z : ℝ) := (z-k/3*z^3)-√(2*π)*gaussianCDF z
  have hd (z : ℝ) : HasDerivAt f ((1-k*z^2)-exp (-(z^2/2))) z := by
    have h := hasDerivAt_id' z
    convert (h.sub ((h.pow 3).const_mul (k/3))).sub (normal_deriv z) using 1
    simp
    ring
  have hm : MonotoneOn f (Icc a b) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc _ _) (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).hasDerivWithinAt)
    (fun z hz => sub_nonneg.mpr (hk z (interior_subset hz)))
  have he := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp only [f] at he
  have hs : 5/2 ≤ √(2*π) := le_sqrt_of_sq_le (by linarith [pi_gt_d2])
  have hg : gaussianCDF a ≤ gaussianCDF b := measureReal_mono (Iic_subset_Iic.mpr hab)
  linarith only [he,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hg)]

lemma gaussian_cap (ht : t ∈ Icc (0:ℝ) 1) :
    2*gaussianCDF t-1 ≤ t/√(1+t^2) := by
  have hp := ht.1
  have hu : t^2 ≤ 1 := by nlinarith [ht.2]
  have hi := increment (k:=3/8) hp (by
    intro z hz
    have hz' : z^2 ≤ 1 := by nlinarith [hz.1,hz.2,ht.2]
    linarith only [exp_bound (u:=z^2/2) (by positivity),
      mul_le_mul_of_nonneg_right hz' (sq_nonneg z)])
  rw [at_zero] at hi
  apply le_trans (b:=t*(4/5-t^2/10)) (by linarith only [hi])
  have hh : √(1+t^2) ≤ 13/12+t^2/3 := by
    nlinarith only [sq_nonneg (√(1+t^2)-3/2),sq_sqrt (by positivity : 0 ≤ 1+t^2)]
  rw [le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_of_le_one_right hp
  apply (mul_le_mul_of_nonneg_left hh (show 0 ≤ 4/5-t^2/10 by linarith)).trans
  linarith only [sq_nonneg (1-t^2),hu]

end Zolotarev.Direct.Single
