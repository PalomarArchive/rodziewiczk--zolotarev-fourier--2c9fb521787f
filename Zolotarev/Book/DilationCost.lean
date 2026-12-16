module
public import Zolotarev.Book.Dilation
@[expose] public section

/-! Bound the change of scale by a single weighted Gaussian integral.
Keep the factor 1−τ outside, including at the endpoint τ=1. -/
noncomputable section
namespace Zolotarev.Book
open Real Direct Set MeasureTheory

def weightOne (v : ℝ) := 1/3+v^2/2+7*v^4/72
def radiusCost (w : ℝ) := 2/3+weightOne (2*w/π)
def radTotal (τ T : ℝ) := ∫ w in Ioo (0:ℝ) (π/2), R (τ*w)*heat T w
def upperTotal (τ T : ℝ) := ∫ w in Ioo (0:ℝ) (π/2), upperR (τ*w)*heat T w

lemma upper_finite (τ T : ℝ) :
    IntegrableOn (fun w => upperR (τ*w)*heat T w) (Ioo 0 (π/2)) := by
  have hc : Continuous (fun w => upperR (τ*w)*heat T w) := by
    unfold upperR heat
    fun_prop (disch := exact pi_pos.ne')
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma radius_finite (T : ℝ) :
    IntegrableOn (fun w => radiusCost w*heat T w) (Ioo 0 (π/2)) := by
  have hc : Continuous (fun w => radiusCost w*heat T w) := by
    unfold radiusCost weightOne heat
    fun_prop (disch := exact pi_pos.ne')
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma radius_gap {τ : ℝ} (ht : τ ∈ Ioc (0:ℝ) 1) (w : ℝ) :
    upperR w-τ*upperR (τ*w) ≤ (1-τ)*radiusCost w := by
  have h : 0 ≤ (1-τ)^2*(2+τ)*(w/π)^2 := by have := ht.1; positivity
  have hh : 0 ≤ (1-τ)^2*(4+3*τ+2*τ^2+τ^3)*(w/π)^4 := by have := ht.1; positivity
  unfold upperR radiusCost weightOne
  rw [mul_div_assoc τ w π,mul_div_assoc (2:ℝ) w π]
  linarith only [h,hh]

lemma dilation_mono {τ T : ℝ} (ht : τ ∈ Ioc (0:ℝ) 1) (hT : 0 ≤ T) :
    radTotal 1 T-τ*radTotal τ T ≤ upperTotal 1 T-τ*upperTotal τ T := by
  let f (w : ℝ) := upperR w-R w
  have he (v : ℝ) (hv : v ∈ Ioc (0:ℝ) 1) (U : ℝ) :
      IntegrableOn (fun w => f (v*w)*heat U w) (Ioo 0 (π/2)) := by
    unfold f
    simp_rw [sub_mul]
    exact (upper_finite v U).sub (R_finite hv U)
  have hc := dilate_pos ht (by positivity : 0 ≤ π/2) hT
    (f := f) (fun _ hw => sub_nonneg.mpr (R_bounds ⟨hw.1,hw.2.le⟩).2) he
  have hx (v : ℝ) (hv : v ∈ Ioc (0:ℝ) 1) :
      (∫ w in Ioo (0:ℝ) (π/2), f (v*w)*heat T w) = upperTotal v T-radTotal v T := by
    unfold f radTotal upperTotal
    simp_rw [sub_mul]
    rw [integral_sub (upper_finite v T) (R_finite hv T)]
  have h1 := hx 1 ⟨zero_lt_one,le_rfl⟩
  simp only [one_mul] at h1
  rw [h1,hx τ ht] at hc
  linarith only [hc]

theorem dilation_bound {τ T : ℝ} (ht : τ ∈ Ioc (0:ℝ) 1) (hT : 0 ≤ T) :
    radTotal 1 T-τ*radTotal τ T ≤
    (1-τ)*(∫ w in Ioo (0:ℝ) (π/2), radiusCost w*heat T w) := by
  refine (dilation_mono ht hT).trans ?_
  unfold upperTotal
  rw [← integral_const_mul,← integral_sub (upper_finite 1 T) ((upper_finite τ T).const_mul τ),
    ← integral_const_mul]
  apply setIntegral_mono_on ((upper_finite 1 T).sub ((upper_finite τ T).const_mul τ))
    ((radius_finite T).const_mul _) measurableSet_Ioo
  intro w _
  simp only [one_mul,Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_right (radius_gap ht w) (heat_pos T w).le]

end Zolotarev.Book
