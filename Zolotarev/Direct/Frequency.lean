module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
@[expose] public section

/-! Regularity of the frequency parameter at the origin and a comparison
principle for singular first-order equations. -/
noncomputable section
namespace Zolotarev.Direct
open Real Set Filter Topology

def freq (w : ℝ) := 1-cos w/sinc w
def speed (w : ℝ) := w^2-freq w+(freq w)^2

@[simp] lemma freq_zero : freq 0 = 0 := by simp [freq]
@[simp] lemma freq_end : freq (π/2) = 1 := by simp [freq]

lemma sinc_positive {w : ℝ} (hw : w ∈ Icc 0 (π/2)) : 0 < sinc w := by
  apply Real.sinc_pos
  rw [abs_of_nonneg hw.1]
  linarith [hw.2,pi_pos]

lemma freq_range {w : ℝ} (hw : w ∈ Icc 0 (π/2)) : freq w ∈ Icc 0 1 := by
  have hp := sinc_positive hw
  have hc : 0 ≤ cos w := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hw.1,pi_pos],hw.2⟩
  have hh : cos w ≤ sinc w := by
    rcases hw.2.lt_or_eq with h|h
    · exact cos_le_sinc (by rw [abs_of_nonneg hw.1];exact h)
    · rw [h,cos_pi_div_two]; simpa [h] using hp.le
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa)),
    sub_le_self _ (div_nonneg hc hp.le)⟩

lemma freq_cont {w : ℝ} (hw : w ∈ Icc 0 (π/2)) : ContinuousAt freq w :=
  continuousAt_const.sub (continuous_cos.continuousAt.div continuous_sinc.continuousAt
    (sinc_positive hw).ne')

lemma dsinc {w : ℝ} (hw : w ∈ Ioc 0 (π/2)) :
    HasDerivAt sinc (-freq w*sinc w/w) w := by
  have hp := sinc_positive (Ioc_subset_Icc_self hw)
  have he := hw.1.ne'
  have hc : HasDerivAt (fun x => sin x / x) ((cos w*w-sin w*1)/w^2) w :=
    (hasDerivAt_sin w).fun_div (hasDerivAt_id' w) he
  have hu : -freq w*sinc w/w = (cos w*w-sin w*1)/w^2 := by
    unfold freq
    rw [neg_mul, sub_mul,div_mul_cancel₀ _ hp.ne',sinc_of_ne_zero he]
    field_simp
    ring
  rw [hu]
  exact hc.congr_of_eventuallyEq ((eventually_ne_nhds he).mono fun _ h => sinc_of_ne_zero h)

lemma dfreq {w : ℝ} (hw : w ∈ Ioc 0 (π/2)) :
    HasDerivAt freq (speed w/w) w := by
  have hp := sinc_positive (Ioc_subset_Icc_self hw)
  have he := hw.1.ne'
  unfold freq
  convert (((hasDerivAt_cos w).fun_div (dsinc hw) hp.ne').const_sub 1) using 1
  have hi : sin w = w*sinc w := by rw [sinc_of_ne_zero he,mul_div_cancel₀ _ he]
  simp only [speed,freq]
  rw [hi]
  field_simp
  ring

theorem barrier {g : ℝ → ℝ} (hc : ∀ w ∈ Icc 0 (π/2), ContinuousAt g w)
    (hz : g 0 = 0)
    (hd : ∀ w ∈ Ioc 0 (π/2), g w < 0 → ∃ d : ℝ, HasDerivAt g d w ∧ 0 < d)
    {w : ℝ} (hw : w ∈ Icc 0 (π/2)) : 0 ≤ g w := by
  by_contra! h
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hw.1)
    (show ContinuousOn g (Icc 0 w) from fun y hy =>
      (hc y ⟨hy.1,hy.2.trans hw.2⟩).continuousWithinAt)
  have hn := lt_of_le_of_lt (hm (right_mem_Icc.mpr hw.1)) h
  have hp : 0 < x := hx.1.lt_of_ne (by rintro rfl;linarith)
  obtain ⟨d,hder,hpos⟩ := hd x ⟨hp,hx.2.trans hw.2⟩ hn
  have ht : 0-x ∈ posTangentConeAt (Icc 0 w) x :=
    sub_mem_posTangentConeAt_of_segment_subset
      (by rw [segment_symm,segment_eq_Icc hx.1];exact Icc_subset_Icc_right hx.2)
  have hh : 0 ≤ (0-x)*d := by
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,smul_eq_mul] using!
      hm.isLocalMinOn.hasFDerivWithinAt_nonneg hder.hasDerivWithinAt ht
  exact (not_lt.mpr hh) (mul_neg_of_neg_of_pos (sub_neg.mpr hp) hpos)

end Zolotarev.Direct
