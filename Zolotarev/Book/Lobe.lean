module
public import Zolotarev.Book.Elasticity
@[expose] public section

/-! No endpoint differentiability or explicit location of the maximum
is needed for the tangent comparisons. -/
noncomputable section
namespace Zolotarev.Book
open Set Real Direct

lemma interior_le {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  have he (x : ℝ) (hx : x ∈ interior (Icc a b)) :
      HasDerivAt f (deriv f x) x ∧ 0 ≤ deriv f x := by
    rw [interior_Icc] at hx
    obtain ⟨d,h₁,h₂⟩ := hd x hx
    rw [h₁.deriv]
    exact ⟨h₁,h₂⟩
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    (fun x hx => (he x hx).1.differentiableAt.differentiableWithinAt) (fun x hx => (he x hx).2)
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma interior_ge {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ d ≤ 0) : f b ≤ f a := by
  apply neg_le_neg_iff.mp
  apply interior_le (f:=fun x => -f x) h hc.neg
  intro x hx
  obtain ⟨d,h₁,h₂⟩ := hd x hx
  exact ⟨_,h₁.neg,neg_nonneg.mpr h₂⟩

lemma middle_mem : π/2 ∈ Ioo (0:ℝ) π := by constructor <;> linarith [pi_pos]
lemma middle_elasticity : elasticity (π/2) < 0 := by
  rw [elasticity,frequencyRatio,freq_end,div_one]
  nlinarith only [pi_pos,pi_lt_d2]

variable {u v w : ℝ}

lemma fall_increase (hu : 0 < u) (huv : u ≤ v) (hv : v < π) (hs : 0 ≤ elasticity v) :
    fall u ≤ fall v := by
  apply onSegment huv
  intro w hw
  have h : w ∈ Ioo 0 π := ⟨hu.trans_le hw.1,hw.2.trans_lt hv⟩
  exact ⟨_,fall_deriv h,div_nonneg (mul_nonneg (fall_pos h).le
    (hs.trans (elasticity_anti h ⟨hu.trans_le huv,hv⟩ hw.2))) h.1.le⟩

lemma fall_decrease (hu : u ∈ Ioo 0 π) (huv : u ≤ v) (hv : v ≤ π)
    (hs : elasticity u ≤ 0) : fall v ≤ fall u := by
  apply interior_ge huv (fun _ hw => (fall_cont (hu.1.trans_le hw.1)).continuousWithinAt)
  intro w hw
  have h : w ∈ Ioo 0 π := ⟨hu.1.trans hw.1,hw.2.trans_le hv⟩
  exact ⟨_,fall_deriv h,div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (fall_pos h).le
      ((elasticity_anti hu h hw.1.le).trans hs)) h.1.le⟩

lemma fall_between (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (hw : w < π) :
    min (fall u) (fall w) ≤ fall v := by
  have hv := hvw.trans_lt hw
  rcases le_total 0 (elasticity v) with hh|hh
  · exact min_le_of_left_le (fall_increase hu huv hv hh)
  exact min_le_of_right_le (fall_decrease ⟨hu.trans_le huv,hv⟩ hvw hw.le hh)

lemma fall_after (hu : u ∈ Ico (π/2) π) (huv : u ≤ v) (hv : v ≤ π) :
    fall v ≤ fall u := by
  have hp : u ∈ Ioo 0 π := ⟨middle_mem.1.trans_le hu.1,hu.2⟩
  exact fall_decrease hp huv hv ((elasticity_anti middle_mem hp hu.1).trans middle_elasticity.le)

lemma fall_div (hu : 0 < u) (huv : u ≤ v) (hv : v < π) :
    fall v/v ≤ fall u/u := by
  apply interior_ge (f:=fun x => fall x/x) huv (fun _ hw =>
    ((fall_cont (hu.trans_le hw.1)).div continuousAt_id
      (hu.trans_le hw.1).ne').continuousWithinAt)
  intro w hw
  have h : w ∈ Ioo 0 π := ⟨hu.trans hw.1,hw.2.trans hv⟩
  refine ⟨_,(fall_deriv h).fun_div (hasDerivAt_id' w) h.1.ne',?_⟩
  rw [div_mul_cancel₀ _ h.1.ne',mul_one]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (mul_le_of_le_one_right (fall_pos h).le (elasticity_le h))) (sq_nonneg _)

end Zolotarev.Book
