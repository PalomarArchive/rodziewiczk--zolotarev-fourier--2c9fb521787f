module
public import Zolotarev.Book.Lobe
@[expose] public section

/-! A tangent supports sinc² to its left as soon as the left endpoint
is above it. This handles both the origin and half the midpoint. -/
noncomputable section
namespace Zolotarev.Book
open Real Set Direct

def lifted (v x : ℝ) := shape x + fall v*x

variable {a v w : ℝ}

lemma lifted_cont (v : ℝ) : Continuous (lifted v) :=
  shape_cont.add (continuous_const.mul continuous_id')

lemma lifted_deriv (v : ℝ) (hw : w ∈ Ioo 0 π) :
    HasDerivAt (lifted v) (fall v-fall w) w := by
  convert (shape_deriv hw).add ((hasDerivAt_id' w).const_mul (fall v)) using 1
  · rfl
  ring

lemma support_left (ha : 0 ≤ a) (hw : w ∈ Icc a v) (hv : v < π)
    (hs : lifted v v ≤ lifted v a) : lifted v v ≤ lifted v w := by
  rcases (ha.trans hw.1).eq_or_lt with h|h
  · rw [show w = a by linarith [hw.1]];exact hs
  rcases lt_or_ge (fall w) (fall v) with hh|hh
  · refine hs.trans (interior_le hw.1 (lifted_cont v).continuousOn ?_)
    intro x hx
    have hu := ha.trans_lt hx.1
    have ht := fall_between hu hx.2.le hw.2 hv
    have hl : fall x ≤ fall w := by
      exact (min_le_iff.mp ht).resolve_right (not_le.mpr hh)
    exact ⟨_,lifted_deriv v ⟨hu,hx.2.trans_le hw.2 |>.trans hv⟩,
      sub_nonneg.mpr (hl.trans hh.le)⟩
  apply interior_ge hw.2 (lifted_cont v).continuousOn
  intro x hx
  have ht := fall_between h hx.1.le hx.2.le hv
  rw [min_eq_right hh] at ht
  exact ⟨_,lifted_deriv v ⟨h.trans hx.1,hx.2.trans hv⟩,sub_nonpos.mpr ht⟩

lemma support_right (hv : v ∈ Ico (π/2) π) (hw : v ≤ w) :
    lifted v v ≤ lifted v w := by
  have hs : v ∈ Ioo 0 π := ⟨middle_mem.1.trans_le hv.1,hv.2⟩
  have hl : lifted v v ≤ lifted v (min w π) := by
    apply interior_le (le_min hw hv.2.le) (lifted_cont v).continuousOn
    intro x hx
    have hp := hx.2.trans_le (min_le_right _ _)
    exact ⟨_,lifted_deriv v ⟨hs.1.trans hx.1,hp⟩,
      sub_nonneg.mpr (fall_after hv hx.1.le hp.le)⟩
  rcases le_total w π with h|h
  · rwa [min_eq_left h] at hl
  rw [min_eq_right h,lifted,lifted,shape_pi] at hl
  unfold lifted
  linarith only [hl,shape_nonneg w,mul_le_mul_of_nonneg_left h (fall_pos hs).le]

lemma intercept (hv : 2 ≤ v) (hu : v < π) : lifted v v ≤ lifted v 0 := by
  have hs : v ∈ Ioo 0 π := ⟨by linarith,hu⟩
  have hh : 1+2*freq v ≤ v^2+(1-freq v)^2 := by
    nlinarith only [hv,sq_nonneg (freq v-2)]
  have he := mul_le_mul_of_nonneg_left hh (shape_nonneg v)
  rw [shape_formula hs] at he
  rw [lifted,lifted,shape_zero,mul_zero,add_zero,fall_formula hs,div_mul_cancel₀ _ hs.1.ne']
  linarith only [he]

theorem shape_support (hv : v ∈ Icc 2 π) (hw : 0 ≤ w) :
    shape v + fall v*(v-w) ≤ shape w := by
  rcases hv.2.eq_or_lt with he|hu
  · simpa [he] using shape_nonneg w
  have hh : lifted v v ≤ lifted v w := by
    rcases le_total w v with h|h
    · exact support_left le_rfl ⟨hw,h⟩ hu (intercept hv.1 hu)
    exact support_right ⟨by linarith [pi_lt_d2,hv.1],hu⟩ h
  unfold lifted at hh
  linarith only [hh]

end Zolotarev.Book
