module
public import Zolotarev.Book.Density
@[expose] public section

/-! Scale by D before integration. The identity Dξ=2 removes one copy
of ξ on the low band, and Dτ=ℓ accounts for the mirror error. -/
noncomputable section
namespace Zolotarev.Book.Law
open Set Real Direct MeasureTheory BerryEsseen

variable (s : Law) {n : ℕ} {w : ℝ}

lemma low_bill (hw : w ∈ Ioo 0 (π/2)) (hn : 2 ≤ n) :
    s.D*(‖prawitzKernelK2 (w/π)‖*‖s.source w^n-s.model w^n‖) ≤ s.lowBill n w := by
  let c := curve bend (s.ξ^2) (n-1) w+coinCurve n (s.ξ^2) w
  have hc : 0 ≤ c := add_nonneg (by unfold curve; positivity) (coinCurve_pos _ _ _)
  have he := mul_le_mul_of_nonneg_left (s.replace_low hw hn) (norm_nonneg (prawitzKernelK2 (w/π)))
  refine (mul_le_mul_of_nonneg_left he s.Dpos.le).trans ?_
  have h := mul_le_mul_of_nonneg_left (left_kernel hw) (mul_nonneg
    (mul_nonneg (mul_nonneg s.cost_ge (s.Tpos hn).le) (sq_nonneg w)) hc)
  have ha := congrArg (fun x => x*‖prawitzKernelK2 (w/π)‖*s.cost*s.T n*w^3*c) s.Dxi
  unfold c T at h ha
  unfold lowBill costDensity T lowWeight
  linarith only [h,ha]

lemma high_bill (hw : w ∈ Ioo 0 (π/2)) (hn : 2 ≤ n) :
    s.D*(‖prawitzKernelK2 (1-w/π)‖*(‖s.source (π-w)^n‖-‖s.model w^n‖)) ≤ s.highBill n w := by
  rw [norm_pow,norm_pow]
  let c := curve bend (s.ξ^2) (n-2) w
  have hc : 0 ≤ c := by unfold c curve; positivity
  have hi := hw.1
  have hh := s.Tpos hn
  have hd := (discount_mem s.scale_range).1
  have ht := sub_nonneg.mpr s.tau_range.2
  have h := mul_le_mul_of_nonneg_left (s.replace_high hw hn)
    (norm_nonneg (prawitzKernelK2 (1-w/π)))
  refine (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right (high_kernel hw)
      (mul_nonneg (by positivity) hc))) s.Dpos.le).trans_eq ?_
  unfold highBill costDensity highWeight
  rw [← s.Dtau]
  ring1

lemma model_bill (hw : w ∈ Ioo 0 (π/2)) (hn : 2 ≤ n) :
    s.D*folded (w/π) (heat (s.T n) w) (s.model w^n) ≤ s.modelBill n w := by
  refine (mul_le_mul_of_nonneg_left (s.folded_model hw hn) s.Dpos.le).trans_eq ?_
  unfold modelBill
  rw [one_mul,← s.Dtau]
  ring1

theorem pointwise (hw : w ∈ Ioo 0 (π/2)) (hn : 2 ≤ n) :
    s.D*jointFold w (heat (s.T n) w) (s.source w^n) (s.source (π-w)^n) ≤ s.bill n w := by
  have he := mul_le_mul_of_nonneg_left
    (jointFold_le w (heat (s.T n) w) (s.source w^n) (s.source (π-w)^n)
      (s.model w^n)) s.Dpos.le
  rw [mul_add,mul_add] at he
  exact he.trans (add_le_add (add_le_add (s.model_bill hw hn)
    (s.low_bill hw hn)) (s.high_bill hw hn))

end Zolotarev.Book.Law
