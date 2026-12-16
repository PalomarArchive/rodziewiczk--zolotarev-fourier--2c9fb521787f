module
public import Zolotarev.Direct.SingleGaussian
@[expose] public section

/-! A direct estimate for one observation. All event indicators are
closed on the left of the threshold. No continuity of the law is used. -/
noncomputable section
namespace Zolotarev.Direct.Single
open Real Set MeasureTheory ProbabilityTheory Match Phase Frequency Truncation BerryEsseen

variable {P : ProbabilityMeasure ℝ} {x t : ℝ}

lemma standard (hP : StandardizedLaw P) : Standard P :=
  ⟨hP.integrable_abs_cube,hP.mean_zero,hP.second_moment_one⟩

lemma event (P : ProbabilityMeasure ℝ) (x : ℝ) :
    Eval (P : Measure ℝ) (fun y => closed (x-y)) (closedCDF P x) := by
  have he : Measurable (fun y : ℝ => x-y) := by fun_prop
  refine ⟨closed_int he,?_⟩
  rw [mean_closed he,show {y : ℝ | 0 ≤ x-y}=Iic x by ext; simp]
  rfl

lemma moment (h : Standard P) : p P ^ 2 + q P ^ 2 ≤ Match.m P * ρ P :=
  (binary_identity h).symm.le.trans (third_lower h)

lemma upper (hP : StandardizedLaw P) (hx : 0 ≤ x) :
    closedCDF P x - gaussianCDF x ≤ 2/5 * ρ P := by
  have h := standard hP
  have hr : 1 ≤ ρ P := hP.thirdAbsoluteMoment_ge_one
  have hp := event P x
  rcases le_total x (1/2) with hu|hu
  · have hm : Eval (P : Measure ℝ) up (Match.m P) := Eval.given h.int_up
    have hs : Eval (P : Measure ℝ) (fun y => up y^2) (q P) := Eval.given h.int_up_sq
    have hv := ((Eval.one.scale (1+x/3)).sub (hm.scale (1/3))).add (hs.scale (1/36))
    have he := integral_mono hp.int hv.int (fun y => by
      change closed (x-y) ≤ (1+x/3)*1-1/3*up y+1/36*up y^2
      unfold closed
      split
      next hy =>
        have : up y ≤ x := max_le (by linarith) hx
        linarith [sq_nonneg (up y)]
      next => linarith [sq_nonneg (up y-6)])
    rw [hp.val,hv.val] at he
    have hq : q P ≤ 1 := by linarith [h.p_add_q,h.p_pos]
    have hb : 1/2 ≤ Match.m P*ρ P := by nlinarith [moment h,h.p_add_q,sq_nonneg (p P-q P)]
    apply le_of_mul_le_mul_right _ (show 0 < ρ P by linarith)
    linarith only [mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ ρ P),
      mul_le_mul_of_nonneg_right (positive ⟨hx,hu⟩) (by linarith : 0 ≤ ρ P),
      mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ ρ P),hb,sq_nonneg (ρ P-1),hr]
  have hg : gaussianCDF (1/2) ≤ gaussianCDF x := measureReal_mono (Iic_subset_Iic.mpr hu)
  have hc : closedCDF P x ≤ 1 := measureReal_le_one
  linarith [positive (x:=1/2) (by norm_num)]

lemma cantelli (h : Standard P) (ht : 0 ≤ t) :
    (1+t^2)*closedCDF P (-t) ≤ 1 := by
  have hv : Eval (P : Measure ℝ) (fun y => y^2) 1 := ⟨h.int_sq,h.second⟩
  have hy : Eval (P : Measure ℝ) (fun y => y) 0 := ⟨h.int_id,h.mean⟩
  have hf := (event P (-t)).scale ((1+t^2)^2)
  have hg := ((hv.scale (t^2)).sub (hy.scale (2*t))).add Eval.one
  have he := integral_mono hf.int hg.int (fun y => by
    change (1+t^2)^2 * closed (-t-y) ≤ t^2*y^2-2*t*y+1
    unfold closed
    split
    next =>
      have hh : 1+t^2 ≤ 1-t*y := by nlinarith
      linarith only [pow_le_pow_left₀ (by positivity) hh 2]
    next => linarith only [sq_nonneg (1-t*y)])
  rw [hf.val,hg.val] at he
  apply le_of_mul_le_mul_left _ (show 0 < 1+t^2 by positivity)
  linarith only [he]

lemma survival (h : Standard P) (ht : 0 ≤ t) :
    4/9 ≤ ρ P^2*(1-closedCDF P (-t)) := by
  have hm : Eval (P : Measure ℝ) up (Match.m P) := Eval.given h.int_up
  have hs : Eval (P : Measure ℝ) (fun y => up y^2) (q P) := Eval.given h.int_up_sq
  have hf := (hm.scale (2*(8/9)*ρ P)).sub (hs.scale ((8/9)^2))
  have hg := (Eval.one.sub (event P (-t))).scale (ρ P^2)
  have he := integral_mono hf.int hg.int (fun y => by
    change 2*(8/9)*ρ P*up y-(8/9)^2*up y^2 ≤ ρ P^2*(1-closed (-t-y))
    unfold closed
    split
    next hy => rw [up,max_eq_right (by linarith : y ≤ 0)]; ring_nf; exact le_rfl
    next => linarith only [sq_nonneg (ρ P-8/9*up y)])
  rw [hf.val,hg.val] at he
  apply le_trans _ he
  have hu := moment h
  rw [show p P = 1-q P by linarith [h.p_add_q]] at hu
  linarith only [hu,sq_nonneg (q P-11/18)]

lemma negative (hP : StandardizedLaw P) (ht : 0 ≤ t) :
    closedCDF P (-t)-gaussianCDF (-t) ≤ 2/5*ρ P := by
  have h := standard hP
  have hr : 1 ≤ ρ P := hP.thirdAbsoluteMoment_ge_one
  have he := cantelli h ht
  have hp : closedCDF P (-t) ≤ 1 := measureReal_le_one
  have hm := increment (k:=0) ht (fun z _ => by
    rw [zero_mul,sub_zero]
    exact exp_le_one_iff.mpr (by nlinarith))
  rw [at_zero] at hm
  rw [gaussianCDF_neg]
  rcases le_total t 1 with hu|hu
  · let u := √(1-closedCDF P (-t))
    have hq : u^2=1-closedCDF P (-t) := sq_sqrt (sub_nonneg.mpr hp)
    have hz : 2/3 ≤ ρ P*u := by
      have hh := survival h ht
      apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (sqrt_nonneg _))
      rw [mul_pow,hq]
      linarith
    have hu' : 0 < u := pos_of_mul_pos_right (by linarith : 0 < ρ P*u) (by linarith)
    have hv : t/√(1+t^2) ≤ u := by
      apply le_of_sq_le_sq _ hu'.le
      rw [div_pow,sq_sqrt (by positivity),hq,div_le_iff₀ (by positivity)]
      linarith only [he]
    have hg := (gaussian_cap ⟨ht,hu⟩).trans hv
    apply le_of_mul_le_mul_right _ hu'
    linarith only [mul_le_mul_of_nonneg_right hg hu'.le,hz,
      congrArg (fun z : ℝ => z*u) hq,mul_nonneg hu'.le (sq_nonneg (u-3/5)),
      sq_nonneg (u-3/5-1/70)]
  have hg : closedCDF P (-t) ≤ 1/(1+t^2) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact he
  rcases le_total t (5/4) with hx|hx
  · have hh : 1/(1+t^2) ≤ 9/10-2/5*t := by
      rw [div_le_iff₀ (by positivity)]
      have hs : 0 ≤ 1+t-4/5*(1+t^2) := by nlinarith
      linarith only [mul_nonneg (sub_nonneg.mpr hu) hs]
    linarith
  have hh : 1/(1+t^2) ≤ 2/5 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith [show gaussianCDF t ≤ 1 from measureReal_le_one]

theorem bound (hP : StandardizedLaw P) (x : ℝ) :
    closedCDF P x-gaussianCDF x ≤ 2/5*thirdAbsoluteMoment P := by
  rcases le_total 0 x with hx|hx
  · exact upper hP hx
  have he := negative hP (neg_nonneg.mpr hx)
  rw [neg_neg] at he
  exact he

end Zolotarev.Direct.Single
