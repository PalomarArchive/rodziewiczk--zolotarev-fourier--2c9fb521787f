module
public import Zolotarev.Book.Move
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

/-! The primitive survives restriction to any initial interval and any
positive change of scale. Its terminal value is nonpositive with this sign. -/
noncomputable section
namespace Zolotarev.Book
open Real Direct Set MeasureTheory

def heat (T w : ℝ) := exp (-(T*w^2))
def energyAt (b τ : ℝ) (n : ℕ) := n*(1-b^2)*τ^2/2
def potential (b τ T : ℝ) (w : ℝ) :=
  -(w*heat T w*primitive ratio b (freq (τ*w)))

lemma heat_pos (T w : ℝ) : 0 < heat T w := exp_pos _

lemma heat_cont (T : ℝ) : Continuous (heat T) := by
  unfold heat
  fun_prop

lemma heat_deriv (T w : ℝ) :
    HasDerivAt (heat T) (-(2*T*w)*heat T w) w := by
  convert ((hasDerivAt_pow 2 w).const_mul T).neg.exp using 1
  · rfl
  norm_num [heat,Pi.neg_apply]
  ring

lemma heat_eq {T b τ : ℝ} {n : ℕ} (hT : T = energyAt b τ n) (w : ℝ) :
    heat T w = normal b (τ*w)^n := by
  rw [hT,heat,normal,← exp_nat_mul]
  congr 1
  unfold energyAt
  ring

variable {b τ T d : ℝ} {n : ℕ}

lemma potential_deriv (hT : T = energyAt b τ n)
    (ht : 0 < τ) {w : ℝ} (hw : 0 < w) (h : τ*w ≤ π/2) :
    HasDerivAt (potential b τ T) ((charge b n (τ*w)-constantAt b)*heat T w) w := by
  have hf : HasDerivAt (fun x => freq (τ*x)) (speed (τ*w)/w) w := by
    convert (dfreq (show τ*w ∈ Ioc 0 (π/2) from ⟨mul_pos ht hw,h⟩)).comp w
      ((hasDerivAt_id' w).const_mul τ) using 1
    · rfl
    field_simp
  convert (((hasDerivAt_id' w).mul (heat_deriv T w)).mul
    ((deriv_primitive b _).comp w hf)).neg using 1
  · rfl
  simp only [charge,Pi.mul_apply,Function.comp_apply,hT,energyAt]
  field_simp
  ring

lemma potential_cont (b T : ℝ) (ht : 0 < τ) (hd : τ*d ≤ π/2) :
    ContinuousOn (potential b τ T) (Icc 0 d) := by
  intro w hw
  have hc : τ*w ∈ Icc 0 (π/2) :=
    ⟨mul_nonneg ht.le hw.1,(mul_le_mul_of_nonneg_left hw.2 ht.le).trans hd⟩
  have hf : ContinuousAt (fun x => freq (τ*x)) w :=
    (freq_cont hc).comp (continuousAt_const.mul continuousAt_id)
  exact (((continuousAt_id.mul (heat_cont T).continuousAt).mul
    ((deriv_primitive b _).continuousAt.comp hf)).neg).continuousWithinAt

lemma potential_nonpos (hb : b ∈ Icc (0:ℝ) (1/3)) (ht : 0 < τ)
    (hd : 0 < d) (h : τ*d ≤ π/2) (T : ℝ) : potential b τ T d ≤ 0 := by
  let a : Band := ⟨b,τ*d,hb,mul_pos ht hd,h⟩
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hd.le (heat_pos T d).le) a.p.f0)

lemma charge_cont (b : ℝ) (n : ℕ) (ht : 0 < τ) (hd : τ*d ≤ π/2) :
    ContinuousOn (fun w => charge b n (τ*w)) (Icc 0 d) := by
  intro w hw
  have hc : τ*w ∈ Icc 0 (π/2) :=
    ⟨mul_nonneg ht.le hw.1,(mul_le_mul_of_nonneg_left hw.2 ht.le).trans hd⟩
  have hf : ContinuousAt (fun x => freq (τ*x)) w :=
    (freq_cont hc).comp (continuousAt_const.mul continuousAt_id)
  apply ContinuousAt.continuousWithinAt
  unfold charge primitive primitiveD speed
  fun_prop

lemma heat_finite (T d : ℝ) : IntegrableOn (heat T) (Ioo 0 d) :=
  (heat_cont T).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma charge_finite (b T : ℝ) (n : ℕ) (ht : 0 < τ) (hd : τ*d ≤ π/2) :
    IntegrableOn (fun w => charge b n (τ*w)*heat T w) (Ioo 0 d) :=
  ((charge_cont b n ht hd).mul (heat_cont T).continuousOn).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

theorem charge_prefix (hb : b ∈ Icc (0:ℝ) (1/3)) (ht : 0 < τ)
    (hd : 0 < d) (h : τ*d ≤ π/2) (hT : T = energyAt b τ n) :
    (∫ w in Ioo (0:ℝ) d, charge b n (τ*w)*heat T w) ≤
      constantAt b * ∫ w in Ioo (0:ℝ) d, heat T w := by
  have hc := charge_finite b T n ht h
  have hg := (heat_finite T d).const_mul (constantAt b)
  have hi := hc.sub hg
  rw [← integrableOn_Icc_iff_integrableOn_Ioo] at hi
  have hh := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    hd.le (potential_cont b T ht h)
    (fun w hw => (potential_deriv hT ht hw.1
      ((mul_le_mul_of_nonneg_left hw.2.le ht.le).trans h)).hasDerivWithinAt)
    hi (fun _ _ => by simp only [Pi.sub_apply,sub_mul];exact le_rfl)
  rw [intervalIntegral.integral_of_le hd.le,integral_Ioc_eq_integral_Ioo,
    show potential b τ T 0 = 0 by simp [potential],sub_zero] at hh
  change (∫ w in Ioo (0:ℝ) d, charge b n (τ*w)*heat T w-constantAt b*heat T w) ≤ _ at hh
  rw [integral_sub hc hg,integral_const_mul] at hh
  exact sub_nonpos.mp (hh.trans (potential_nonpos hb ht hd h T))

end Zolotarev.Book
