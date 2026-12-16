module
public import Zolotarev.PhaseCost
public import Mathlib.Probability.Moments.Variance
@[expose] public section

/-! The finite product model for the phase comparison. -/

noncomputable section
namespace Zolotarev.Phase

open MeasureTheory ProbabilityTheory Match
open scoped Real

def iid (μ : Measure ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

instance prob_iid {μ : Measure ℝ} [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (iid μ n) := by
  unfold iid
  infer_instance

def S {n : ℕ} (x : Fin n → ℝ) := ∑ i, x i

def phaseVar {n : ℕ} (r z : ℝ) (x : Fin n → ℝ) := z - r * S x

@[fun_prop] lemma measurable_S {n : ℕ} : Measurable (S (n := n)) :=
  Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)

@[fun_prop] lemma measurable_phaseVar {n : ℕ} (r z : ℝ) :
    Measurable (phaseVar (n := n) r z) :=
  measurable_const.sub (measurable_const.mul measurable_S)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)

include hm in
lemma iid_memLp (n : ℕ) : MemLp S 2 (iid μ n) := by
  have hp := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hm.int_sq
  exact memLp_finsetSum _ (fun i _ => hp.comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => μ) i))

include hm in
lemma mean_S (n : ℕ) : (∫ x, S x ∂iid μ n) = 0 := by
  have hi (i : Fin n) : Integrable (fun x : Fin n → ℝ => x i) (iid μ n) :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable hm.int_id
  unfold S
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i _
  have hp := measurePreserving_eval (fun _ : Fin n => μ) i
  have he := integral_map (f := fun x : ℝ => x) hp.aemeasurable measurable_id.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact he.symm.trans hm.mean

include hm in
lemma second_S (n : ℕ) : (∫ x, S x ^ 2 ∂iid μ n) = (n:ℝ) := by
  have hp := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hm.int_sq
  have hv := variance_sum_pi (μ := fun _ : Fin n => μ)
    (X := fun _ => fun x : ℝ => x) (fun _ => hp)
  have he : (∑ i : Fin n, fun (x : Fin n → ℝ) => x i) = S := by
    funext x
    simp only [Finset.sum_apply,S]
  rw [he] at hv
  change Var[S; iid μ n] = ∑ _ : Fin n, Var[(fun x : ℝ => x); μ] at hv
  rw [variance_eq_integral measurable_S.aemeasurable, mean_S hm] at hv
  have hid : Var[(fun x : ℝ => x); μ] = 1 := by
    rw [variance_eq_integral (X:=fun x : ℝ => x) measurable_id.aemeasurable, hm.mean]
    simpa using hm.second
  simpa [hid] using hv

include hm in
lemma phase_moments (n : ℕ) (u z : ℝ) :
    MemLp (phaseVar u z) 2 (iid μ n) ∧
    (∫ x, phaseVar u z x ∂iid μ n) = z ∧
    (∫ x, phaseVar u z x ^ 2 ∂iid μ n) = n*u^2 + z^2 := by
  have hl := iid_memLp hm n
  have hi := hl.integrable (by norm_num)
  refine ⟨(memLp_const z).sub (hl.const_mul u),?_,?_⟩
  · unfold phaseVar
    rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul,
      mean_S hm, integral_const,probReal_univ,one_smul,mul_zero,sub_zero]
  · have he (x : Fin n → ℝ) : phaseVar u z x ^ 2 = z^2 - 2*z*u*S x + u^2 * S x ^ 2 := by
      unfold phaseVar
      ring
    have hj : Integrable (fun x => z^2 - 2*z*u*S x) (iid μ n) :=
      (integrable_const _).sub (hi.const_mul _)
    simp_rw [he]
    rw [integral_add hj (hl.integrable_sq.const_mul _),
      integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul,integral_const_mul,
      mean_S hm, second_S hm,integral_const,probReal_univ,one_smul]
    ring

lemma rot_factor (u z x : ℝ) : rot (z-u*x) = rot z * wave (-(2*π*u)) x := by
  rw [sub_eq_add_neg,rot_add]
  unfold wave rot
  congr 2
  push_cast
  ring

lemma mean_rot (n : ℕ) (u z : ℝ) :
    (∫ x, rot (phaseVar u z x) ∂iid μ n) =
      rot z * charFun μ (-(2*π*u)) ^ n := by
  have he : charFun ((iid μ n).map S) (-(2*π*u)) = charFun μ (-(2*π*u)) ^ n := by
    have hh := congrFun (charFun_map_sum_pi_eq_prod (fun _ : Fin n => μ)) (-(2*π*u))
    simpa [iid,Finset.prod_apply] using! hh
  have hw : Measurable (wave (-(2*π*u))) := by unfold wave; fun_prop
  unfold phaseVar
  simp_rw [rot_factor]
  rw [integral_const_mul,← he,charFun_apply_real]
  exact congrArg (rot z * ·) (integral_map (μ := iid μ n)
    measurable_S.aemeasurable hw.aestronglyMeasurable).symm

end Zolotarev.Phase
