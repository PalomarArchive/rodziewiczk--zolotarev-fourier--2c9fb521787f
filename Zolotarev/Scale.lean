module
public import Zolotarev.HighBand
@[expose] public section

/-!
A lower bound for the mean on each ray. These estimates give an
explicit cutoff for the four-summand high band.
-/

noncomputable section
namespace Zolotarev.Frequency

open MeasureTheory Match Phase Truncation Set
open scoped Real

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)

include hm in
lemma radius_le : r μ ≤ 1/2 := by
  nlinarith [hm.r_sq,congrArg (fun x : ℝ => x^2) hm.p_add_q,sq_nonneg (p μ - q μ)]

include hm in
lemma binary_identity : B μ * r μ = p μ^2 + q μ^2 := by
  unfold B
  rw [div_mul_cancel₀ _ hm.r_pos.ne']
  nlinarith only [congrArg (fun x : ℝ => x^2) hm.p_add_q]

include hm in
lemma binary_period : period μ = B μ + 2*r μ := by
  unfold B period
  have hr := hm.r_pos
  field_simp
  linarith [hm.r_sq]

include hm in
lemma binary_one : 1 ≤ B μ := by
  have hh : 2 ≤ period μ := by
    rw [period,le_div_iff₀ hm.r_pos]
    linarith [radius_le hm]
  linarith [binary_period hm,radius_le hm]

include hm in
lemma third_lower : B μ * r μ ≤ m μ * ρ μ := by
  have hu : Integrable (fun x => up x^3) μ := by
    refine hm.third.mono' (by unfold up; fun_prop) (Filter.Eventually.of_forall ?_)
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (up_nonneg x) _),← cube_split]
    exact le_add_of_nonneg_right (pow_nonneg (down_nonneg x) _)
  have hd : Integrable (fun x => down x^3) μ := by
    refine hm.third.mono' (by unfold down; fun_prop) (Filter.Eventually.of_forall ?_)
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (down_nonneg x) _),← cube_split]
    exact le_add_of_nonneg_left (pow_nonneg (up_nonneg x) _)
  have hc : (∫ x, up x^3 ∂μ) + (∫ x, down x^3 ∂μ) = ρ μ := by
    rw [← integral_add hu hd]
    simp_rw [cube_split]
    rfl
  have hp := square_expectation hm.int_down_sq hd hm.int_down
    (fun x => pow_nonneg (down_nonneg x) 3) down_nonneg
    (fun _ => le_of_eq (by ring)) hm.m_pos hm.mean_down.le
  have hq := square_expectation hm.int_up_sq hu hm.int_up
    (fun x => pow_nonneg (up_nonneg x) 3) up_nonneg
    (fun _ => le_of_eq (by ring)) hm.m_pos (le_refl _)
  rw [binary_identity hm,← hc,mul_add,add_comm]
  exact add_le_add hq hp

include hm in
theorem mean_lower : r μ / (1 + excess μ) ≤ m μ := by
  have hd := hm.excess_nonneg
  apply (div_le_iff₀ (by positivity)).mpr
  rw [excess]
  nlinarith only [third_lower hm,
    mul_nonneg (sub_nonneg.mpr (binary_one hm)) (sub_nonneg.mpr hm.m_le_r)]

def cutoff (μ : Measure ℝ) (lam : ℝ) := 2*m μ/(1-lam)

include hm in
lemma cutoff_identity {lam : ℝ} (hlam : lam < 1) :
    1-2*m μ/cutoff μ lam = lam := by
  have hp := hm.m_pos
  have hy : 0 < 1-lam := sub_pos.mpr hlam
  unfold cutoff
  field_simp
  ring

include hm in
theorem cutoff_criterion {lam C : ℝ} (hlam : lam < 1) (hC : 1 ≤ C)
    (hp : (1-lam)*max (p μ) (q μ) ≤ (r μ/(1+excess μ))^2)
    (hv : (1-lam)*C*(1+excess μ) ≤ 2*r μ^2) :
    B μ ≤ cutoff μ lam ∧ 2*max (p μ) (q μ)/m μ ≤ cutoff μ lam ∧
      C ≤ r μ * cutoff μ lam := by
  have hs := hm.excess_nonneg
  have hr := hm.r_pos
  have hm' := hm.m_pos
  have hl := sub_pos.mpr hlam
  have hu : C ≤ r μ * cutoff μ lam := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (show 2*(r μ/(1+excess μ))/(1-lam) ≤ cutoff μ lam from
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mean_lower hm) (by norm_num)) hl.le) hr.le)
    field_simp
    linarith
  refine ⟨?_,?_,hu⟩
  · have hb : B μ ≤ period μ := by linarith [binary_period hm]
    apply hb.trans
    rw [period,div_le_iff₀ hr]
    linarith
  · have he := hp.trans (pow_le_pow_left₀ (by positivity) (mean_lower hm) 2)
    unfold cutoff
    field_simp
    linarith

include hm in
theorem cutoff_four (hp : p μ ∈ Icc (0.324:ℝ) 0.49) (hd : excess μ ≤ 0.11) :
    B μ ≤ cutoff μ 0.74 ∧ 2*max (p μ) (q μ)/m μ ≤ cutoff μ 0.74 ∧
      3/2 ≤ r μ * cutoff μ 0.74 := by
  have hv : 0.324*0.676 ≤ r μ^2 := by
    rw [hm.r_sq,show q μ = 1 - p μ by linarith [hm.p_add_q]]
    nlinarith [hp.1,hp.2]
  have hu : max (p μ) (q μ) ≤ 0.676 :=
    max_le (by linarith [hp.2]) (by linarith [hm.p_add_q,hp.1])
  have he := hm.excess_nonneg
  refine cutoff_criterion hm (by norm_num) (by norm_num) ?_ (by linarith)
  apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1-0.74)).trans
  rw [div_pow,le_div_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ (show 0 ≤ 1+excess μ by positivity)
    (show 1+excess μ ≤ 1.11 by linarith) 2]

include hm in
theorem high_four (hp : p μ ∈ Icc (0.324:ℝ) 0.49) (hd : excess μ ≤ 0.11)
    {y : ℝ} (hy : y ∈ Icc (4*π/3) (2*π)) :
    ‖charFun μ (y*r μ)‖^2 ≤ ‖charFun (binary μ) (y*r μ)‖^2 +
      excess μ * (2*0.74*r μ^3*(2-2*Real.cos y-y*Real.sin y)) := by
  obtain ⟨hb,hR,hr⟩ := cutoff_four hm hp hd
  have hv := hm.r_pos
  have h₀ : 0 < y := lt_of_lt_of_le (by positivity) hy.1
  have hh : 2*π ≤ y*r μ*cutoff μ 0.74 := by
    linarith [mul_le_mul_of_nonneg_left hr h₀.le,hy.1]
  have he := tangent_bound hm hb hR (le_refl _) (by positivity)
    (show y ∈ Icc (4:ℝ) (2*π) from ⟨by linarith [hy.1,Real.pi_gt_d2],hy.2⟩) hh
  rw [cutoff_identity hm (by norm_num)] at he
  rw [binary_square hm,show y*r μ*period μ = y by unfold period; field_simp]
  apply he.trans
  unfold kernel tilt period
  exact le_of_eq (by field_simp; ring)

end Zolotarev.Frequency
