module
public import Zolotarev.Majorant
@[expose] public section

/-!
Expected slack via a product inequality. No random quantity occurs in
a denominator, so an atom at the threshold is permitted.
-/

noncomputable section
namespace Zolotarev.Phase

open MeasureTheory
open scoped Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma young_product {f g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (hf : f^2 ≤ g*h) (u : ℝ) :
    2*u*f ≤ u^2*h + g := by
  apply le_of_sq_le_sq _ (by positivity)
  linear_combination 4*u^2 * hf + sq_nonneg (u^2*h - g)

lemma square_expectation {f g h : Ω → ℝ} {M : ℝ}
    (hi : Integrable f μ) (hj : Integrable g μ) (hk : Integrable h μ)
    (hg : ∀ ω, 0 ≤ g ω) (hh : ∀ ω, 0 ≤ h ω)
    (hf : ∀ ω, f ω ^ 2 ≤ g ω * h ω)
    (hM : 0 < M) (hu : (∫ ω, h ω ∂μ) ≤ M) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ M * ∫ ω, g ω ∂μ := by
  let u := (∫ ω, f ω ∂μ) / M
  have hc : (∫ ω, 2*u*f ω ∂μ) ≤ ∫ ω, u^2*h ω + g ω ∂μ :=
    integral_mono (hi.const_mul _) ((hk.const_mul _).add hj)
      (fun ω => young_product (hg ω) (hh ω) (hf ω) u)
  rw [integral_const_mul, integral_add (hk.const_mul _) hj, integral_const_mul] at hc
  have he : 2*u*(∫ ω, f ω ∂μ) ≤ u^2*M + ∫ ω, g ω ∂μ :=
    hc.trans (add_le_add_left (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) _)
  unfold u at he
  field_simp at he
  linarith

variable [IsProbabilityMeasure μ]

lemma mean_abs_sq_le {f : Ω → ℝ} {M : ℝ} (hi : Integrable f μ)
    (hi₂ : Integrable (fun ω => f ω^2) μ) (hM : 0 < M) (hu : (∫ ω, f ω ^ 2 ∂μ) ≤ M) :
    (∫ ω, |f ω| ∂μ)^2 ≤ M := by
  simpa using square_expectation hi.abs (integrable_const (1:ℝ)) hi₂
    (fun _ => zero_le_one) (fun _ => sq_nonneg _) (fun _ => by simp) hM hu

lemma rot_int {Y : Ω → ℝ} (hy : Measurable Y) : Integrable (fun ω => rot (Y ω)) μ :=
  (integrable_const 1).mono' (continuous_rot.measurable.comp hy).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (rot_norm _).le)

lemma gap_int {Y : Ω → ℝ} (hy : Measurable Y) : Integrable (fun ω => gap (Y ω)) μ := by
  apply (integrable_const 1).mono' (measurable_gap.comp hy).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (gap_bounds _).1]
  exact (gap_bounds _).2

lemma closed_int {Y : Ω → ℝ} (hy : Measurable Y) : Integrable (fun ω => closed (Y ω)) μ := by
  apply (integrable_const 1).mono' (measurable_closed.comp hy).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  simp only [Function.comp_apply,closed]
  split <;> simp

omit [IsProbabilityMeasure μ] in
lemma mean_closed {Y : Ω → ℝ} (hy : Measurable Y) :
    (∫ ω, closed (Y ω) ∂μ) = μ.real {ω | 0 ≤ Y ω} := by
  let s := {ω | 0 ≤ Y ω}
  have hs : MeasurableSet s := measurableSet_le measurable_const hy
  have he : (fun ω => closed (Y ω)) = s.indicator (fun _ => (1:ℝ)) := by
    funext ω
    simp [closed,s,Set.indicator]
  rw [he, integral_indicator hs, setIntegral_const,smul_eq_mul,mul_one]

omit [IsProbabilityMeasure μ] in
lemma energy_int {Y : Ω → ℝ} (hi : Integrable Y μ)
    (hi₂ : Integrable (fun ω => Y ω^2) μ) : Integrable (fun ω => energy (Y ω)) μ :=
  hi₂.add (hi.pos_part.div_const _)

theorem expected_slack {Y : Ω → ℝ} {M : ℝ}
    (hy : Measurable Y) (hi : Integrable Y μ) (hi₂ : Integrable (fun ω => Y ω^2) μ)
    (hM : 0 < M) (hu : (∫ ω, energy (Y ω) ∂μ) ≤ M) :
    ‖1 - ∫ ω, rot (Y ω) ∂μ‖^2 ≤ 8*π^2 * M *
      ((∫ ω, majorant (Y ω) ∂μ) - μ.real {ω | 0 ≤ Y ω}) := by
  have hf : Integrable (fun ω => 1 - rot (Y ω)) μ :=
    (integrable_const _).sub (rot_int hy)
  have he := square_expectation hf.norm ((gap_int hy).const_mul (8*π^2))
    (energy_int hi hi₂) (fun ω => mul_nonneg (by positivity) (gap_bounds _).1)
    (fun ω => energy_nonneg _) (fun ω => slack _) hM hu
  rw [integral_const_mul] at he
  have hn := norm_integral_le_integral_norm (μ := μ) (fun ω => 1 - rot (Y ω))
  rw [integral_sub (integrable_const _) (rot_int hy),integral_const,probReal_univ,one_smul] at hn
  have hm : (∫ ω, majorant (Y ω) ∂μ) =
      μ.real {ω | 0 ≤ Y ω} + ∫ ω, gap (Y ω) ∂μ := by
    unfold majorant
    rw [integral_add (closed_int hy) (gap_int hy), mean_closed hy]
  rw [hm,add_sub_cancel_left]
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (he.trans ?_)
  exact le_of_eq (by ring)

end Zolotarev.Phase
