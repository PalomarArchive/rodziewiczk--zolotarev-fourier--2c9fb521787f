module
public import Zolotarev.Energy
@[expose] public section

/-! Scale change and phase loss for the one-sided majorant. -/

noncomputable section
namespace Zolotarev.Phase

open MeasureTheory
open scoped Real

lemma rot_add (x y : ℝ) : rot (x+y) = rot x * rot y := by
  unfold rot
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma rot_nat (x : ℝ) (n : ℕ) : rot (n*x) = rot x ^ n := by
  unfold rot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma rot_one : rot 1 = 1 := by
  simp [rot]

lemma rot_lipschitz (x y : ℝ) : ‖rot x - rot y‖ ≤ 2*π * |x-y| := by
  have he : rot x - rot y = rot x * (1-rot (y-x)) := by
    rw [mul_sub,mul_one,← rot_add,add_sub_cancel]
  rw [he,norm_mul,rot_norm,one_mul,rot_difference]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_mul,abs_of_pos Real.pi_pos,abs_sub_comm y x,mul_assoc]

def budget (M z : ℝ) := M + (Real.sqrt M + z) / 4

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {M z a : ℝ}

lemma scaled_energy (ha : 0 ≤ a) (ha' : a ≤ 1) (x : ℝ) :
    energy (a*x) ≤ x^2 + (|x|+x)/4 := by
  have hs : (a*x)^2 ≤ x^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have he : max (a*x) 0 ≤ max x 0 := by
    rcases le_total 0 x with hx|hx
    · exact max_le_max (mul_le_of_le_one_left hx ha') le_rfl
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha hx)]
      exact le_max_right _ _
  unfold energy
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left hx] at he
    rw [abs_of_nonneg hx]
    linarith
  · rw [max_eq_right hx] at he
    rw [abs_of_nonpos hx]
    linarith

lemma energy_le (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hi : Integrable Z μ) (hi₂ : Integrable (fun ω => Z ω^2) μ)
    (hz : (∫ ω, Z ω ∂μ) = z) (hM : 0 < M) (hu : (∫ ω, Z ω ^ 2 ∂μ) ≤ M) :
    (∫ ω, energy (a * Z ω) ∂μ) ≤ budget M z := by
  have ha₂ : Integrable (fun ω => (a * Z ω)^2) μ := by
    simp_rw [mul_pow]
    exact hi₂.const_mul _
  have ht : Integrable (fun ω => |Z ω| + Z ω) μ := hi.abs.add hi
  have he : (∫ ω, energy (a * Z ω) ∂μ) ≤ ∫ ω, Z ω^2 + (|Z ω| + Z ω)/4 ∂μ :=
    integral_mono (energy_int (hi.const_mul _) ha₂) (hi₂.add (ht.div_const _))
      (fun ω => scaled_energy ha ha' _)
  rw [integral_add hi₂ (ht.div_const _),integral_div,integral_add hi.abs hi,hz] at he
  unfold budget
  linarith [Real.le_sqrt_of_sq_le (mean_abs_sq_le hi hi₂ hM hu)]

lemma scale_cost {s : ℝ} (hs : 0 ≤ s)
    (hm : Measurable Z) (hi : Integrable Z μ) (hi₂ : Integrable (fun ω => Z ω^2) μ)
    (hM : 0 < M) (hu : (∫ ω, Z ω ^ 2 ∂μ) ≤ M) :
    ‖(∫ ω, rot (Z ω) ∂μ) - ∫ ω, rot ((1+s)⁻¹ * Z ω) ∂μ‖ ≤ 2*π*s*Real.sqrt M := by
  let a := (1+s)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have he : a*(1+s) = 1 := inv_mul_cancel₀ (by positivity)
  have hk : 1-a = a*s := by linarith
  have ha' : a ≤ 1 := by nlinarith
  have ht : Integrable (fun ω => rot (a * Z ω)) μ := rot_int (measurable_const.mul hm)
  rw [← integral_sub (rot_int hm) ht]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ ω, 2*π*s * |Z ω| ∂μ := by
      apply integral_mono ((rot_int hm).sub ht).norm (hi.abs.const_mul _)
      intro ω
      refine (rot_lipschitz _ _).trans ?_
      rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha'),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hk.le.trans (mul_le_of_le_one_left hs ha')) (by positivity)) (abs_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (mean_abs_sq_le hi hi₂ hM hu))
        (by positivity)

lemma budget_pos {M z : ℝ} (hM : 0 < M) (hz : z^2 ≤ M) : 0 < budget M z := by
  have he := Real.le_sqrt_of_sq_le (x := -z) (by rwa [neg_sq] : (-z)^2 ≤ M)
  unfold budget
  linarith

theorem phase_cost {t s e : ℝ} (hs : 0 ≤ s)
    (hm : Measurable Z) (hi : Integrable Z μ) (hi₂ : Integrable (fun ω => Z ω^2) μ)
    (hz : (∫ ω, Z ω ∂μ) = z) (hM : 0 < M) (hu : (∫ ω, Z ω^2 ∂μ) ≤ M)
    (hc : ‖rot t - ∫ ω, rot (Z ω) ∂μ‖ ≤ e) :
    (max (2 * |Real.sin (π*t)| - (e + 2*π*s*Real.sqrt M)) 0)^2 ≤
      8*π^2 * budget M z * ((∫ ω, majorant ((1+s)⁻¹ * Z ω) ∂μ) -
        μ.real {ω | 0 ≤ Z ω}) := by
  let a := (1+s)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hB := budget_pos hM (z:=z) (by
    rw [← hz]
    exact (sq_le_sq.mpr ((abs_integral_le_integral_abs).trans
      (le_of_eq (abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))).symm))).trans
      (mean_abs_sq_le hi hi₂ hM hu))
  have ha₂ : Integrable (fun ω => (a * Z ω)^2) μ := by
    simp_rw [mul_pow]
    exact hi₂.const_mul _
  have hb := expected_slack (Y := fun ω => a * Z ω) (measurable_const.mul hm) (hi.const_mul a) ha₂ hB
    (energy_le ha.le ha' hi hi₂ hz hM hu)
  have he : {ω | 0 ≤ a*Z ω} = {ω | 0 ≤ Z ω} := by
    ext ω
    exact mul_nonneg_iff_of_pos_left ha
  rw [he] at hb
  apply le_trans _ hb
  apply pow_le_pow_left₀ (le_max_right _ _)
  apply max_le _ (norm_nonneg _)
  have ht := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (∫ ω, rot (a*Z ω) ∂μ) (rot t)
  have ht' := norm_sub_le_norm_sub_add_norm_sub (∫ ω, rot (a*Z ω) ∂μ)
    (∫ ω, rot (Z ω) ∂μ) (rot t)
  rw [rot_difference] at ht
  rw [norm_sub_rev (∫ ω, rot (a*Z ω) ∂μ) (∫ ω, rot (Z ω) ∂μ),
    norm_sub_rev (∫ ω, rot (Z ω) ∂μ) (rot t)] at ht'
  have hh := scale_cost hs hm hi hi₂ hM hu
  unfold a at *
  linarith

end Zolotarev.Phase
