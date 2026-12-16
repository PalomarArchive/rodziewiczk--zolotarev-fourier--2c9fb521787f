module
public import Zolotarev.IID
@[expose] public section

/-!
Phase recovery for the iid sample, using the matched Bernoulli and the
first lattice frequency. The scale is period + λ times excess.
-/

noncomputable section
namespace Zolotarev.Phase

open MeasureTheory Match
open scoped Real

lemma power_cost {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n - y^n‖ ≤ n * ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : x^(n+1) - y^(n+1) = x * (x^n-y^n) + y^n*(x-y) := by ring
    rw [hh,Nat.cast_succ,add_mul,one_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hx).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg y) hy))

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)

include hm in
theorem binary_frequency :
    charFun (binary μ) (-(2*π*r μ)) = rot (p μ) := by
  have he (x : ℝ) : wave (-(2*π*r μ)) x = rot (-(r μ*x)) := by
    unfold wave rot
    congr 1
    push_cast
    ring
  have hz : r μ * a μ = q μ := mul_div_cancel₀ _ hm.r_pos.ne'
  have hy : r μ * b μ = p μ := mul_div_cancel₀ _ hm.r_pos.ne'
  have hp : rot (-q μ) = rot (p μ) := by
    have hh : -q μ + 1 = p μ := by linarith [hm.p_add_q]
    calc
      _ = rot (-q μ + 1) := by rw [rot_add,rot_one,mul_one]
      _ = _ := by rw [hh]
  rw [charFun_apply_real]
  change (∫ x, wave (-(2*π*r μ)) x ∂binary μ) = _
  rw [hm.binary_integral,he,he,hz,mul_neg,hy,neg_neg,hp,← add_smul,hm.p_add_q,one_smul]

include hm in
theorem raw_error (n : ℕ) (z : ℝ) :
    ‖rot (n * p μ + z) - ∫ x, rot (phaseVar (r μ) z x) ∂iid μ n‖ ≤
      n * (excess μ * (2*π*r μ)^3 / 6) := by
  let _ := hm.binary_prob
  rw [mean_rot,rot_add,rot_nat,← binary_frequency hm,mul_comm _ (rot z),
    ← mul_sub,norm_mul,rot_norm,one_mul,norm_sub_rev]
  apply (power_cost (norm_charFun_le_one _) (norm_charFun_le_one _) n).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he := hm.charFun_bound (-(2*π*r μ))
  rw [abs_neg,abs_of_pos (mul_pos (by positivity) hm.r_pos)] at he
  exact he

def period (μ : Measure ℝ) := 1 / r μ
def costScale (μ : Measure ℝ) (lam : ℝ) := period μ + lam * excess μ
def M (μ : Measure ℝ) (n : ℕ) (H : ℝ) := n * r μ ^ 2 + (H*r μ)^2
def bFee (μ : Measure ℝ) (n : ℕ) (H lam : ℝ) :=
  (2*π*r μ)^3 / 6 + 2*π*lam*r μ*Real.sqrt (M μ n H) / n
def cFee (μ : Measure ℝ) (n : ℕ) (H : ℝ) :=
  n * Real.sqrt n / (8*π^2 * budget (M μ n H) (H*r μ))

include hm in
theorem scale_pos {lam : ℝ} (hlam : 0 ≤ lam) : 0 < costScale μ lam :=
  add_pos_of_pos_of_nonneg (one_div_pos.mpr hm.r_pos)
    (mul_nonneg hlam hm.excess_nonneg)

include hm in
theorem phase_price {n : ℕ} (hn : 0 < n) (H : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    cFee μ n H *
      (max (2 * |Real.sin (π * (n * p μ + H*r μ))| - bFee μ n H lam * n * excess μ) 0)^2 ≤
    n * Real.sqrt n *
      ((∫ x, majorant ((H-S x) / costScale μ lam) ∂iid μ n) -
        (iid μ n).real {x | S x ≤ H}) := by
  let z := H*r μ
  let s := lam*r μ*excess μ
  have hs : 0 ≤ s := mul_nonneg (mul_nonneg hlam hm.r_pos.le) hm.excess_nonneg
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < n * r μ ^ 2 := mul_pos hn' (sq_pos_of_pos hm.r_pos)
  have hM : 0 < M μ n H := add_pos_of_pos_of_nonneg hp (sq_nonneg _)
  have hB : 0 < budget (M μ n H) z :=
    budget_pos hM (le_add_of_nonneg_left hp.le)
  obtain ⟨hl,hmn,hm₂⟩ := phase_moments hm n (r μ) z
  have hh := phase_cost hs (measurable_phaseVar (r μ) z) (hl.integrable (by norm_num))
    hl.integrable_sq hmn hM hm₂.le (raw_error hm n z)
  have hfee : n * (excess μ * (2*π*r μ)^3 / 6) + 2*π*s*Real.sqrt (M μ n H) =
      bFee μ n H lam * n * excess μ := by
    unfold s bFee
    field_simp
  have harg (x : Fin n → ℝ) :
      (1+s)⁻¹ * phaseVar (r μ) z x = (H-S x) / costScale μ lam := by
    have hu : costScale μ lam * r μ = 1+s := by
      unfold costScale period s
      rw [add_mul,one_div,inv_mul_cancel₀ hm.r_pos.ne']
      ring
    rw [← hu]
    unfold phaseVar z
    have hd := scale_pos hm hlam
    have hr := hm.r_pos
    field_simp
  have hev : {x : Fin n → ℝ | 0 ≤ phaseVar (r μ) z x} = {x | S x ≤ H} := by
    ext x
    change 0 ≤ H*r μ-r μ*S x ↔ S x ≤ H
    rw [sub_nonneg,mul_comm (r μ),mul_le_mul_iff_left₀ hm.r_pos]
  simp_rw [hfee,harg,hev] at hh
  unfold cFee
  rw [div_mul_eq_mul_div,div_le_iff₀ (show 0 < 8*π^2*budget (M μ n H) z by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ) * Real.sqrt n by positivity)).trans
    (le_of_eq (by ring))

end Zolotarev.Phase
