module
public import Zolotarev.PhasePrice
@[expose] public section

/-!
The linear deficit and the quadratic phase cost can be minimized
together, including a prescribed lower bound for the deficit.
-/

noncomputable section
namespace Zolotarev.Phase

open MeasureTheory Match
open scoped Real

def price (a b C h : ℝ) :=
  if 2*C*b*h ≤ a then C*h^2 else a*h/b - a^2/(4*C*b^2)

theorem tangent {x₀ x y a b C t : ℝ}
    (hx : x₀ ≤ x) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (ht : 0 ≤ t) (ha : 2*C*b*t ≤ a) :
    a*x₀ + C*t*(2*max (y-b*x₀) 0 - t) ≤ a*x + C*(max (y-b*x) 0)^2 := by
  let w := max (y-b*x) 0
  have hw : max (y-b*x₀) 0 ≤ w + b*(x-x₀) := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (mul_nonneg hb (sub_nonneg.mpr hx)))
    have hh : y-b*x ≤ w := le_max_left _ _
    linarith
  change _ ≤ a*x + C*w^2
  linear_combination 2*C*t * hw + (x-x₀) * ha + C * sq_nonneg (w-t)

theorem minimize {x₀ x y a b C : ℝ}
    (hx : x₀ ≤ x) (ha : 0 ≤ a) (hb : 0 < b) (hC : 0 < C) :
    a*x₀ + price a b C (max (y-b*x₀) 0) ≤ a*x + C*(max (y-b*x) 0)^2 := by
  let h := max (y-b*x₀) 0
  have hh : 0 ≤ h := le_max_right _ _
  unfold price
  split
  next h₁ =>
    convert tangent (y := y) hx hb.le hC.le hh h₁ using 1
    unfold h
    ring
  next =>
    have ht : 0 ≤ a/(2*C*b) := by positivity
    have hu : 2*C*b*(a/(2*C*b)) ≤ a := by
      rw [mul_div_cancel₀ _ (by positivity : 2*C*b ≠ 0)]
    convert tangent (y := y) hx hb.le hC.le ht hu using 1
    field_simp
    ring

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)

include hm in
theorem fee_pos {n : ℕ} (hn : 0 < n) (H : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < bFee μ n H lam ∧ 0 < cFee μ n H := by
  have hr := hm.r_pos
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < n * r μ ^ 2 := by positivity
  have hM : 0 < M μ n H := add_pos_of_pos_of_nonneg hp (sq_nonneg _)
  have hB : 0 < budget (M μ n H) (H*r μ) :=
    budget_pos hM (le_add_of_nonneg_left hp.le)
  unfold bFee cFee
  constructor <;> positivity

include hm in
theorem comparison {n : ℕ} (hn : 0 < n) (H : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {a U x₀ : ℝ} (ha : 0 ≤ a) (hx : x₀ ≤ n * excess μ)
    (hu : a*(n*excess μ) + n * Real.sqrt n *
      ((∫ x, majorant ((H-S x) / costScale μ lam) ∂iid μ n) -
        (iid μ n).real {x | S x ≤ H}) ≤ U) :
    a*x₀ + price a (bFee μ n H lam) (cFee μ n H)
      (max (2 * |Real.sin (π * (n * p μ + H*r μ))| - bFee μ n H lam * x₀) 0) ≤ U := by
  obtain ⟨hb,hC⟩ := fee_pos hm hn H hlam
  refine (minimize hx ha hb hC).trans (le_trans ?_ hu)
  rw [← mul_assoc (bFee μ n H lam)]
  exact add_le_add_right (phase_price hm hn H hlam) _

end Zolotarev.Phase
