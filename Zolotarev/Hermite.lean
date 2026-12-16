module
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
A one-sided Hermite lower bound on the positive ray. The quadratic
passes through the origin and is tangent at an arbitrary positive knot.
The derivative of the error at the origin has the needed sign too.
-/

noncomputable section
namespace Zolotarev.Match

open Set

lemma convex_derivative {f g h : ℝ → ℝ}
    (h₁ : ∀ x, HasDerivAt f (g x) x)
    (h₂ : ∀ x, HasDerivAt g (h x) x) (h₃ : ∀ x, 0 ≤ h x) :
    ConvexOn ℝ univ f := by
  have he : deriv f = g := funext fun x => (h₁ x).deriv
  apply convexOn_of_deriv2_nonneg' convex_univ
  · exact (show Differentiable ℝ f from fun x => (h₁ x).differentiableAt).differentiableOn
  · rw [he]
    exact (show Differentiable ℝ g from fun x => (h₂ x).differentiableAt).differentiableOn
  · intro x _
    change 0 ≤ deriv (deriv f) x
    rw [he, (h₂ x).deriv]
    exact h₃ x

private lemma error_nonneg {z : ℝ} (hz : 0 < z) {r d : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt r (d x) x) (hc : ConvexOn ℝ univ d)
    (h₀ : r 0 = 0) (h₁ : r z = 0) (h₂ : d z = 0) :
    0 ≤ d 0 ∧ ∀ x : ℝ, 0 ≤ x → 0 ≤ r x := by
  have hr : Continuous r := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨c,⟨hc₀,hcz⟩,hdc⟩ := exists_hasDerivAt_eq_zero (f' := d) hz hr.continuousOn
    (h₀.trans h₁.symm) (fun x _ => hd x)
  have hlo (x : ℝ) (hx : x < c) : 0 ≤ d x := by
    have hh := hc.slope_mono_adjacent (mem_univ _) (mem_univ _) hx hcz
    rw [hdc, h₂, sub_zero, zero_div] at hh
    linarith [(div_le_iff₀ (sub_pos.mpr hx)).mp hh]
  have hhi (x : ℝ) (hx : z < x) : 0 ≤ d x := by
    have hh := hc.slope_mono_adjacent (mem_univ _) (mem_univ _) hcz hx
    rw [hdc, h₂, sub_zero, zero_div, sub_zero] at hh
    linarith [(le_div_iff₀ (sub_pos.mpr hx)).mp hh]
  have hmid (x : ℝ) (hx : x ∈ Icc c z) : d x ≤ 0 := by
    have hh := hc.le_on_segment (mem_univ c) (mem_univ z) (x := c) (y := z) (z := x)
    rw [segment_eq_Icc hcz.le, hdc, h₂, max_self] at hh
    exact hh hx
  refine ⟨hlo 0 hc₀, ?_⟩
  intro x hx
  by_cases hx₁ : x ≤ c
  · have hm : MonotoneOn r (Icc 0 c) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 c) hr.continuousOn
        (fun y _ => (hd y).hasDerivWithinAt)
      rw [interior_Icc]
      exact fun y hy => hlo y hy.2
    exact h₀ ▸ hm (left_mem_Icc.mpr hc₀.le) ⟨hx,hx₁⟩ hx
  by_cases hx₂ : x ≤ z
  · have hm : AntitoneOn r (Icc c z) := by
      exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c z) hr.continuousOn
        (fun y _ => (hd y).hasDerivWithinAt) (fun y hy => hmid y (interior_subset hy))
    exact h₁ ▸ hm ⟨(not_le.mp hx₁).le,hx₂⟩ (right_mem_Icc.mpr hcz.le) hx₂
  · have hm : MonotoneOn r (Ici z) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici z) hr.continuousOn
        (fun y _ => (hd y).hasDerivWithinAt)
      rw [interior_Ici]
      exact fun y hy => hhi y hy
    exact h₁ ▸ hm self_mem_Ici (not_le.mp hx₂).le (not_le.mp hx₂).le

theorem hermite_lower {z : ℝ} (hz : 0 < z) {f g : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hc : ConvexOn ℝ univ g) (hf : f 0 = 0) :
    ∃ b c : ℝ, b ≤ g 0 ∧ f z = b * z + c * z ^ 2 ∧
      ∀ x : ℝ, 0 ≤ x → b * x + c * x ^ 2 ≤ f x := by
  let c := (z * g z - f z) / z ^ 2
  let b := g z - 2 * c * z
  let r (x : ℝ) := f x - (b * x + c * x ^ 2)
  let d (x : ℝ) := g x - (b + 2 * c * x)
  have hdr (x : ℝ) : HasDerivAt r (d x) x := by
    have ht := ((hasDerivAt_id' x).const_mul b).add (((hasDerivAt_id' x).pow 2).const_mul c)
    convert (hd x).sub ht using 1
    unfold d
    ring
  have hcd : ConvexOn ℝ univ d := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a e ha he hae
    have hh := hc.2 hx hy ha he hae
    simp only [d, smul_eq_mul] at hh ⊢
    linarith only [hh, congrArg (· * b) hae]
  have hmatch : f z = b*z+c*z^2 := by
    dsimp [b, c]
    field_simp
    ring
  have hr := error_nonneg hz hdr hcd (by simp [r,hf]) (sub_eq_zero.mpr hmatch)
    (by dsimp [d,b]; ring)
  refine ⟨b,c,?_,hmatch,fun x hx => sub_nonneg.mp (hr.2 x hx)⟩
  simpa [d] using hr.1

end Zolotarev.Match
