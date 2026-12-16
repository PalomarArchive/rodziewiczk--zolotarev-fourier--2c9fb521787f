module
public import Zolotarev.SineBounds
@[expose] public section

/-! Successive primitive estimates for sine and cosine. -/

noncomputable section
namespace Zolotarev.Phase

open Frequency Set
open scoped Real

lemma primitive_nonneg {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hf : 0 ≤ f 0) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hh : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hu => by rw [(hd x).deriv]; exact hg x (interior_subset hu))
  exact hf.trans (hh (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)

lemma cos_fourth {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x^2/2 + x^4/24 := by
  rw [← sub_nonneg]
  apply primitive_nonneg (f := fun z => 1-z^2/2+z^4/24-Real.cos z)
    (g := fun z => Real.sin z - z + z^3/6) _ (by norm_num)
    (fun z hz => by linarith [sin_lower z hz]) hx
  intro z
  have h := hasDerivAt_id' z
  convert ((((h.pow 2).div_const 2).const_sub 1).add
    ((h.pow 4).div_const 24)).sub (Real.hasDerivAt_cos z) using 1
  norm_num
  ring

lemma sin_fifth {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x^3/6 + x^5/120 := by
  rw [← sub_nonneg]
  apply primitive_nonneg (f := fun z => z-z^3/6+z^5/120-Real.sin z)
    (g := fun z => 1-z^2/2+z^4/24-Real.cos z) _ (by norm_num)
    (fun _ hz => sub_nonneg.mpr (cos_fourth hz)) hx
  intro z
  have h := hasDerivAt_id' z
  convert (((h.sub ((h.pow 3).div_const 6)).add
    ((h.pow 5).div_const 120))).sub (Real.hasDerivAt_sin z) using 1
  norm_num
  ring

lemma cos_sixth {x : ℝ} (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 ≤ Real.cos x := by
  rw [← sub_nonneg]
  apply primitive_nonneg (f := fun z => Real.cos z - (1-z^2/2+z^4/24-z^6/720))
    (g := fun z => z-z^3/6+z^5/120-Real.sin z) _ (by norm_num)
    (fun _ hz => sub_nonneg.mpr (sin_fifth hz)) hx
  intro z
  have h := hasDerivAt_id' z
  convert (Real.hasDerivAt_cos z).sub (((((h.pow 2).div_const 2).const_sub 1).add
    ((h.pow 4).div_const 24)).sub ((h.pow 6).div_const 720)) using 1
  norm_num
  ring

def sin7 (x : ℝ) := x*(1-x^2/6+x^4/120-x^6/5040)

lemma sin_seventh {x : ℝ} (hx : 0 ≤ x) : sin7 x ≤ Real.sin x := by
  have hh : 0 ≤ Real.sin x - (x-x^3/6+x^5/120-x^7/5040) := by
    apply primitive_nonneg (f := fun z => Real.sin z - (z-z^3/6+z^5/120-z^7/5040))
      (g := fun z => Real.cos z-(1-z^2/2+z^4/24-z^6/720)) _ (by norm_num)
      (fun _ hz => sub_nonneg.mpr (cos_sixth hz)) hx
    intro z
    have h := hasDerivAt_id' z
    convert (Real.hasDerivAt_sin z).sub (((h.sub ((h.pow 3).div_const 6)).add
      ((h.pow 5).div_const 120)).sub ((h.pow 7).div_const 5040)) using 1
    norm_num
    ring
  unfold sin7
  linarith

end Zolotarev.Phase
