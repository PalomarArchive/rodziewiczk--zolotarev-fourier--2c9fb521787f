module
public import Zolotarev.Charges
public import Zolotarev.Minimize
@[expose] public section

/-!
Product moment calculations for independent copies of a standardized law.
-/

noncomputable section
namespace Zolotarev.Truncation

open MeasureTheory Match

structure Eval {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (v : ℝ) : Prop where
  int : Integrable f μ
  val : (∫ x, f x ∂μ) = v

namespace Eval

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} {f g : Ω → ℝ} {a b : ℝ}

lemma given (hf : Integrable f μ) : Eval μ f (∫ x, f x ∂μ) := ⟨hf,rfl⟩

lemma congr (hf : Eval μ f a) (e : ∀ x, f x = g x) (h : a = b) : Eval μ g b :=
  h ▸ (funext e ▸ hf : Eval μ g a)

lemma add (hf : Eval μ f a) (hg : Eval μ g b) :
    Eval μ (fun x => f x + g x) (a+b) :=
  ⟨hf.int.add hg.int, by rw [integral_add hf.int hg.int,hf.val,hg.val]⟩

lemma sub (hf : Eval μ f a) (hg : Eval μ g b) :
    Eval μ (fun x => f x - g x) (a-b) :=
  ⟨hf.int.sub hg.int, by rw [integral_sub hf.int hg.int,hf.val,hg.val]⟩

lemma scale (hf : Eval μ f a) (c : ℝ) : Eval μ (fun x => c*f x) (c*a) :=
  ⟨hf.int.const_mul c, by rw [integral_const_mul,hf.val]⟩

lemma prod [SFinite μ] [SFinite ν] {h : Γ → ℝ} (hf : Eval μ f a) (hh : Eval ν h b) :
    Eval (μ.prod ν) (fun z => f z.1 * h z.2) (a*b) :=
  ⟨hf.int.mul_prod hh.int, by rw [integral_prod_mul,hf.val,hh.val]⟩

lemma swap [SFinite μ] [SFinite ν] {h : Ω × Γ → ℝ} (hh : Eval (μ.prod ν) h b) :
    Eval (ν.prod μ) (fun z => h z.swap) b :=
  ⟨hh.int.swap, by rw [integral_prod_swap,hh.val]⟩

lemma one [IsProbabilityMeasure μ] : Eval μ (fun _ => 1) 1 :=
  ⟨integrable_const _, by simp⟩

end Eval

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)

include hm in
lemma mean_abs : Eval μ (fun x => |x|) (2*m μ) := by
  have hp : Eval μ up (m μ) := Eval.given hm.int_up
  have hn : Eval μ down (m μ) := ⟨hm.int_down,hm.mean_down⟩
  refine (hp.add hn).congr ?_ (by ring)
  intro x
  rcases le_total 0 x with hx|hx
  · simp [up,down,hx,abs_of_nonneg hx]
  · simp [up,down,hx,abs_of_nonpos hx]

include hm in
theorem mean_absolute_square :
    Eval (μ.prod μ) (fun z => (|z.1| + |z.2|)*(z.1-z.2)^2) (2*ρ μ + 4*m μ) := by
  have h₃ : Eval μ (fun x => |x|^3) (ρ μ) := Eval.given hm.third
  have h₂ : Eval μ (fun x => x^2) 1 := ⟨hm.int_sq,hm.second⟩
  have h₁ : Eval μ (fun x => x) 0 := ⟨hm.int_id,hm.mean⟩
  have hi : Integrable (fun x : ℝ => |x| * x) μ := by
    refine hm.int_sq.mono' (by fun_prop) ?_
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_mul,abs_abs,← sq,sq_abs]
  have ho := h₃.prod (Eval.one (μ := μ))
  have hs := (ho.add ((mean_abs hm).prod h₂)).sub (((Eval.given hi).prod h₁).scale 2)
  refine (hs.add hs.swap).congr ?_ (by ring)
  rintro ⟨x,y⟩
  simp only [Prod.fst_swap, Prod.snd_swap, pow_succ _ 2, sq_abs]
  ring

lemma prod_diff {f : ℝ → ℝ} {a b c : ℝ}
    (h₁ : Eval μ f a) (h₂ : Eval μ (fun x => f x^2) b) (h₃ : Eval μ (fun x => f x^3) c) :
    Eval (μ.prod μ) (fun z => f z.1 * f z.2 * (f z.1 - f z.2)^2)
      (2*a*c - 2*b^2) := by
  have h := h₃.prod h₁
  refine ((h.add h.swap).sub ((h₂.prod h₂).scale 2)).congr ?_ (by ring)
  rintro ⟨x,y⟩
  simp only [Prod.fst_swap,Prod.snd_swap]
  ring

include hm in
theorem mean_like_square :
    Eval (μ.prod μ) (fun z => (up z.1*up z.2 + down z.1*down z.2)*(z.1-z.2)^2)
      (2*m μ*ρ μ - 2*(p μ^2+q μ^2)) := by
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
  have hp : Eval μ up (m μ) := Eval.given hm.int_up
  have hn : Eval μ down (m μ) := ⟨hm.int_down,hm.mean_down⟩
  have hq : Eval μ (fun x => up x^2) (q μ) := Eval.given hm.int_up_sq
  have ht : Eval μ (fun x => down x^2) (p μ) := Eval.given hm.int_down_sq
  have hh := (prod_diff hp hq (Eval.given hu)).add (prod_diff hn ht (Eval.given hd))
  refine hh.congr ?_ (by rw [← hc]; ring)
  rintro ⟨x,y⟩
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    simp [up,down,hx,hy]
  left
  ring

end Zolotarev.Truncation
