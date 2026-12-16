module
public import Zolotarev.JointScale
@[expose] public section

/-! R = b X₊ + a X₋ is the magnitude relative to the atom on its ray.
The expectation of the square error is exactly the missing first moment. -/
noncomputable section
namespace Zolotarev.Direct.Geometry
open Real Set MeasureTheory Match Phase Frequency Truncation
open Joint (natural)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

def radial (μ : Measure ℝ) (x : ℝ) := b μ*up x+a μ*down x

def charge (μ : Measure ℝ) (z : ℝ × ℝ) :=
  (|z.1|+|z.2|)*(z.1-z.2)^2 +
    r μ*((radial μ z.1-1)^2+(radial μ z.2-1)^2)

lemma add_atoms (h : Standard μ) : a μ+b μ=period μ := by
  rw [a,b,period,← add_div,add_comm (q μ),h.p_add_q]

lemma mul_atoms (h : Standard μ) : a μ*b μ=1 := by
  rw [a,b,div_mul_div_comm,mul_comm (q μ),← h.r_sq,← sq,div_self (by have := h.r_pos; positivity)]

lemma period_mul (h : Standard μ) : period μ*r μ=1 :=
  div_mul_cancel₀ _ h.r_pos.ne'

lemma radial_first (h : Standard μ) : Eval μ (radial μ) (period μ*Match.m μ) := by
  have hp : Eval μ up (Match.m μ) := Eval.given h.int_up
  have hn : Eval μ down (Match.m μ) := ⟨h.int_down,h.mean_down⟩
  exact ((hp.scale (b μ)).add (hn.scale (a μ))).congr (fun _ => rfl)
    (by rw [← add_mul,add_comm,add_atoms h])

lemma radial_second (h : Standard μ) : Eval μ (fun x => radial μ x^2) 1 := by
  have hp : Eval μ (fun x => up x^2) (q μ) := Eval.given h.int_up_sq
  have hn : Eval μ (fun x => down x^2) (p μ) := Eval.given h.int_down_sq
  refine ((hp.scale (b μ^2)).add (hn.scale (a μ^2))).congr ?_
    (by linarith only [h.pa_sq,h.qb_sq,h.p_add_q])
  intro x
  unfold radial
  linarith only [congrArg (fun t : ℝ => t*a μ*b μ) (up_mul_down x)]

lemma radial_square (h : Standard μ) :
    Eval μ (fun x => (radial μ x-1)^2) (2-2*period μ*Match.m μ) := by
  exact (((radial_second h).sub ((radial_first h).scale 2)).add Eval.one).congr
    (fun x => by ring) (by ring)

lemma charge_eval (h : Standard μ) : Eval (μ.prod μ) (charge μ) (2*natural μ) := by
  have he := (radial_square h).prod (Eval.one (μ:=μ))
  refine ((mean_absolute_square h).add ((he.add he.swap).scale (r μ))).congr ?_ ?_
  · rintro ⟨x,y⟩
    simp [charge]
  rw [Joint.natural_eq h]
  linarith only [congrArg (fun y : ℝ => y*Match.m μ) (period_mul h)]


end Zolotarev.Direct.Geometry
