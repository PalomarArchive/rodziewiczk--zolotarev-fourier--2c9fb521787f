module
public import Zolotarev.Book.PairGeometry
public import Zolotarev.Book.LocalSine
public import Zolotarev.Direct.BasicRadial
@[expose] public section

/-! Average over an independent pair. Keeping a fraction θ of the
radial error leaves an explicit positive first moment gap. -/
noncomputable section
namespace Zolotarev.Book
open Set Real MeasureTheory Match Phase Truncation Direct.Geometry
open Joint (natural natural_pos natural_eq)

def pairLoss (μ : Measure ℝ) (v : ℝ) :=
  (1-‖charFun μ (2/natural μ*v)‖^2)/(2/natural μ)^2

def pairWeight (μ : Measure ℝ) (θ : ℝ) (z : ℝ × ℝ) :=
  (|z.1|+|z.2|)*(z.1-z.2)^2 +
    θ*r μ*(atomError (a μ) (b μ) z.1+atomError (a μ) (b μ) z.2)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D v : ℝ}

lemma cosine_loss (hd : 0 < D) (v x : ℝ) :
    (1-cos (2/D*v*x))/(2/D)^2 = v^2*x^2/2*shape (v*(|x|/D)) := by
  have he : cos (2/D*v*x) = cos (2/D*v*|x|) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx,mul_neg,cos_neg]
  rw [he,Frequency.one_cos,show 2/D*v*|x|/2 = v*(|x|/D) by ring,sine_shape,
      mul_pow v,div_pow,sq_abs]
  field_simp

lemma pairLoss_eval (h : Standard μ) (v : ℝ) :
    Eval (μ.prod μ) (fun z => v^2*(z.1-z.2)^2/2*shape (v*(|z.1-z.2|/natural μ)))
      (pairLoss μ v) := by
  have hc := Frequency.mean_cos (μ:=μ) (2/natural μ*v)
  refine ((Eval.one.sub hc).scale ((2/natural μ)^2)⁻¹).congr ?_ ?_
  · intro z
    rw [← div_eq_inv_mul,cosine_loss (natural_pos h)]
  rw [pairLoss,← div_eq_inv_mul]

lemma weight_mean (h : Standard μ) (θ : ℝ) :
    Eval (μ.prod μ) (pairWeight μ θ)
      (2*natural μ-4*(1-θ)*(r μ-Match.m μ)) := by
  have he := (radial_square h).prod (Eval.one (μ:=μ))
  refine ((mean_absolute_square h).add ((he.add he.swap).scale (θ*r μ))).congr ?_ ?_
  · rintro ⟨x,y⟩
    simp [pairWeight,atomError,relativeSize,radial]
  rw [natural_eq h]
  linarith only [congrArg (fun y : ℝ => y*θ*Match.m μ) (period_mul h)]

lemma average_line (h : Standard μ) (v A B θ : ℝ)
    (hl : ∀ x y, A*(x-y)^2 - B*pairWeight μ θ (x,y) ≤
      (x-y)^2 * shape (v*(|x-y|/natural μ))) :
    v^2*(A-B*(natural μ-2*(1-θ)*(r μ-Match.m μ))) ≤ pairLoss μ v := by
  have he := (((Frequency.square_pair h).scale A).sub ((weight_mean h θ).scale B)).scale (v^2/2)
  have hc := pairLoss_eval h v
  have hh := integral_mono he.int hc.int (by
    rintro ⟨x,y⟩
    dsimp only
    linarith only [mul_le_mul_of_nonneg_left (hl x y) (sq_nonneg v)])
  rw [he.val,hc.val] at hh
  linarith only [hh]

end Zolotarev.Book
