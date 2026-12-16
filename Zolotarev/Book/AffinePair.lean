module
public import Zolotarev.Book.PairMean
@[expose] public section

/-! Any global affine minorant of sinc² yields a bound on the loss
of the squared modulus. The unspent charge is retained. -/
noncomputable section
namespace Zolotarev.Book
open Set Real MeasureTheory Match Phase Truncation Direct.Geometry
open Joint (natural natural_pos natural_eq)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}

lemma fall_nonneg (hv : v ∈ Ioc 0 π) : 0 ≤ fall v := by
  rcases hv.2.eq_or_lt with he|hu
  · rw [he,fall_pi]
  exact (fall_pos ⟨hv.1,hu⟩).le

lemma pair_domination (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)

lemma pair_affine (h : Standard μ) (hv : 0 ≤ v) {A B : ℝ} (hb : 0 ≤ B)
    (hl : ∀ t, 0 ≤ t → A-B*t ≤ shape t) :
    v^2*(A-B*v*(1-2*(r μ-Match.m μ)/natural μ)) ≤ pairLoss μ v := by
  have hd := natural_pos h
  have he := average_line h v A (B*v/natural μ) 0
  have hh (x y : ℝ) : A*(x-y)^2 - B*v/natural μ*pairWeight μ 0 (x,y) ≤
      (x-y)^2 * shape (v*(|x-y|/natural μ)) := by
    have hu := hl (v*(|x-y|/natural μ)) (by positivity)
    have hc := mul_le_mul_of_nonneg_left (pair_domination x y)
      (by positivity : 0 ≤ B*v/natural μ)
    simp only [pairWeight,zero_mul,add_zero]
    rw [show B*(v*(|x-y|/natural μ)) = B*v/natural μ*|x-y| by ring] at hu
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (x-y)),
      mul_le_mul_of_nonneg_right hc (sq_nonneg (x-y))]
  refine le_trans (le_of_eq ?_) (he hh)
  field_simp
  ring

theorem pair_bend (h : Standard μ) (hv : 0 ≤ v) : bend v ≤ pairLoss μ v := by
  have hd := natural_pos h
  have he := pair_affine h hv (A:=1) (B:=2/5) (by norm_num)
    (fun t ht => by linarith only [shape_line ht])
  refine le_trans ?_ he
  rw [bend]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg v)
  have hh := mul_nonneg hv
    (div_nonneg (sub_nonneg.mpr h.m_le_r) hd.le)
  rw [mul_div_assoc (2:ℝ) (r μ-Match.m μ)]
  linarith only [hh]

theorem pair_far (h : Standard μ) (hv : v ∈ Icc 2 π) :
    sin v^2 ≤ pairLoss μ v := by
  have hd := natural_pos h
  have hp : 0 < v := by linarith only [hv.1]
  have hb := fall_nonneg ⟨hp,hv.2⟩
  have he := pair_affine h hp.le (A:=shape v+fall v*v) hb
    (fun t ht => by linarith only [shape_support hv ht])
  rw [sine_shape]
  refine le_trans ?_ he
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg v)
  have hh := mul_nonneg (mul_nonneg hb hp.le)
    (div_nonneg (sub_nonneg.mpr h.m_le_r) hd.le)
  rw [mul_div_assoc (2:ℝ) (r μ-Match.m μ)]
  linarith only [hh]

end Zolotarev.Book
