module
public import Zolotarev.Book.TangentError
@[expose] public section

/-! A common strict margin for pairs of equal or opposite signs. The
condition on D is precisely the one needed later for τ ≤ 2/3 in the other case. -/
noncomputable section
namespace Zolotarev.Book
open Set Real

variable {a D : ℝ}

lemma span_left (hD : 2 ≤ D) (hs : D^2 ≤ 81/8) : 2*D^3 < 84*(4-D) := by
  have hp := mul_le_mul (pow_le_pow_left₀ (by positivity)
    (show 84+2*D^2 ≤ 84+2*(81/8) by linarith only [hs]) 2)
    hs (sq_nonneg _) (sq_nonneg _)
  have he : (84+2*D^2)*D < 336 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [mul_pow]
    linarith only [hp]
  linarith only [he]

lemma span_right (hD : 2 ≤ D) (hs : D^2 ≤ 81/8) : D^3*(D^2-2) < 84*D := by
  have hh : D^2*(D^2-2) < 84 := by
    have hu := mul_le_mul hs (by linarith : D^2-2 ≤ 81/8-2) (by nlinarith only [hD]) (by norm_num)
    linarith only [hu]
  linarith only [mul_lt_mul_of_pos_left hh (show 0 < D by linarith only [hD])]

lemma span_cost (ha : 2 ≤ a) (had : a ≤ D) (hs : D^2 ≤ 81/8) :
    D^3*(a^2-2) < 84*(2*a-D) := by
  have hD := ha.trans had
  rcases le_total (D^3*(a+2)) 168 with hl|hl
  · linarith only [span_left hD hs,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hl)]
  have he : 168 ≤ D^3*(D+a) := hl.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hD]) (pow_nonneg (by linarith only [hD]) _))
  linarith only [span_right hD hs,
    mul_nonneg (sub_nonneg.mpr had) (sub_nonneg.mpr he)]

structure PairSlack (a D : ℝ) where
  C : ℝ
  pos : 0 ≤ C
  margin : C < 84
  base : 2 ≤ a
  span : a ≤ D
  close : 0 < 2*a-D
  like : D^3*a ≤ 2*C
  opposite : D^3*(a^2-2) ≤ C*(2*a-D)

def pairSlack (ha : 2 ≤ a) (had : a ≤ D) (hs : D^2 ≤ 81/8) : PairSlack a D := by
  have h₀ : 0 < 2*a-D := by nlinarith only [ha,had,hs]
  have h₁ : 0 < a := by linarith
  have h₂ : 0 < D := h₁.trans_le had
  have hh : D^3*a/2 < 84 := by
    have he := mul_le_mul_of_nonneg_left had (pow_nonneg h₂.le 3)
    linarith only [he,pow_le_pow_left₀ (sq_nonneg _) hs 2]
  let C := max (D^3*a/2) (D^3*(a^2-2)/(2*a-D))
  refine ⟨C,le_max_of_le_left (by positivity),max_lt hh ((div_lt_iff₀ h₀).mpr
    (span_cost ha had hs)),ha,had,h₀,?_,(div_le_iff₀ h₀).mp (le_max_right _ _)⟩
  exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mp (le_max_left _ _)

end Zolotarev.Book
