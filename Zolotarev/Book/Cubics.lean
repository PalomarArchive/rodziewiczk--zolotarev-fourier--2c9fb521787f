module
public import Zolotarev.Direct.Frequency
public import Zolotarev.Book.Point
@[expose] public section

/-! A comparison principle at the singular endpoint. Multiplication by
sinc² changes the coefficient of the unknown error to f′ - 2 + 2t.
No expansion at zero is needed. -/
noncomputable section
namespace Zolotarev.Book
open Direct
open Real Set

theorem freq_comparison (f df : ℝ → ℝ) (s : ℝ)
    (h₀ : f 0 = 0) (hd : ∀ t, HasDerivAt f (df t) t)
    (hc : ∀ t : ℝ, t ∈ Icc 0 1 → 0 < df t-2+2*t)
    (hr : ∀ t : ℝ, t ∈ Icc 0 1 → 0 ≤ s*(df t*(f t-t+t^2)-2*f t))
    {w : ℝ} (hw : w ∈ Icc 0 (π/2)) :
    0 ≤ s*(f (freq w)-w^2) := by
  let g (x : ℝ) := (sinc x)^2*(s*(f (freq x)-x^2))
  have hg (x : ℝ) (hx : x ∈ Icc 0 (π/2)) : ContinuousAt g x :=
    (continuous_sinc.continuousAt.pow 2).mul (continuousAt_const.mul
      (((hd _).continuousAt.comp (freq_cont hx)).sub (continuousAt_id.pow 2)))
  have hz : g 0 = 0 := by simp [g,h₀]
  apply nonneg_of_mul_nonneg_right _ (pow_pos (sinc_positive hw) 2)
  apply barrier hg hz _ hw
  intro x hx hn
  have hp := hx.1
  have ht := (freq_range (Ioc_subset_Icc_self hx))
  have hh := mul_neg_of_pos_of_neg (hc _ ht) hn
  have he := mul_nonneg (sq_nonneg (sinc x)) (hr _ ht)
  refine ⟨_, ((dsinc hx).pow 2).mul
    ((((hd _).comp x (dfreq hx)).sub ((hasDerivAt_id' x).pow 2)).const_mul s), ?_⟩
  simp only [Pi.pow_apply,speed]
  unfold g at hh
  norm_num
  field_simp
  linarith only [hh,he]

theorem cubic_comparison {c s : ℝ} (hc : 0 ≤ c)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ s*(3*c^2*t^2+7*c-12/25))
    {w : ℝ} (hw : w ∈ Icc 0 (π/2)) :
    0 ≤ s*(freq w * (3-3/5*freq w+c*(freq w)^2)-w^2) := by
  apply freq_comparison (fun t => t*(3-3/5*t+c*t^2))
    (fun t => 3-6*t/5+3*c*t^2) _ (by simp) _ _ _ hw
  · intro t
    have d := hasDerivAt_id' t
    convert d.mul (((d.const_mul (3/5)).const_sub 3).add
      ((d.pow 2).const_mul c)) using 1
    norm_num
    ring
  · intro t ht
    linarith only [ht.1,mul_nonneg hc (sq_nonneg t)]
  · intro t ht
    linarith only [mul_nonneg (pow_nonneg ht.1 3) (hs t ht)]

theorem freq_lower {w : ℝ} (hw : w ∈ Icc 0 (π/2)) :
    freq w*lowerRate ratio (freq w) ≤ w^2 := by
  have h := cubic_comparison (c := 1/15) (s := -1) (by norm_num)
    (fun t ht => by nlinarith [ht.1,ht.2]) hw
  norm_num [lowerRate,ratio]
  linarith only [h]

theorem freq_upper {w : ℝ} (hw : w ∈ Icc 0 (π/2)) :
    w^2 ≤ freq w*upperRate ratio (freq w) := by
  have h := cubic_comparison (c := 12/175) (s := 1) (by norm_num)
    (fun t _ => by linarith only [sq_nonneg t]) hw
  norm_num [upperRate,ratio]
  linarith only [h]

theorem freq_pos {w : ℝ} (hw : w ∈ Ioc 0 (π/2)) : 0 < freq w := by
  have hh := Ioc_subset_Icc_self hw
  refine (freq_range hh).1.lt_of_ne ?_
  intro he
  have hi := freq_upper hh
  rw [← he,zero_mul] at hi
  nlinarith [hw.1]

end Zolotarev.Book
