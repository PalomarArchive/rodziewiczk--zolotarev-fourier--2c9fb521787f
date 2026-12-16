module
public import Zolotarev.Book.Moduli
public import Zolotarev.Book.TwoPowers
@[expose] public section

/-! Replace the characteristic function on both sides of the fold.
All prices are uniform in the input law. -/
noncomputable section
namespace Zolotarev.Book.Law
open Real Set Direct MeasureTheory Match

variable (s : Law) {n : ℕ} {w : ℝ}

theorem replace_low (hw : w ∈ Ioo 0 (π/2)) (hn : 2 ≤ n) :
    ‖s.source w^n-s.model w^n‖ ≤
      halfN n * (s.cost*(s.ξ*w)^3/6) *
      (curve bend (s.ξ^2) (n-1) w+coinCurve n (s.ξ^2) w) := by
  refine (symmetric_power (by omega : 0 < n) _ _).trans ?_
  have hp := s.cost_ge
  have hh := s.xi_range.1
  have hl := hw.1
  have ht := halfN_pos hn
  exact mul_le_mul (mul_le_mul_of_nonneg_left (s.source_model hw.1.le) ht.le)
    (add_le_add (s.low_power hw _) (s.model_power hw hn)) (by positivity) (by positivity)

lemma mirror_estimates (hw : w ∈ Ioo 0 (π/2)) :
    bend w ≤ pairLoss s.μ (π-w) ∧
    w^2*shape (s.τ*w)-pairLoss s.μ (π-w) ≤ (1-s.τ)*w^3*(2/3*discount (s.ξ^2)) := by
  have hv : π-w ∈ Icc (π/2) π := ⟨by linarith [hw.2],by linarith [hw.1]⟩
  have hz : s.ξ^2 ≤ s.τ^2 := by
    linarith only [s.scaling,mul_nonneg (sq_nonneg s.bias) (sq_nonneg s.τ)]
  apply reflected_loss hw (by ring) s.tau_range hz
    (pair_bend s.std (middle_mem.1.le.trans hv.1))
  rcases le_total (s.D^2) (81/8) with hs|hs
  · exact Or.inl (pair_near s.std hs hv)
  rcases le_total 2 (π-w) with hh|hh
  · exact Or.inl (pair_far s.std ⟨hh,hv.2⟩)
  exact Or.inr ⟨s.large_D hs,hh⟩

lemma high_power (hw : w ∈ Ioo 0 (π/2)) (k : ℕ) :
    ‖s.source (π-w)‖^k ≤ curve bend (s.ξ^2) k w := by
  apply s.root_bound _ _ (norm_nonneg _)
  rw [s.source_sq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (s.mirror_estimates hw).1 (sq_nonneg _)) _

lemma high_difference (hw : w ∈ Ioo 0 (π/2)) :
    ‖s.source (π-w)‖^2-‖s.model w‖^2 ≤ s.ξ^2*((1-s.τ)*w^3*(2/3*discount (s.ξ^2))) := by
  rw [s.source_sq,s.model_sq]
  linarith only [mul_le_mul_of_nonneg_left (s.mirror_estimates hw).2 (sq_nonneg s.ξ)]

theorem replace_high (hw : w ∈ Ioo 0 (π/2)) (hn : 2 ≤ n) :
    ‖s.source (π-w)‖^n-‖s.model w‖^n ≤
      s.T n*((1-s.τ)*w^3*(2/3*discount (s.ξ^2)))*curve bend (s.ξ^2) (n-2) w := by
  have hv := hw.1
  have ht := sub_nonneg.mpr s.tau_range.2
  have ha := s.Tpos hn
  have hd := (discount_mem s.scale_range).1
  rcases le_total ‖s.source (π-w)‖ ‖s.model w‖ with h|h
  · exact le_trans (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h n))
      (by unfold curve; positivity)
  have he := mul_le_mul_of_nonneg_left (s.high_difference hw) (halfN_pos hn).le
  rw [← mul_assoc,← T] at he
  exact (radial_power hn (norm_nonneg _) h).trans (mul_le_mul he (s.high_power hw _)
    (by positivity) (by positivity))

end Zolotarev.Book.Law
