module
public import Zolotarev.Book.Budget
public import Zolotarev.Book.MirrorCubic
@[expose] public section

/-! The two moduli at the same frequency. The new coin and the law
have exactly the same Gaussian comparison after dilation by τ. -/
noncomputable section
namespace Zolotarev.Book.Law
open Real Set Direct MeasureTheory Match

variable (s : Law) {n : ℕ} {w : ℝ}

def source (w : ℝ) := charFun s.μ (s.ξ*w)
def model (w : ℝ) := coin s.bias (s.τ*w)

lemma scaling : (1-s.bias^2)*s.τ^2 = s.ξ^2 := by
  have hp := span_pos s.k
  have hd := s.Dpos
  rw [bias,bias_norm,τ,ell,ξ]
  field_simp
  ring

lemma heat_scale (n : ℕ) : s.T n = energyAt |s.bias| s.τ n := by
  rw [energyAt,sq_abs,T,halfN,← s.scaling]
  ring

lemma model_skew (w : ℝ) : s.model w = skewCoin (s.ξ*w) s.k := by
  rw [model,bias,τ,ell,skewCoin,ξ]
  congr 1
  ring

lemma source_model (hw : 0 ≤ w) :
    ‖s.source w-s.model w‖ ≤ s.cost*(s.ξ*w)^3/6 := by
  rw [s.cost_eq,model_skew]
  exact skew_law s.std (mul_nonneg s.xi_range.1.le hw) s.k

lemma source_sq (w : ℝ) : ‖s.source w‖^2 = 1-s.ξ^2*pairLoss s.μ w := by
  change _ = 1-s.ξ^2*((1-‖s.source w‖^2)/s.ξ^2)
  rw [mul_div_cancel₀ _ s.scale_range.1.ne',sub_sub_cancel]

lemma model_sq (w : ℝ) : ‖s.model w‖^2 = 1-s.ξ^2*(w^2*shape (s.τ*w)) := by
  rw [model,coin_norm_sq,← s.scaling]
  have hh : sin (s.τ*w)^2 = s.τ^2*(w^2*shape (s.τ*w)) := by
    rw [sine_shape,mul_pow,mul_assoc]
  have he := sin_sq_add_cos_sq (s.τ*w)
  rw [hh] at he ⊢
  linarith only [he]

lemma model_sine (hw : w ∈ Ioo 0 (π/2)) :
    ‖s.model w‖^2 ≤ 1-s.ξ^2*sin w^2 := by
  rw [s.model_sq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sine_dilated s.tau_range hw).1
    (sq_nonneg _)) _

lemma model_heat (hw : w ∈ Ioo 0 (π/2)) (n : ℕ) :
    ‖s.model w‖^n ≤ heat (s.T n) w := by
  have hh := scale_mem s.tau_range hw
  rw [heat_eq (s.heat_scale n)]
  exact pow_le_pow_left₀ (norm_nonneg _) (coin_gaussian s.bias_le ⟨hh.1,hh.2.le⟩) n

lemma root_bound {x q : ℝ} (h : x^2 ≤ 1-s.ξ^2*q) (k : ℕ) (hx : 0 ≤ x) :
    x^k ≤ (√(1-s.ξ^2*q))^k :=
  pow_le_pow_left₀ hx (le_sqrt_of_sq_le h) k

lemma low_power (hw : w ∈ Ioo 0 (π/2)) (k : ℕ) :
    ‖s.source w‖^k ≤ curve bend (s.ξ^2) k w := by
  apply s.root_bound _ _ (norm_nonneg _)
  rw [s.source_sq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (pair_bend s.std hw.1.le) (sq_nonneg _)) _

lemma model_power (hw : w ∈ Ioo 0 (π/2)) (hn : 2 ≤ n) :
    ‖s.model w‖^(n-1) ≤ coinCurve n (s.ξ^2) w := by
  unfold coinCurve
  rw [show (halfN n-1/2)*s.ξ^2 = s.T (n-1) by
    rw [T,halfN,halfN,Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hn),Nat.cast_one];ring]
  exact s.model_heat hw _

end Zolotarev.Book.Law
