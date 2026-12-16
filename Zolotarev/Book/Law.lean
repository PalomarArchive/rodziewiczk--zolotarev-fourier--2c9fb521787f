module
public import Zolotarev.Book.Factor
public import Zolotarev.Book.ReflectedPair
@[expose] public section

/-! All parameters of the comparison coin and the frequency change are
determined by the standardized input law. -/
noncomputable section
namespace Zolotarev.Book
open Set Real MeasureTheory Match Phase
open Joint (natural natural_pos natural_eq)

lemma clip_budget (k : ℝ) :
    clipWidth k*constantAt |clipBias k| / 2 + 11/36*clipExtra k ≤
      targetFactor*(clipWidth k - 2/spanOf k) := by
  rcases clip_cases k with he|⟨he,hd⟩
  · have hh : clipExtra k = 0 := by simp [clipExtra,clipWidth,he]
    rw [hh,mul_zero,add_zero,clipWidth,clipBias,he,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have hc := constant_le (b:=|clipBias k|) ⟨abs_nonneg _,clip_small k⟩
    rw [sq_abs,clipBias,he,show 1+biasOf k^2 = 2-4/spanOf k^2 by
      linarith only [bias_norm k]] at hc
    have hp := span_pos k
    refine le_trans (mul_le_mul_of_nonneg_left hc hp.le) (le_of_eq ?_)
    field_simp
    ring
  obtain ⟨h,hh,ht,hs⟩ := clipped_coordinates he hd
  rw [tip_width he,tip_bias he,ht,hs]
  linarith only [mul_le_mul_of_nonneg_left (endpoint_budget hh) limit_pos.le]

structure Law where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  std : Standard μ

attribute [scoped instance] Law.prob

namespace Law
variable (s : Law)

def k₀ := skewness s.μ
def k := clipSkew s.k₀
def ell := spanOf s.k
def bias := biasOf s.k
def D := natural s.μ
def τ := s.ell / s.D
def ξ := 2/s.D
def extra := clipExtra s.k₀
def cost := s.D-s.ell+s.extra
def c := constantAt |s.bias|
def T (n : ℕ) := halfN n*s.ξ^2

lemma Dpos : 0 < s.D := natural_pos s.std
lemma ell_ge : 2 ≤ s.ell := span_min _
lemma ell_pos : 0 < s.ell := span_pos _
lemma ell_sq : s.ell^2 ≤ 9/2 := clip_sq s.k₀
lemma bias_le : |s.bias| ≤ 1/3 := clip_small s.k₀
lemma c_ge : 1 ≤ s.c := constant_ge (abs_nonneg _)
lemma extra_ge : 0 ≤ s.extra := extra_nonneg _

lemma ell_le : s.ell ≤ s.D := by
  apply (clip_short s.k₀).trans
  rw [k₀,skew_span s.std,D,natural]
  exact le_add_of_nonneg_right s.std.excess_nonneg

lemma Dge : 2 ≤ s.D := s.ell_ge.trans s.ell_le
lemma cost_ge : 0 ≤ s.cost := add_nonneg (sub_nonneg.mpr s.ell_le) s.extra_ge

lemma tau_range : s.τ ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos s.ell_pos s.Dpos,(div_le_one s.Dpos).mpr s.ell_le⟩
lemma xi_range : s.ξ ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos (by norm_num) s.Dpos,(div_le_one s.Dpos).mpr s.Dge⟩
lemma scale_range : s.ξ^2 ∈ Ioc (0:ℝ) 1 :=
  ⟨pow_pos s.xi_range.1 _,pow_le_one₀ s.xi_range.1.le s.xi_range.2⟩

lemma Dtau : s.D*s.τ = s.ell := mul_div_cancel₀ _ s.Dpos.ne'
lemma Dxi : s.D*s.ξ = 2 := mul_div_cancel₀ _ s.Dpos.ne'

lemma large_D (hs : 81/8 ≤ s.D^2) : s.τ ≤ 2/3 := by
  rw [τ,div_le_iff₀ s.Dpos]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) s.Dpos.le)
  linarith only [hs,s.ell_sq]

lemma Tpos {n : ℕ} (hn : 2 ≤ n) : 0 < s.T n := mul_pos (halfN_pos hn) s.scale_range.1

lemma cost_eq : s.cost = excess s.μ + |s.k₀-s.k| := by
  change natural s.μ-clipWidth s.k₀+clipExtra s.k₀ = _
  rw [clipExtra,natural,show spanOf s.k₀ = period s.μ from skew_span s.std,k]
  ring

end Law
end Zolotarev.Book
