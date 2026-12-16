module
public import Zolotarev.SineBounds
@[expose] public section

/-!
Global supporting lines of (1 - cos x)/x² based at y in [4,2π].
On [π,2π] the second derivative is nonnegative. Further left the
tangent at 4 is dominated by the elementary short line.
-/

noncomputable section
namespace Zolotarev.Frequency

open scoped Real
open Set

def kernel (x : ℝ) := (1-Real.cos x)/x^2
def tilt (x : ℝ) := (x*Real.sin x - 2*(1-Real.cos x))/x^3
def bend (x : ℝ) := (x^2-6)*Real.cos x - 4*x*Real.sin x + 6

lemma sine_sign {x : ℝ} (hx : x ∈ Icc π (2*π)) : Real.sin x ≤ 0 := by
  have hh := Real.sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.mpr hx.2) (show 2*π-x ≤ π by linarith [hx.1])
  rwa [Real.sin_two_pi_sub,neg_nonneg] at hh

lemma bend_nonneg {x : ℝ} (hx : x ∈ Icc π (2*π)) : 0 ≤ bend x := by
  have hp := Real.pi_pos
  have ht := Real.pi_gt_d2.trans_le hx.1
  rcases le_total x (π+π/2) with h|h
  · have hd (t : ℝ) : HasDerivAt bend ((2-t^2)*Real.sin t - 2*t*Real.cos t) t := by
      convert (((((hasDerivAt_id' t).pow 2).sub_const 6).mul (Real.hasDerivAt_cos t)).sub
        (((hasDerivAt_id' t).const_mul 4).mul (Real.hasDerivAt_sin t))).add_const 6 using 1
      · funext z; simp [bend]
      norm_num
      ring
    have hh : MonotoneOn bend (Icc π (π+π/2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold bend; fun_prop)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      intro t ht
      obtain ⟨hl,hu⟩ := interior_subset ht
      have hh : 3.14 < t := Real.pi_gt_d2.trans_le hl
      rw [(hd t).deriv]
      have hs := sine_sign (x := t) ⟨hl,by linarith⟩
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) hu
      exact sub_nonneg.mpr (le_trans
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) hc)
        (mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hs))
    have hπ : 0 ≤ bend π := by
      rw [bend,Real.cos_pi,Real.sin_pi]
      nlinarith [Real.pi_lt_d2]
    exact hπ.trans (hh ⟨le_rfl,by linarith⟩ ⟨hx.1,h⟩ hx.1)
  · have hc := Real.cos_nonneg_of_mem_Icc (x := 2*π-x)
      ⟨by linarith [hx.2],by linarith⟩
    rw [Real.cos_two_pi_sub] at hc
    unfold bend
    have hs := sine_sign hx
    have h₁ := mul_nonneg (show 0 ≤ x^2-6 by nlinarith) hc
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*x by linarith) hs
    linarith

lemma kernel_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt kernel (tilt x) x := by
  convert ((Real.hasDerivAt_cos x).const_sub 1).div ((hasDerivAt_id' x).pow 2)
    (by change x^2 ≠ 0; positivity) using 1
  · funext z; simp [kernel]
  unfold tilt
  norm_num
  field_simp

lemma tilt_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt tilt (bend x / x^4) x := by
  convert (((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)).sub
    (((Real.hasDerivAt_cos x).const_sub 1).const_mul 2)).div ((hasDerivAt_id' x).pow 3)
    (by change x^3 ≠ 0; positivity) using 1
  · funext z; simp [tilt]
  unfold bend
  norm_num
  field_simp
  ring

lemma tilt_mono : MonotoneOn tilt (Icc π (2*π)) := by
  have hd (x) (hx : x ∈ Icc π (2*π)) := tilt_deriv (Real.pi_pos.trans_le hx.1)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have he := interior_subset hx
  rw [(hd _ he).deriv]
  exact div_nonneg (bend_nonneg he) (by positivity)

lemma tilt_nonpos {y : ℝ} (hy : y ∈ Icc π (2*π)) : tilt y ≤ 0 := by
  have hh := tilt_mono hy (show 2*π ∈ Icc π (2*π) from ⟨by linarith [Real.pi_pos],le_rfl⟩) hy.2
  simpa [tilt,Real.sin_two_pi,Real.cos_two_pi] using hh

lemma tangent_pair {x y : ℝ} (hx : x ∈ Icc π (2*π)) (hy : y ∈ Icc π (2*π)) (h : x < y) :
    tilt x * (y-x) ≤ kernel y - kernel x ∧ kernel y - kernel x ≤ tilt y * (y-x) := by
  have hp : 0 < x := Real.pi_pos.trans_le hx.1
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope kernel tilt h
    (fun _ hw => (kernel_deriv (hp.trans_le hw.1)).continuousAt.continuousWithinAt)
    (fun _ hw => kernel_deriv (hp.trans hw.1))
  have hzπ : z ∈ Icc π (2*π) := ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
  have h₁ := tilt_mono hx hzπ hz.1.le
  have h₂ := tilt_mono hzπ hy hz.2.le
  rw [hz'] at h₁ h₂
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp h₁,(div_le_iff₀ (sub_pos.mpr h)).mp h₂⟩

lemma tangent_band {x y : ℝ} (hx : x ∈ Icc π (2*π)) (hy : y ∈ Icc π (2*π)) :
    kernel y + tilt y * (x-y) ≤ kernel x := by
  rcases lt_trichotomy x y with h|h|h
  · linarith [(tangent_pair hx hy h).2]
  · simp [h]
  · linarith [(tangent_pair hy hx h).1]

lemma tangent_final {y : ℝ} (hy : y ∈ Icc π (2*π)) :
    kernel y + tilt y * (2*π-y) ≤ 0 := by
  have hh := tangent_band (x := 2*π) ⟨by linarith [Real.pi_pos],le_rfl⟩ hy
  simpa [kernel] using hh

lemma tangent_four :
    kernel 4 - 4 * tilt 4 ≤ 1/2 ∧ tilt 4 ≤ -0.098 := by
  obtain ⟨hs,hc⟩ := fourth_bounds
  unfold kernel tilt
  have hu := Real.sin_sq_add_cos_sq 4
  constructor
  · nlinarith [sq_nonneg (Real.cos 4 + 3/5),sq_nonneg (Real.sin 4 + 4/5)]
  · linarith

theorem tangent_minorant {x y : ℝ} (hx : 0 ≤ x) (hy : y ∈ Icc (4:ℝ) (2*π)) :
    (kernel y + tilt y*(x-y))*x^2 ≤ 1 - Real.cos x := by
  have h₄ : (4:ℝ) ∈ Icc π (2*π) := ⟨by linarith [Real.pi_lt_d2],by linarith [Real.pi_gt_d2]⟩
  have hyπ : y ∈ Icc π (2*π) := ⟨h₄.1.trans hy.1,hy.2⟩
  rcases le_total x π with hxπ|hxπ
  · apply le_trans _ (short_line hx hxπ)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hh := mul_le_mul_of_nonpos_right (tilt_mono h₄ hyπ hy.1)
      (sub_nonpos.mpr (hxπ.trans h₄.1))
    linarith [tangent_band h₄ hyπ,tangent_four.1,
      mul_le_mul_of_nonneg_right tangent_four.2 hx]
  rcases le_total x (2*π) with ht|ht
  · exact (le_div_iff₀ (sq_pos_of_pos (Real.pi_pos.trans_le hxπ))).mp
      (tangent_band ⟨hxπ,ht⟩ hyπ)
  · have hh := mul_nonpos_of_nonpos_of_nonneg (tilt_nonpos hyπ) (sub_nonneg.mpr ht)
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [tangent_final hyπ]) (sq_nonneg x))
      (sub_nonneg.mpr (Real.cos_le_one _))

end Zolotarev.Frequency
