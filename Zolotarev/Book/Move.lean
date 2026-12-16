module
public import Zolotarev.Book.Recover
public import Zolotarev.Book.Rotation
@[expose] public section

/-! Apply the folded bound at one frequency and the kernel at a larger
one. The choice of orientation of the coin is immaterial. -/
noncomputable section
namespace Zolotarev.Book
open Real Direct Set
open scoped ComplexConjugate

def constantAt (b : ℝ) := 1+value ratio b
def charge (b : ℝ) (n : ℕ) (u : ℝ) :=
  constantAt b+(n*((1-b^2)*u^2)-1)*primitive ratio b (freq u)
    -speed u*primitiveD ratio b (freq u)

lemma reflect_wave {z : ℂ} {w y : ℝ} (hz : ‖z‖ = 1) (hi : 0 ≤ z.im)
    (hy : 0 ≤ y) (hw : 0 ≤ w) :
    loss w (freq w) (1/2) (↑y*z) ≤ loss w (freq w) (1/2) (↑y*conj z) := by
  have hc : ‖conj z‖ = 1 := by simpa using hz
  rw [half_eq hz hy,half_eq hc hy]
  refine add_le_add_left (le_of_sq_le_sq ?_ (distAt_nonneg _ _ _ _)) _
  rw [distAt_sq hz,distAt_sq hc,Complex.conj_re,Complex.conj_im]
  linarith only [mul_nonneg (mul_nonneg hy hw) hi]

namespace Band
variable {a : Band} {z : ℂ} {w l : ℝ} {n : ℕ}

lemma Angle.reflect (h : a.Angle z) : a.Angle (conj z) := by
  exact ⟨by simpa using h.unit,by simpa using h.right,
    by simpa using h.hA,by simpa using h.hJ⟩

lemma charge_eq (a : Band) (n : ℕ) :
    charge a.b n a.w = a.T+((n:ℝ)-2)*a.u*a.p.f := by
  change a.p.c+(n*a.u-1)*a.p.f-speed a.w*a.p.df = _
  rw [T]
  ring

lemma Angle.negative (h : a.Angle z) (hn : 2 ≤ n) (hi : (z^n).im ≤ 0)
    (huw : a.w ≤ w) (hw : w ≤ π/2) :
    loss w (freq w) (1/2) (↑(a.q^n)*z^n) ≤
      a.w*charge a.b n a.w + (arm w-arm a.w) := by
  rw [a.charge_eq]
  have hy : a.q^n ∈ Icc (0:ℝ) 1 :=
    ⟨pow_nonneg a.q_mem.1 _,pow_le_one₀ a.q_mem.1 a.q_mem.2⟩
  exact (rotation (Power.pow_unit h.unit n) hi hy a.w0 huw hw).trans
    (add_le_add_left (h.bound hn le_rfl) _)

lemma Angle.move (h : a.Angle z) (hn : 2 ≤ n) (hl : 1/2 ≤ l)
    (huw : a.w ≤ w) (hw : w ≤ π/2) :
    loss w (freq w) l (↑(a.q^n)*z^n) ≤
      a.w*charge a.b n a.w + (arm w-arm a.w) := by
  refine (loss_anti _ _ hl _).trans ?_
  rcases le_total (z^n).im 0 with hi | hi
  · exact h.negative hn hi huw hw
  have hc : ((conj z)^n).im ≤ 0 := by
    rw [← map_pow,Complex.conj_im]
    exact neg_nonpos.mpr hi
  refine (reflect_wave (Power.pow_unit h.unit n) hi
    (pow_nonneg a.q_mem.1 _) (a.w0.le.trans huw)).trans ?_
  rw [map_pow]
  exact h.reflect.negative hn hc huw hw

lemma signed (a : Band) {v : ℝ} (hv : |v| = a.b) :
    ∃ z : ℂ, a.Angle z ∧ (a.d:ℂ)*z = coin v a.w := by
  obtain ⟨z,h,hz⟩ := a.angle_exists
  rcases le_total 0 v with hi|hi
  · rw [abs_of_nonneg hi] at hv
    exact ⟨z,h,by rw [hv,hz]⟩
  rw [abs_of_nonpos hi] at hv
  refine ⟨conj z,h.reflect,?_⟩
  have he := congrArg (fun x : ℂ => conj x) hz
  simp only [map_mul,Complex.conj_ofReal] at he
  rw [he,← hv]
  apply Complex.ext <;> simp [coin,neg_mul]
  ring

end Band
def scaled (v u : ℝ) (n : ℕ) := (coin v u/(normal |v| u:ℂ))^n

lemma scaled_eq (v u : ℝ) (n : ℕ) :
    (↑(normal |v| u^n):ℂ)*scaled v u n = coin v u^n := by
  have hp := Complex.ofReal_ne_zero.mpr (normal_pos |v| u).ne'
  rw [scaled,Complex.ofReal_pow,← mul_pow,mul_div_cancel₀ _ hp]

theorem move_coin {u v w l : ℝ} {n : ℕ} (hv : |v| ≤ 1/3) (hn : 2 ≤ n)
    (hu : 0 < u) (huw : u ≤ w) (hw : w ≤ π/2) (hl : 1/2 ≤ l) :
    loss w (freq w) l (scaled v u n) ≤
      u*charge |v| n u + (arm w-arm u) := by
  let a : Band := ⟨|v|,u,⟨abs_nonneg _,hv⟩,hu,huw.trans hw⟩
  obtain ⟨z,h,hz⟩ := a.signed (v := v) rfl
  have he : scaled v u n = (↑(a.q^n):ℂ)*z^n := by
    change (coin v a.w/(normal a.b a.w:ℂ))^n = _
    rw [← hz,Complex.ofReal_pow,← mul_pow,Band.q,Complex.ofReal_div,div_mul_eq_mul_div]
  rw [he]
  exact h.move hn hl huw hw

lemma coin_gaussian {v u : ℝ} (hv : |v| ≤ 1/3) (hu : u ∈ Ioc 0 (π/2)) :
    ‖coin v u‖ ≤ normal |v| u := by
  let a : Band := ⟨|v|,u,⟨abs_nonneg _,hv⟩,hu⟩
  obtain ⟨z,h,hz⟩ := a.signed (v := v) rfl
  change ‖coin v a.w‖ ≤ normal a.b a.w
  rw [← hz,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a.d0,
    h.unit,mul_one]
  exact a.d_le

end Zolotarev.Book
