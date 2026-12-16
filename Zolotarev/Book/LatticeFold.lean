module
public import Zolotarev.Book.LatticeRead
public import Zolotarev.Book.Fold
public import Zolotarev.Direct.BasicKernel
@[expose] public section

/-! At the mean of a lattice sum the characteristic function on the
other band is the complex conjugate. No triangle inequality is used. -/
noncomputable section
namespace Zolotarev.Book.Lattice
open Set Real Direct MeasureTheory BerryEsseen
open scoped ComplexConjugate

variable {b m s : ℝ} {n : ℕ} {j : ℤ}

lemma coin_mirror (b w : ℝ) :
    coin b (π-w) = Complex.exp (↑(π*(b-1))*Complex.I)*conj (coin b w) := by
  have he : π*(b-1) = b*π-π := by ring
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Complex.conj_re,Complex.conj_im,coin,
      he,mul_sub b π w,sin_sub,cos_sub,sin_pi]
    <;> ring

lemma power_mirror (hj : n*(1-b) = 2*(j:ℝ)) (w : ℝ) :
    coin b (π-w)^n = conj (coin b w^n) := by
  rw [coin_mirror,mul_pow,← Complex.exp_nat_mul,← map_pow]
  have he : (n:ℂ)*(↑(π*(b-1))*Complex.I) = ↑((-j:ℤ)*(2*π):ℝ)*Complex.I := by
    rw [show ((-j:ℤ):ℝ)*(2*π) = (n:ℝ)*(π*(b-1)) by
      rw [Int.cast_neg];linarith only [congrArg (fun x => π*x) hj]]
    push_cast
    ring
  have hi : Complex.exp (↑((-j:ℤ)*(2*π):ℝ)*Complex.I) = 1 := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re,cos_int_mul_two_pi,Complex.one_re]
    rw [Complex.exp_ofReal_mul_I_im,Complex.one_im,
      show ((-j:ℤ):ℝ)*(2*π) = ((-j*2:ℤ):ℝ)*π by push_cast; ring,sin_int_mul_pi]
  rw [he,hi,one_mul]

lemma kernel_sum (hs : 0 < s) (z : ℂ) :
    (prawitzKernelK2 s*z).re+(prawitzKernelK2 (1-s)*conj z).re = latticeValue (π*s) z := by
  rw [Complex.mul_re,Complex.mul_re,(kernel_parts s).1,(kernel_parts s).2,
    (kernel_parts (1-s)).1,(kernel_parts (1-s)).2,Complex.conj_re,Complex.conj_im,
    latticeValue,cot_freq hs,prawitzCotReal,prawitzCotReal,
    show π*(1-s) = π-π*s by ring,cos_pi_sub,sin_pi_sub]
  rw [show (1-(1-π*s*(cos (π*s)/sin (π*s))))/(π*s) = cos (π*s)/sin (π*s) by
    rw [sub_sub_cancel,mul_div_cancel_left₀ _ (mul_pos pi_pos hs).ne']]
  ring

lemma fold_exact {f B : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 1))
    (h : ∀ s ∈ Ioo (0:ℝ) (1/2), f s + f (1-s) = B (π*s)) :
    (∫ w in Ioo (0:ℝ) (π/2), B w) = π * ∫ s in Ioo (0:ℝ) 1, f s := by
  obtain ⟨hl,hr,hj⟩ := fold_bands hf
  have ha := scale_Ioo B (d:=1/2) (by norm_num) pi_pos.le
  rw [show π*(1/2) = π/2 by ring] at ha
  rw [← ha,← hj,← integral_add hl hr]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo (fun s hs => (h s hs).symm)

end Zolotarev.Book.Lattice
