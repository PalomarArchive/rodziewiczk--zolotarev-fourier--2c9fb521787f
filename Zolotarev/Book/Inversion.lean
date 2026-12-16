module
public import Zolotarev.Book.Fold
public import Zolotarev.Book.Pointwise
public import Zolotarev.Book.NormalTail
public import Zolotarev.FourierBridge
public import Zolotarev.Support.ExtractedSmoothing
@[expose] public section

/-! The two real integrals use the same phase. Subtraction is performed
before taking absolute values. -/
noncomputable section
namespace Zolotarev.Book
open Real MeasureTheory Set BerryEsseen Match Phase

def phase (a : ℝ) : ℂ := Complex.exp ((-a:ℝ)*Complex.I)
lemma phase_norm (a : ℝ) : ‖phase a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_re (a : ℝ) (z : ℂ) : (phase a*z).re ≤ ‖z‖ := by
  simpa only [norm_mul,phase_norm,one_mul] using Complex.re_le_norm (phase a*z)

lemma phase_difference (a b : ℝ) (z : ℂ) :
    (phase a*z).re - sin a*b = (phase a*(z-Complex.I*b)).re := by
  rw [mul_sub,Complex.sub_re,← mul_assoc _ Complex.I,Complex.mul_re _ (↑b),
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,phase,
    Complex.exp_ofReal_mul_I_im,sin_neg]
  ring

namespace Law
variable (s : Law) {n : ℕ} {u : ℝ}

def A := 2*π/s.D
def signal (n : ℕ) (H : ℝ) := Fourier.amplitude s.μ n s.A H
def reference (n : ℕ) (H u : ℝ) :=
  sin (s.A*u*H)*(heat (s.T n) (π*u)/(π*u))

lemma Apos : 0 < s.A := div_pos (by positivity) s.Dpos

lemma signal_eq (n : ℕ) (H u : ℝ) :
    s.signal n H u = (phase (s.A*u*H)*(prawitzKernelK2 u*s.source (π*u)^n)).re := by
  rw [signal,Fourier.amplitude,Fourier.K,phase,prawitzKernelK2,source,
    show s.ξ*(π*u) = s.A*u by unfold ξ A; ring,
    show -Complex.I*↑s.A*↑u*↑H = ↑(-(s.A*u*H))*Complex.I by push_cast; ring]
  congr 1
  ring

lemma reference_value (hn : 0 < n) (H : ℝ) :
    IntegrableOn (s.reference n H) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), s.reference n H u) = gaussianCDF (H/√n)-1/2 := by
  have he : s.reference n H = fun u =>
      1/π*(sin (s.A*u*H)/u*exp (-(n:ℝ)*s.A^2*u^2/2)) := by
    funext u
    rw [reference,heat,show -(s.T n*(π*u)^2) = -(n:ℝ)*s.A^2*u^2/2 by
      unfold T halfN ξ A; ring]
    ring
  rw [he]
  refine ⟨(integrableOn_gilPelaez_gaussian_scaled hn s.Apos H).const_mul _,?_⟩
  rw [integral_const_mul,gaussianCDF_eq_gilPelaez_scaled hn s.Apos,
    div_mul_cancel₀ _ (show (√(n:ℝ)) ≠ 0 by positivity),add_sub_cancel_left]

lemma signal_bill (hn : 2 ≤ n) (H : ℝ) (hu : u ∈ Ioo (0:ℝ) (1/2)) :
    s.D*(s.signal n H u-s.reference n H u+s.signal n H (1-u)) ≤ s.bill n (π*u) := by
  have hw : π*u ∈ Ioo (0:ℝ) (π/2) :=
    ⟨mul_pos pi_pos hu.1,by linarith only [mul_lt_mul_of_pos_left hu.2 pi_pos]⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ s.Dpos.le) (s.pointwise hw hn)
  rw [signal_eq,reference,phase_difference,signal_eq,jointFold,mul_div_cancel_left₀ _ pi_pos.ne',
    show π*(1-u) = π-π*u by ring,← norm_mul]
  exact add_le_add (phase_re _ _) (phase_re _ _)

lemma beyond (n : ℕ) (H : ℝ) (hu : u ∈ Ioi (1/2:ℝ)) :
    -s.reference n H u ≤ 2/π*heat (s.T n) (π*u) := by
  have hp : π/2 < π*u := by linarith only [mul_lt_mul_of_pos_left hu pi_pos]
  have hi : 0 < π*u := by linarith only [hp,pi_pos]
  have ht := heat_pos (s.T n) (π*u)
  rw [reference,← neg_mul]
  refine (mul_le_of_le_one_left (by positivity)
    (neg_le.mpr (neg_one_le_sin _))).trans ?_
  rw [div_le_iff₀ hi]
  have hh : 1 ≤ 2/π*(π*u) := by
    rw [← mul_assoc,div_mul_cancel₀ _ pi_pos.ne']
    linarith only [show (1:ℝ)/2 < u from hu]
  linarith only [mul_le_mul_of_nonneg_right hh ht.le]

end Law
end Zolotarev.Book
