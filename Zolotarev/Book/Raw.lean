module
public import Zolotarev.Book.Inversion
public import BerryEsseen.Targets
@[expose] public section

/-! Restore the units of the Berry--Esseen inequality. -/
noncomputable section
namespace Zolotarev.Book
open Real MeasureTheory Set BerryEsseen Match Phase

def ceiling (n : ℕ) := (targetFactor-gapFactor (η n))/√(2*π)

lemma target_eq : targetFactor/√(2*π) = esseenConstant := by
  rw [targetFactor,esseenConstant]
  ring

lemma ceiling_lt (n : ℕ) : ceiling n < esseenConstant := by
  rw [ceiling,← target_eq]
  exact div_lt_div_of_pos_right (sub_lt_self _
    (lt_min (eta_pos n) (sub_pos.mpr target_gt))) (by positivity)

lemma ceiling_ge (n : ℕ) : 2/5 ≤ ceiling n := by
  have hh : gapFactor (η n) ≤ targetFactor-bulkFactor := min_le_right _ _
  have hs : √(2*π) ≤ 51/20 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [pi_lt_d2]⟩
  rw [ceiling,le_div_iff₀ (by positivity)]
  unfold bulkFactor at hh
  linarith

namespace Law
variable (s : Law) {n : ℕ}

lemma units (n : ℕ) : π*s.D*unitRate (s.T n) = √(2*π)*√(n:ℝ) := by
  have hd := s.Dpos
  apply (sq_eq_sq₀ (mul_nonneg (by positivity) (by unfold unitRate; positivity))
    (by positivity)).mp
  rw [mul_pow,mul_pow,unitRate,div_pow,sq_sqrt (by unfold T halfN; positivity),
    sq_sqrt pi_pos.le,mul_pow,sq_sqrt (by positivity),sq_sqrt (Nat.cast_nonneg _),T,halfN,ξ]
  field_simp

theorem raw (hn : 2 ≤ n) (H : ℝ) :
    √(n:ℝ)*((iid s.μ n).real {x | S x ≤ H}-gaussianCDF (H/√n)) ≤ ceiling n*ρ s.μ := by
  have hi : IntegrableOn (s.signal n H) (Icc 0 1) := Fourier.amplitude_int s.std n H s.Apos
  obtain ⟨hj,he⟩ := s.reference_value (show 0 < n by omega) H
  have hh := fold_integrals hi hj s.Dpos (s.Tpos hn) (s.bill_int n)
    (fun _ hu => s.signal_bill hn H hu) (fun _ hu => s.beyond n H hu)
  have hc := hh.trans (s.total hn (eta_pos n).le (s.eta_le hn))
  rw [he,s.units] at hc
  have hm : (iid s.μ n).real {x | S x ≤ H} ≤
      1/2 + ∫ u in Ioo (0:ℝ) 1, s.signal n H u := Fourier.majorization s.std n H s.Dpos
  rw [ceiling,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hc,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ √(2*π)*√(n:ℝ))]

end Law
end Zolotarev.Book
