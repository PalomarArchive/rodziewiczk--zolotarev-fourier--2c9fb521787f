module
public import Zolotarev.Book.HalfPower
@[expose] public section

/-! Interpretation of the bivariate polynomial input and elimination of
the integration variable. -/
noncomputable section
namespace Zolotarev.Book
open Exact Exact.Frac MeasureTheory Set Real

lemma read_heat (k : ℕ) (z : ℝ) :
    eval z (polyHeat k) =
      ∫ v in Ioo (0:ℝ) d₀, v^2*lowWeight v*(fourth ratio (z*v^2))^k := by
  have ha : Frac.read (atReal z) 0 = 0 := by rw [read_nat (read_real z)];simp
  have hb : Frac.read (atReal z) (lit 11 7) = d₀ := by
    norm_num [read_lit (read_real z),d₀]
  rw [eval,polyHeat,band_eq (read_real z) _ _ _ (by rw [ha,hb];norm_num [d₀]),ha,hb]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v _
  norm_num [fourth,read_mul (read₂ z v),read_pow (read₂ z v),read_add (read₂ z v),
    read_sub (read₂ z v),read_nat (read₂ z v),readVarS,readArg,polyRatio,read_lit (read₂ z v),
    lowWeight,ratio]

lemma price_heat {T z : ℝ} {n : ℕ} (hn : 2 ≤ n) (hz : 0 < z) (ht : 0 < T) :
    price T lowWeight (coinCurve n z) ≤ cubeRate T * eval z (polyHeat (n-1)) / 3 := by
  rw [price,read_heat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (cube_pos ht).le
  have h : Continuous (fun v => (fourth ratio (z*v^2))^(n-1)) := by
    unfold fourth;fun_prop
  apply setIntegral_mono_on (weight_int (W:=lowWeight) continuous_const (coinCurve_cont n z) _)
    (weight_int continuous_const h _) measurableSet_Ioo
  intro v _
  apply mul_le_mul_of_nonneg_left _ (by unfold lowWeight;positivity)
  have he : coinCurve n z v = exp (-(z*v^2/2))^(n-1) := by
    rw [coinCurve,heat,← exp_nat_mul,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,halfN]
    congr 1
    ring
  rw [he]
  exact pow_le_pow_left₀ (exp_pos _).le (fourth_upper (by positivity)) _

lemma read_piece (k : ℕ) (z : ℝ) {W q : Bi} {w f : ℝ → ℝ}
    (hw : ∀ h v, eval₂ h v W = w v) (hq : ∀ v, eval₂ z v q = f v) :
    eval z (polyPiece k W q) =
      ∫ v in Ioo (0:ℝ) d₀, v^2*w v*envelopePower ratio k (z*f v) := by
  let h := z
  have ha : Frac.read (atReal h) 0 = 0 := by rw [read_nat (read_real h)];simp
  have hb : Frac.read (atReal h) (lit 11 7) = d₀ := by
    norm_num [read_lit (read_real h),d₀]
  have hh : Frac.read (atReal h) 0 ≤ Frac.read (atReal h) (lit 11 7) := by
    rw [ha,hb];norm_num [d₀]
  rw [eval,polyPiece,band_eq (read_real h) _ _ _ hh,ha,hb]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v _
  have hx := hw h v
  have hy : eval₂ h v q = f v := hq v
  unfold eval₂ at hx hy
  simp only [envelopePower,read_pow (read₂ h v),read_mul (read₂ h v),
    read_sub (read₂ h v),read_nat (read₂ h v),readVarS,readArg,hx,hy,Nat.cast_one,
    polyRatio,read_lit (read₂ h v)]
  rfl

lemma price_piece {T z : ℝ} {W q : Bi} {w f : ℝ → ℝ} (k : ℕ)
    (hw : ∀ h v, eval₂ h v W = w v) (hq : ∀ v, eval₂ z v q = f v)
    (hc : Continuous w) (hf : Continuous f)
    (hw' : ∀ v, 0 ≤ v → 0 ≤ w v)
    (hq' : ∀ {v}, v ∈ Icc 0 d₀ → z*f v ∈ Icc (0:ℝ) 1)
    (ht : 0 < T) :
    price T w (curve f z k) ≤ cubeRate T * eval z (polyPiece k W q) / 3 := by
  rw [price,read_piece k z hw hq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (cube_pos ht).le
  have he : Continuous (fun v => envelopePower ratio k (z*f v)) := by
    unfold envelopePower;fun_prop
  apply setIntegral_mono_on (weight_int hc (curve_cont hf z k) _)
    (weight_int hc he _) measurableSet_Ioo
  intro v hv
  have hu := hq' (Ioo_subset_Icc_self hv)
  exact mul_le_mul_of_nonneg_left
    (power_envelope k hu)
    (mul_nonneg (sq_nonneg v) (hw' v hv.1.le))

end Zolotarev.Book
