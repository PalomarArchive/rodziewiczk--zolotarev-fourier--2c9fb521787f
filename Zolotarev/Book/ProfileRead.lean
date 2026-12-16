module
public import Zolotarev.Book.ProfilePoly
public import Zolotarev.Book.ThreeRows
public import Zolotarev.Book.CapGauss
@[expose] public section

/-! Interpretation of the table as three continuous comparisons. -/

noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

open Exact Exact.Frac Caps

lemma read_bend (h v : ℝ) : eval₂ h v polyBend = bend v := by
  norm_num [eval₂,polyBend,read_pow (read₂ h v),read_mul (read₂ h v),read_sub (read₂ h v),
    read_nat (read₂ h v),read_lit (read₂ h v),readVarS,polyRatio,bend]
  ring_nf
  simp

lemma read_high (h v : ℝ) : eval₂ h v polyHigh = highWeight v := by
  norm_num [eval₂,polyHigh,read_pow (read₂ h v),read_mul (read₂ h v),
    read_add (read₂ h v),read_lit (read₂ h v),readVarS,polyRatio,highWeight,reflectWeight,p₀]
  ring_nf
  simp

lemma read_low (h v : ℝ) : eval₂ h v (polyRatio 33 32) = lowWeight v := by
  norm_num [eval₂,read_lit (read₂ h v),polyRatio,lowWeight]

lemma read_weight (y v : ℝ) : eval₂ y v polyWeight = weightOne v := by
  norm_num [eval₂,polyWeight,read_pow (read₂ y v),read_mul (read₂ y v),
    read_add (read₂ y v),read_lit (read₂ y v),readVarS,polyRatio,weightOne]
  ring

lemma read_weighted {W : Bi} {w : ℝ → ℝ} (hw : ∀ y v, eval₂ y v W = w v)
    (y v : ℝ) : eval₂ y v (S^2*W) = v^2*w v := by
  rw [eval₂,read_mul (read₂ _ _),read_pow (read₂ _ _),readVarS,← hw y v]
  rfl

lemma read_reference (k : ℕ) (y : ℝ) :
    eval y (integrate (S^k*(1-S^2)^6) 0 1) = moment k 12 := by
  have ha : Frac.read (atReal y) 0 = 0 := by rw [read_nat (read_real y)];simp
  have hb : Frac.read (atReal y) 1 = 1 := by rw [read_nat (read_real y)];simp
  rw [eval,band_eq (read_real y) _ _ _ (by rw [ha,hb];norm_num),ha,hb]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have hh : v^2 ≤ 1 := pow_le_one₀ hv.1.le hv.2.le
  simp only [read_mul (read₂ y v),read_pow (read₂ y v),read_sub (read₂ y v),readVarS,
    read_nat (read₂ y v),Nat.cast_one,K12,max_eq_left (sub_nonneg.mpr hh)]

lemma read_raw {h : Scalar} {W q : Bi} {w f : ℝ → ℝ}
    (hh : 0 ≤ number h)
    (hw : ∀ y v, eval₂ y v W = w v) (hq : ∀ y v, eval₂ y v q = f v)
    (y : ℝ) :
    eval y (integrate (W*(1-argX*q)^6) 0 (promote h)) = raw (number h) w f y := by
  have ha : Frac.read (atReal y) 0 = 0 := by rw [read_nat (read_real y)];simp
  rw [eval,band_eq (read_real y) _ _ _ (by rw [ha,promote_read];exact hh),ha,promote_read]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v _
  have hx := hw y v
  have hy := hq y v
  unfold eval₂ at hx hy
  simp only [read_pow (read₂ y v),read_mul (read₂ y v),
    read_sub (read₂ y v),read_nat (read₂ y v),readArg,hx,hy,Nat.cast_one]

lemma profile_sign {h c : Scalar} {W q : Bi} {w f : ℝ → ℝ} {k : ℕ}
    (hp : profileTest h c k W q)
    (hh : 0 ≤ number h) (hw : ∀ y v, eval₂ y v W = w v) (hq : ∀ y v, eval₂ y v q = f v)
    (y : ℝ) (hy : y ∈ Icc (0:ℝ) (3/2)) :
    y^(k+1)*raw (number h) w f y^2 ≤ (number c*moment k 12)^2 := by
  have ha : number 0 = 0 := by rw [number,read_nat integers,Nat.cast_zero]
  have hb : number (lit 3 2) = 3/2 := by norm_num [number,read_lit integers]
  unfold profileTest at hp
  have ht := signs_on_segment hp (by rw [ha,hb];norm_num)
    (show y ∈ Icc (number 0) (number (lit 3 2)) by rwa [ha,hb])
  rw [profilePoly,eval,read_sub (read_real y),read_pow (read_real y),
    read_mul (read_real y),promote_read,read_mul (read_real y),
    read_pow (read_real y),variable_read,read_pow (read_real y)] at ht
  have hr := read_reference k y
  have hs := read_raw hh hw hq y
  unfold eval at hr hs
  rw [hr,hs] at ht
  exact sub_nonneg.mp ht

end Zolotarev.Book
