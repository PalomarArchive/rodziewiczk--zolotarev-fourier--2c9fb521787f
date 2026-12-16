module
public import Zolotarev.ExactFrac
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

/-! Exact integration of a Horner list over an interval with polynomial endpoints. -/

namespace Zolotarev.Exact
open MeasureTheory Ops Set

variable {α : Type} [Ops α] {f : α → ℝ}

def endpoint (b : Frac α) : ℕ → List α → Frac α
  | _, [] => 0
  | j, a::p => b*(⟨a,j+1,by omega⟩ + endpoint b (j+1) p)

def integrate (p : Frac (List α)) (a b : Frac α) : Frac α :=
  let v := endpoint b 0 p.data - endpoint a 0 p.data
  ⟨v.data,v.den*p.den,Nat.mul_pos v.pos p.pos⟩

omit [Ops α] in
lemma val_continuous (p : List α) : Continuous (fun x => val f x p) := by
  induction p with
  | nil => simp only [val]; fun_prop
  | cons a p ih => simp only [val]; exact continuous_const.add (continuous_id.mul ih)

omit [Ops α] in
lemma read_continuous (p : Frac (List α)) :
    Continuous (fun x => Frac.read (val f x) p) :=
  (val_continuous p.data).div_const _

variable (hf : Reads f)
include hf

lemma endpoint_eq (b : Frac α) (p : List α) (j : ℕ) :
    (∫ x in (0:ℝ)..Frac.read f b, x^j*val f x p) =
      Frac.read f b^j*Frac.read f (endpoint b j p) := by
  induction p generalizing j with
  | nil =>
    simp only [val,endpoint,mul_zero,intervalIntegral.integral_zero,Frac.read_nat hf,Nat.cast_zero]
  | cons a p ih =>
    have he (x : ℝ) : x^j*val f x (a::p) = x^j*f a + x^(j+1)*val f x p := by
      rw [val]; ring
    simp only [he]
    have hi : Continuous (fun x : ℝ => x^(j+1)*val f x p) :=
      (continuous_id.pow _).mul (val_continuous p)
    rw [intervalIntegral.integral_add ((show Continuous (fun x : ℝ => x^j*f a) by fun_prop).intervalIntegrable _ _) (hi.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,integral_pow,ih,endpoint,Frac.read_mul hf,
      Frac.read_add hf,zero_pow (by omega : j+1 ≠ 0),sub_zero]
    change _ = _^j*(_*(f a/((j+1:ℕ):ℝ)+_))
    push_cast
    ring

theorem integral_eq (p : Frac (List α)) (a b : Frac α) :
    Frac.read f (integrate p a b) =
      ∫ x in Frac.read f a..Frac.read f b, Frac.read (val f x) p := by
  have he (c : Frac α) :
      (∫ x in (0:ℝ)..Frac.read f c, val f x p.data) = Frac.read f (endpoint c 0 p.data) := by
    simpa using endpoint_eq hf c p.data 0
  have hi (a b : ℝ) : IntervalIntegrable (fun x => val f x p.data) volume a b :=
    (val_continuous (f := f) p.data).intervalIntegrable _ _
  have hh : Frac.read f (integrate p a b) =
      Frac.read f (endpoint b 0 p.data-endpoint a 0 p.data)/p.den := by
    simp only [integrate,Frac.read,Nat.cast_mul,div_div]
  rw [hh,Frac.read_sub hf,← he,← he,intervalIntegral.integral_interval_sub_left (hi 0 _) (hi 0 _)]
  simp only [Frac.read,div_eq_mul_inv,intervalIntegral.integral_mul_const]

theorem band_eq (p : Frac (List α)) (a b : Frac α) (h : Frac.read f a ≤ Frac.read f b) :
    Frac.read f (integrate p a b) =
      ∫ x in Ioo (Frac.read f a) (Frac.read f b), Frac.read (val f x) p := by
  rw [integral_eq hf,intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo]

end Zolotarev.Exact
