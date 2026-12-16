module
public import Zolotarev.ExactList
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
@[expose] public section

/-! A common denominator per polynomial keeps evaluation in the Lean kernel integer-only. -/

namespace Zolotarev.Exact
open Ops

structure Frac (α : Type) where
  data : α
  den : ℕ
  pos : 0 < den

namespace Frac
variable {α : Type} [Ops α]

def whole (p : α) : Frac α := ⟨p,1,by decide⟩
def lit (a : ℤ) (d : ℕ) : Frac α := ⟨num a,max d 1,by omega⟩
def add (p q : Frac α) : Frac α :=
  let d := p.den.lcm q.den
  ⟨plus (scale (d/p.den : ℕ) p.data) (scale (d/q.den : ℕ) q.data),
    d, Nat.lcm_pos p.pos q.pos⟩
def mul (p q : Frac α) : Frac α :=
  ⟨times p.data q.data,p.den*q.den,Nat.mul_pos p.pos q.pos⟩
def neg (p : Frac α) : Frac α := ⟨scale (-1) p.data,p.den,p.pos⟩
def power (p : Frac α) : ℕ → Frac α
  | 0 => whole (num 1)
  | n+1 => mul p (power p n)

instance : Add (Frac α) := ⟨add⟩
instance : Mul (Frac α) := ⟨mul⟩
instance : Neg (Frac α) := ⟨neg⟩
instance : Sub (Frac α) := ⟨fun p q => add p (neg q)⟩
instance : Pow (Frac α) ℕ := ⟨power⟩
instance (n : ℕ) : OfNat (Frac α) n := ⟨whole (num n)⟩

noncomputable def read (f : α → ℝ) (p : Frac α) := f p.data/p.den

variable {f : α → ℝ} (hf : Reads f)
include hf

lemma read_lit (a : ℤ) (d : ℕ) : read f (lit a d) = a/(max d 1 : ℕ) := by
  simp [read,lit,hf.number]

lemma read_nat (n : ℕ) : read f (ofNat(n) : Frac α) = n := by
  change read f (whole (num n)) = _
  simp [read,whole,hf.number]

lemma rescale (p : Frac α) {d : ℕ} (hd : 0 < d) (hp : p.den ∣ d) :
    f (scale (d/p.den : ℕ) p.data) / d = read f p := by
  have he : ((d/p.den : ℕ):ℝ)*p.den = d := by exact_mod_cast Nat.div_mul_cancel hp
  rw [hf.multiple,Int.cast_natCast,read]
  have := p.pos
  field_simp
  linear_combination f p.data * he

lemma read_add (p q : Frac α) : read f (p+q) = read f p + read f q := by
  change read f (add p q) = _
  simp only [read,add,hf.sum,add_div]
  exact congrArg₂ (· + ·) (rescale hf p (Nat.lcm_pos p.pos q.pos) (Nat.dvd_lcm_left _ _))
    (rescale hf q (Nat.lcm_pos p.pos q.pos) (Nat.dvd_lcm_right _ _))

lemma read_mul (p q : Frac α) : read f (p*q) = read f p * read f q := by
  change read f (mul p q) = _
  simp only [read,mul,hf.product,Nat.cast_mul,mul_div_mul_comm]

lemma read_neg (p : Frac α) : read f (-p) = -read f p := by
  change read f (neg p) = _
  simp [read,neg,hf.multiple,neg_div]

lemma read_sub (p q : Frac α) : read f (p-q) = read f p - read f q := by
  change read f (p + -q) = _
  rw [read_add hf,read_neg hf,sub_eq_add_neg]

lemma read_pow (p : Frac α) (n : ℕ) : read f (p^n) = (read f p)^n := by
  induction n with
  | zero =>
    change read f (1 : Frac α) = _
    simpa only [pow_zero,Nat.cast_one] using (read_nat hf 1)
  | succ n ih =>
    change read f (p*p^n) = _
    rw [read_mul hf,ih,pow_succ']

end Frac

end Zolotarev.Exact
