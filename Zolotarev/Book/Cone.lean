module
public import Zolotarev.Book.Pascal
@[expose] public section

/-! A coefficient can itself be a quadratic nonnegative on [0,∞).
The same Pascal transform still works: the cone is closed under addition
and under multiplication by nonnegative numbers. -/

namespace Zolotarev.Book.Pascal
open Exact Exact.Ops Exact.Box Set

variable {α : Type} {s x y : ℝ} {a b c : ℤ} {d e : ℕ}

def check (a b c : ℤ) := decide (0 ≤ a) && decide (0 ≤ c) &&
  (decide (0 ≤ b) || decide (b*b ≤ 4*a*c))

lemma check_sound (h : check a b c) (hs : 0 ≤ s) :
    0 ≤ (a:ℝ) + s*b + s^2*c := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have ha : 0 ≤ (a:ℝ) := by exact_mod_cast h.1.1
  have hc : 0 ≤ (c:ℝ) := by exact_mod_cast h.1.2
  rcases h.2 with hb | hd
  · have hb' : 0 ≤ (b:ℝ) := by exact_mod_cast hb
    positivity
  have hh : (b:ℝ)*b ≤ 4*a*c := by exact_mod_cast hd
  rcases hc.eq_or_lt with he | hp
  · rw [← he] at hh ⊢
    have hz : (b:ℝ) = 0 := by nlinarith
    rwa [hz,mul_zero,mul_zero,add_zero,add_zero]
  · apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 4*c by positivity)
    nlinarith only [hh,sq_nonneg ((b:ℝ)+2*s*c)]

def rows (f : α → α → α → Bool) : List α → List α → List α → Bool
  | [],[],[] => true
  | a::p,b::q,c::r => f a b c && rows f p q r
  | _,_,_ => false

lemma rows_sound {f : α → α → α → Bool} {g : α → ℝ}
    (h : ∀ {i j k}, f i j k → 0 ≤ g i+s*g j+s^2*g k)
    (hx : 0 ≤ x) {p q r : List α} (hu : rows f p q r) :
    0 ≤ val g x p + s*val g x q + s^2*val g x r := by
  induction p generalizing q r with
  | nil => cases q <;> cases r <;> simp_all [rows,val]
  | cons i p ih =>
    cases q <;> cases r <;> simp only [rows,Bool.and_eq_true,Bool.false_eq_true] at hu
    rw [val,val,val]
    linarith only [h hu.1,mul_nonneg hx (ih hu.2)]

def weighted (d e : ℕ) (p q r : Bi) :=
  scale (q.den*r.den : ℕ) (table d e p.data)

def cone (d e : ℕ) (p q r : Bi) : Bool :=
  fits d e p.data && fits d e q.data && fits d e r.data &&
    rows (rows check) (weighted d e p q r) (weighted d e q r p) (weighted d e r p q)

lemma weighted_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : x*(1+u)=1) (hf : y*(1+v)=1)
    {p : Bi} (q r : Bi) (hp : fits d e p.data) :
    val (atReal u) v (weighted d e p q r) =
    ((1+v)^e*(1+u)^d*p.den*q.den*r.den)*eval₂ x y p := by
  rw [weighted,(read₂ u v).multiple,table_eq hu hv he hf hp,eval₂,Frac.read,
    Int.cast_natCast,Nat.cast_mul]
  have := p.pos
  field_simp

theorem cone_sound {p q r : Bi} (h : cone d e p q r)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hs : 0 ≤ s) :
    0 ≤ eval₂ x y p + s*eval₂ x y q + s^2*eval₂ x y r := by
  have cont {g l : ℝ → ℝ} (hg : Continuous g) (hl : Continuous l) (a : Bi) :
      Continuous (fun z => eval₂ (g z) (l z) a) :=
    (continuous_grid a.data hg hl).div_const _
  apply closed_unit (((cont continuous_id continuous_const p).add
    (continuous_const.mul (cont continuous_id continuous_const q))).add
      (continuous_const.mul (cont continuous_id continuous_const r))) _ hx
  intro x hx
  apply closed_unit (((cont continuous_const continuous_id p).add
    (continuous_const.mul (cont continuous_const continuous_id q))).add
      (continuous_const.mul (cont continuous_const continuous_id r))) _ hy
  intro y hy
  obtain ⟨u,hu,he⟩ := chart hx
  obtain ⟨v,hv,hf⟩ := chart hy
  simp only [cone,Bool.and_eq_true] at h
  have ht := rows_sound (g:=atReal u) (s:=s)
    (fun h => rows_sound (g:=fun a : ℤ => (a:ℝ)) (fun he => check_sound he hs) hu h) hv h.2
  rw [weighted_eq hu hv he hf q r h.1.1.1,weighted_eq hu hv he hf r p h.1.1.2,
    weighted_eq hu hv he hf p q h.1.2] at ht
  have := p.pos
  have := q.pos
  have := r.pos
  apply nonneg_of_mul_nonneg_right _
    (show (0:ℝ) < (1+v)^e*(1+u)^d*p.den*q.den*r.den by positivity)
  simp only [Pi.add_apply,Pi.mul_apply,id_eq]
  linarith only [ht]

end Zolotarev.Book.Pascal
