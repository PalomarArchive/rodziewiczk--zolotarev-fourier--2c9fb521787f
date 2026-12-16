module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
Horner lists over integers, with iteration for two or more variables.
Only preservation of the three operations is needed in the coefficient ring.
-/

namespace Zolotarev.Exact

class Ops (α : Type) where
  num : ℤ → α
  empty : α → Bool
  plus : α → α → α
  times : α → α → α
  scale : ℤ → α → α

open Ops

instance : Ops ℤ := ⟨id,(· == 0),(· + ·),(· * ·),(· * ·)⟩

variable {α : Type} [Ops α]

structure Reads (f : α → ℝ) : Prop where
  number : ∀ a, f (num a) = a
  zero : ∀ a, empty a = true → f a = 0
  sum : ∀ u v, f (plus u v) = f u + f v
  product : ∀ u v, f (times u v) = f u * f v
  multiple : ∀ a v, f (scale a v) = a * f v

theorem integers : Reads (fun z : ℤ => (z:ℝ)) :=
  ⟨fun _ => rfl, by simp [show (empty : ℤ → Bool) = (· == 0) from rfl], Int.cast_add, Int.cast_mul, Int.cast_mul⟩

def addList : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a::p, b::q => plus a b :: addList p q

def bump : List α → List α
  | [] => []
  | q => num 0 :: q

def mulList : List α → List α → List α
  | [], _ => []
  | a::p, q => if empty a then bump (mulList p q)
      else addList (q.map (times a)) (bump (mulList p q))

instance : Ops (List α) := ⟨fun z => if z == 0 then [] else [num z],List.isEmpty,addList,mulList,fun a p => p.map (scale a)⟩

def X : List α := [num 0, num 1]

noncomputable def val (f : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a::p => f a + x*val f x p

variable {f : α → ℝ} (hf : Reads f) (x : ℝ)
include hf

lemma val_add (p q : List α) :
    val f x (addList p q) = val f x p + val f x q := by
  induction p generalizing q with
  | nil => simp [addList,val]
  | cons a p ih =>
    cases q with
    | nil => simp [addList,val]
    | cons b q =>
      rw [addList,val,hf.sum,ih,val,val]
      ring

lemma val_const (p : List α) (a : α) :
    val f x (p.map (times a)) = f a * val f x p := by
  induction p with
  | nil => simp [val]
  | cons b p ih =>
    rw [List.map_cons,val,hf.product,ih,val]
    ring

lemma val_bump (p : List α) : val f x (bump p) = x*val f x p := by
  cases p <;> simp [bump,val,hf.number]

lemma val_mul (p q : List α) :
    val f x (mulList p q) = val f x p * val f x q := by
  induction p with
  | nil => simp [mulList,val]
  | cons a p ih =>
    rw [mulList,val]
    split
    next h =>
      rw [val_bump hf,ih,hf.zero a h]
      ring
    next =>
      rw [val_add hf,val_const hf,val_bump hf,ih]
      ring

lemma val_scale (a : ℤ) (p : List α) :
    val f x (p.map (scale a)) = a * val f x p := by
  induction p with
  | nil => simp [val]
  | cons b p ih =>
    rw [List.map_cons,val,hf.multiple,ih,val]
    ring

theorem Reads.list : Reads (val f x) := by
  refine ⟨?_,?_,val_add hf x,val_mul hf x,val_scale hf x⟩
  · intro a
    change val f x (if a == 0 then [] else [num a]) = _
    by_cases h : a = 0 <;> simp [val,hf.number,h]
  · intro p h
    change p.isEmpty = true at h
    cases p <;> simp_all [val]

lemma val_X : val f x X = x := by simp [X,val,hf.number]

end Zolotarev.Exact
