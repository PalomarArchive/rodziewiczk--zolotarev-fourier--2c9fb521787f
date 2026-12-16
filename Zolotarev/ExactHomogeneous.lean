module
public import Zolotarev.ExactTwo
@[expose] public section

/-! The integer homogeneous form of a polynomial on a thousandth grid.
At t ≥ 0 its argument is (a+bt)/(1000(1+t)). -/

namespace Zolotarev.Exact.Box
open Ops Frac Set

variable {α : Type} [Ops α] {f : α → ℝ} {a b d : ℕ} {x t : ℝ}

def linear (a b : ℕ) (p : List α) :=
  addList (p.map (scale a)) (bump (p.map (scale b)))

def denom : ℕ → List ℤ
  | 0 => [1]
  | d+1 => linear 1000 1000 (denom d)

def column (p : List ℤ) (a : α) := p.map (fun v => scale v a)

def hom (a b : ℕ) : ℕ → List α → List α
  | 0,p => [p.headD (num 0)]
  | d+1,p => addList (column (denom (d+1)) (p.headD (num 0))) (linear a b (hom a b d p.tail))

noncomputable def normal (t : ℝ) (d : ℕ) := (1000*(1+t))^d

lemma normal_pos (ht : 0 ≤ t) (d : ℕ) : 0 < normal t d := by unfold normal;positivity

lemma chart (hx : x ∈ Ico ((a:ℝ)/1000) ((b:ℝ)/1000)) :
    ∃ t : ℝ, 0 ≤ t ∧ a+b*t = x*(1000*(1+t)) := by
  have hd : 0 < b-1000*x := by linarith [hx.2]
  refine ⟨(1000*x-a)/(b-1000*x),div_nonneg (by linarith [hx.1]) hd.le,?_⟩
  field_simp
  ring

lemma linear_eq (hf : Reads f) (t : ℝ) (a b : ℕ) (p : List α) :
    val f t (linear a b p) = (a+b*t)*val f t p := by
  rw [linear,val_add hf,val_bump hf,val_scale hf,val_scale hf]
  push_cast
  ring

theorem denom_eq (t : ℝ) (d : ℕ) : atReal t (denom d) = normal t d := by
  induction d with
  | zero => simp [denom,atReal,val,normal]
  | succ d ih =>
    unfold atReal at *
    rw [denom,linear_eq integers,ih]
    unfold normal
    push_cast
    ring

lemma column_eq (hf : Reads f) (t : ℝ) (p : List ℤ) (a : α) :
    val f t (column p a) = atReal t p*f a := by
  induction p with
  | nil => simp [column,atReal,val]
  | cons c p ih =>
    rw [column,List.map_cons,val,hf.multiple,← column,ih,atReal,val]
    ring

lemma split_val (hf : Reads f) (x : ℝ) (p : List α) :
    val f x p = f (p.headD (num 0)) + x*val f x p.tail := by
  cases p <;> simp [val,hf.number]

theorem hom_eq (hf : Reads f) (he : a+b*t = x*(1000*(1+t)))
    {p : List α} (hp : p.length ≤ d+1) :
    val f t (hom a b d p) = normal t d * val f x p := by
  induction d generalizing p with
  | zero =>
    have ht : p.tail = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_tail];omega)
    rw [hom,val,val,split_val hf x,ht,val,normal,pow_zero]
    ring
  | succ d ih =>
    have ht : p.tail.length ≤ d+1 := by rw [List.length_tail];omega
    rw [hom,val_add hf,column_eq hf,denom_eq,linear_eq hf,ih ht,he,split_val hf x p]
    unfold normal
    ring

end Zolotarev.Exact.Box
