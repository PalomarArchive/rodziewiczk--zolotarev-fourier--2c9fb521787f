module
public import Zolotarev.ExactDeriv
@[expose] public section

/-! Composition in either variable of a bivariate polynomial. -/

namespace Zolotarev.Exact
open Ops Frac

def toS (p : Poly) : Bi := ⟨p.data.map num,p.den,p.pos⟩
def toX (p : Poly) : Bi := ⟨[p.data],p.den,p.pos⟩
def S : Bi := whole X
def argX := toX variableX

lemma read₂ (x s : ℝ) : Reads (val (atReal x) s) := (read_real x).list s

variable (x s : ℝ)

lemma readMap (p : List ℤ) :
    val (atReal x) s (p.map num) = atReal s p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.map_cons,val,(read_real x).number,ih]
    rfl

lemma readS (p : Poly) : Frac.read (val (atReal x) s) (toS p) = eval s p := by
  rw [toS,Frac.read,readMap]
  rfl

lemma readX (p : Poly) : Frac.read (val (atReal x) s) (toX p) = eval x p := by
  simp [toX,Frac.read,val,eval]

lemma readVarS : Frac.read (val (atReal x) s) S = s := by
  simp [S,whole,Frac.read,val_X (read_real x)]

lemma readArg : Frac.read (val (atReal x) s) argX = x := by
  rw [argX,readX,eval,variable_read]

def substituteData (q : Bi) : List ℤ → Bi
  | [] => 0
  | a::p => lit a 1 + q*substituteData q p

def substitute (p : Poly) (q : Bi) : Bi :=
  let v := substituteData q p.data
  ⟨v.data,v.den*p.den,Nat.mul_pos v.pos p.pos⟩

lemma sub_data (p : List ℤ) (q : Bi) :
    eval₂ x s (substituteData q p) = atReal (eval₂ x s q) p := by
  induction p with
  | nil => rw [eval₂,substituteData,read_nat (read₂ _ _)];simp [atReal,val]
  | cons a p ih =>
    unfold eval₂ at *
    rw [substituteData,read_add (read₂ _ _),read_mul (read₂ _ _),read_lit (read₂ _ _),ih]
    simp [atReal,val]

theorem readSub (p : Poly) (q : Bi) :
    Frac.read (val (atReal x) s) (substitute p q) = eval (Frac.read (val (atReal x) s) q) p := by
  have he : eval₂ x s (substitute p q) = eval₂ x s (substituteData q p.data)/p.den := by
    simp only [substitute,eval₂,Frac.read,Nat.cast_mul,div_div]
  rw [sub_data] at he
  exact he

end Zolotarev.Exact
