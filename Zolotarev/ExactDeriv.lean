module
public import Zolotarev.ExactPositive
public import Zolotarev.ExactIntegral
@[expose] public section

/-! Differentiation and composition for the rational Horner lists. -/

namespace Zolotarev.Exact
open Ops Frac Set

def variableX : Poly := whole X
def derivativeData : List ℤ → List ℤ
  | [] => []
  | _::p => addList p (bump (derivativeData p))

def derivative (p : Poly) : Poly := ⟨derivativeData p.data,p.den,p.pos⟩

lemma derivativeData_eq (p : List ℤ) (x : ℝ) :
    HasDerivAt (fun t => atReal t p) (atReal x (derivativeData p)) x := by
  induction p with
  | nil => simpa [derivativeData,atReal,val] using hasDerivAt_const (x := x) (0:ℝ)
  | cons a p ih =>
    unfold atReal at *
    rw [derivativeData,val_add integers,val_bump integers]
    simpa only [val,one_mul,Pi.mul_apply] using! (((hasDerivAt_id' x).mul ih).const_add (a:ℝ))

theorem derivative_eq (p : Poly) (x : ℝ) :
    HasDerivAt (fun t => eval t p) (eval x (derivative p)) x :=
  (derivativeData_eq p.data x).div_const _

def plugData (q : Poly) : List ℤ → Poly
  | [] => 0
  | a::p => lit a 1 + q*plugData q p

def plug (p q : Poly) : Poly :=
  let v := plugData q p.data
  ⟨v.data,v.den*p.den,Nat.mul_pos v.pos p.pos⟩

lemma plugData_eq (p : List ℤ) (q : Poly) (x : ℝ) :
    eval x (plugData q p) = atReal (eval x q) p := by
  induction p with
  | nil => rw [eval,plugData,read_nat (read_real _)];simp [atReal,val]
  | cons a p ih =>
    unfold eval at *
    rw [plugData,read_add (read_real _),read_mul (read_real _),read_lit (read_real _),ih]
    simp [atReal,val]

theorem plug_eq (p q : Poly) (x : ℝ) :
    eval x (plug p q) = eval (eval x q) p := by
  have he : eval x (plug p q) = eval x (plugData q p.data)/p.den := by
    simp only [plug,eval,Frac.read,Nat.cast_mul,div_div]
  rw [he,plugData_eq]
  rfl

lemma variable_read (x : ℝ) : read (atReal x) variableX = x := by
  simp [Frac.read,variableX,whole,atReal,val_X integers]

end Zolotarev.Exact
