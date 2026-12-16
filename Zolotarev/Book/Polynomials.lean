module
public import Zolotarev.Book.Lower
@[expose] public section

/-! The two nonconstant Taylor coefficients are determined by contact of
the bound at n = 2. Clear the factors t in the constant term and 4t³ in
the other three. Keep the row at zero in factored form. -/

namespace Zolotarev.Book
open Exact Exact.Frac

section
variable {R : Type} [Add R] [Mul R] [Sub R] [Pow R ℕ] [∀ n : ℕ, OfNat R n]
  (c : ℤ → ℕ → R)

def slack (b : R) := (1-6*b-b*b)^2*c 1 50
def value (b : R) := b*c 1 3 + slack c b
def slope (b : R) := c 1 18 - 2*(1-b^2)*slack c b
def curvature (b : R) :=
  (241-744*b-1320*b^2+1824*b^3+1080*b^4-1080*b^5)*c 1 1800 +
    c 2 5*(1-b^2)*(5-6*b^2)*slack c b

def primitive (b t : R) :=
  value c b - slope c b*t + curvature c b*t^2 - c 2 3*b^2*t^3

def primitiveD (b t : R) :=
  2*curvature c b*t - slope c b - 2*b^2*t^2

def profile (b t : R) :=
  let x := t * lowerRate c t
  1+value c b + (2*(1-b^2)*x-1)*primitive c b t -
    (x-t*(1-t))*primitiveD c b t - c 1 1575*t^3

def radius (t : R) := 1+c 1 6*t+c 7 360*t^2

def checks (b t : R) : R × R × R × R :=
  let T := profile c b t
  (primitive c b t,c 1 3-primitiveD c b t,T-c 1 2*radius c t,
    t*(lowerRate c t*T-1)-2*(1-t)*(1-lowerY c (b^2) t))

def tests (b t : R) : R × R × R × R :=
  let r := lowerRate c t
  let rp := upperRate c t
  let xp := t*rp
  let z := b^2
  let α := 1-z
  let D := α*rp
  let u := α*xp
  let L := 1-t
  let k := 1-c 1 2*t
  let f := primitive c b t
  let T := profile c b t
  let Y := modelY c z t
  let Ym := lowerY c z t
  let h := (1-t^5)*quartic c z t
  let W := h*k*b^2
  let Z := h*(L+(1+t)*c 1 2*z*xp)*b
  let X := r^2*radius c t*Y
  let F := t*(r^2*T^2-X*T-2*u*(r*Z+2*u*W)
    -r*t^4*Y*((1+k)^2+c 1 4*xp))-r*(1-Ym)*(1-L*Ym)
  let A := (4*t^3*D*(2*r^2*T*f-X*f-r*Z-4*u*W)
    +2*t*r*(1-Y)*(t*(r*T^2-1)-(1-Ym^2)*L))*r*α
  let B := (4*t^3*D*(r^2*f^2-W)+4*t^2*r^2*(1-Y)*f*T)*r*α-rp*Ym*L*(1-Ym)^2
  let H := 2*t^2*r^3*α*(1-Y)*f^2
  let row := 4*t^3*81*α^2*slack c b*L^26
  (F,A-row,B-row*(2*b*c 1 3+slack c b),H)

end

def polynomials := tests polyRatio varThird S
def prelim := checks polyRatio varThird S

noncomputable def expressions (b t : ℝ) := tests ratio b t
noncomputable def elementary (b t : ℝ) := checks ratio b t

end Zolotarev.Book
