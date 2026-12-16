module
public import Zolotarev.Book.Polynomials
@[expose] public section

namespace Zolotarev.Book
open Exact Exact.Frac

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem interpret (b t : ℝ) :
    (eval₂ (3*b) t polynomials.1, eval₂ (3*b) t polynomials.2.1,
      eval₂ (3*b) t polynomials.2.2.1, eval₂ (3*b) t polynomials.2.2.2) = expressions b t := by
  have hx : read (val (atReal (3*b)) t) varThird = b := by
    rw [varThird,polyRatio,read_mul (read₂ _ _),read_lit (read₂ _ _),readArg]
    norm_num
    ring
  simp only [polynomials,expressions,tests,profile,primitive,primitiveD,slope,curvature,
    value,slack,radius,modelY,upperRate,lowerRate,quartic,lowerW,lowerY,coefficients5,
    coefficients,sequence4,eval₂,polyRatio,read_add (read₂ (3*b) t),read_mul (read₂ (3*b) t),
    read_pow (read₂ (3*b) t),read_sub (read₂ (3*b) t),read_nat (read₂ (3*b) t),
    read_lit (read₂ (3*b) t),readVarS,hx,Nat.cast_ofNat,Nat.cast_one]
  rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem interpret_checks (b t : ℝ) :
    (eval₂ (3*b) t prelim.1, eval₂ (3*b) t prelim.2.1,
      eval₂ (3*b) t prelim.2.2.1, eval₂ (3*b) t prelim.2.2.2) = elementary b t := by
  have hx : read (val (atReal (3*b)) t) varThird = b := by
    rw [varThird,polyRatio,read_mul (read₂ _ _),read_lit (read₂ _ _),readArg]
    norm_num
    ring
  simp only [prelim,elementary,checks,profile,primitive,primitiveD,slope,curvature,
    value,slack,radius,lowerRate,lowerW,lowerY,coefficients5,
    sequence4,eval₂,polyRatio,read_add (read₂ (3*b) t),read_mul (read₂ (3*b) t),
    read_pow (read₂ (3*b) t),read_sub (read₂ (3*b) t),read_nat (read₂ (3*b) t),
    read_lit (read₂ (3*b) t),readVarS,hx,Nat.cast_ofNat,Nat.cast_one]
  rfl

end Zolotarev.Book
