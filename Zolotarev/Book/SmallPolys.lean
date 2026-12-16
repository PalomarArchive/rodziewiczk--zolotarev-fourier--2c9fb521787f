module
public import Zolotarev.Book.ProfilePoly
@[expose] public section

/-! Generate the two degree-varying tests directly from polynomial integrals. -/
namespace Zolotarev.Book
open Exact Exact.Frac

def envelopePower {R : Type} [Mul R] [Sub R] [Pow R ℕ] [∀ n : ℕ, OfNat R n]
    (c : ℤ → ℕ → R) (k : ℕ) (y : R) :=
  (1-y)^(k/2)*(1-y*c 1 2-y^2*c 1 8-y^3*c 1 16)^(k%2)

def fourth {R : Type} [Mul R] [Add R] [Sub R] [Pow R ℕ] [∀ n : ℕ, OfNat R n]
    (c : ℤ → ℕ → R) (y : R) :=
  1-y*c 1 2+y^2*c 1 8-y^3*c 1 48+y^4*c 1 384

def polyHeat (k : ℕ) : Poly :=
  integrate (S^2*polyRatio 33 32*(fourth polyRatio (argX*S^2))^k) 0 (lit 11 7)

def polyPiece (k : ℕ) (W q : Bi) : Poly :=
  integrate (S^2*W*envelopePower polyRatio k (argX*q)) 0 (lit 11 7)

def polyV (n : ℕ) : Poly :=
  polyPiece (n-1) (polyRatio 33 32) polyBend +
  polyHeat (n-1)
def polyJ (n : ℕ) : Poly :=
  (1-variableX*lit 3 16)*polyPiece (n-2) polyHigh polyBend

def limitSq (n : ℕ) (c : Frac ℤ) := 9 * lit 157 50 * c^2 * (lit 2 n)^3
def smallTest (n : ℕ) :=
  positive (promote (limitSq n (lit 11 36))-variableX^3*(polyV n)^2) &&
  positive (promote (limitSq n (lit 23 48))-variableX^3*(polyV n+polyJ n)^2)

set_option maxHeartbeats 26000000
set_option maxRecDepth 8192

theorem small_checks {n : ℕ} (hn : 2 ≤ n) (hn' : n < 14) : smallTest n = true := by
  interval_cases n <;> decide +kernel

end Zolotarev.Book
