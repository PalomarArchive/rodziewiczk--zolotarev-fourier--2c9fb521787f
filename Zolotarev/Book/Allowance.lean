module
public import Zolotarev.Book.Prices
@[expose] public section

/-! Common upper bounds on a fixed interval for the two replacement costs.
At n = 14 both exponent parameters reach the range of the sixth-power comparison. -/
noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

def price (T : ℝ) (W f : ℝ → ℝ) :=
  cubeRate T * (∫ v in Ioo (0:ℝ) d₀, v^2*W v*f v) / 3

def curve (q : ℝ → ℝ) (z : ℝ) (k : ℕ) (v : ℝ) := (√(1-z*q v))^k
def halfN (n : ℕ) := (n:ℝ)/2
def coinCurve (n : ℕ) (z : ℝ) :=
  heat ((halfN n-1/2)*z)
def priceV (n : ℕ) (z : ℝ) :=
  price (halfN n*z) lowWeight (curve bend z (n-1)) +
  price (halfN n*z) lowWeight (coinCurve n z)
def discount (z : ℝ) := 1-z*(3/16)
lemma discount_mem {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) : discount z ∈ Ioc (0:ℝ) 1 := by
  unfold discount
  constructor <;> linarith [hz.1,hz.2]

def priceJ (n : ℕ) (z : ℝ) :=
  discount z * price (halfN n*z) highWeight (curve bend z (n-2))

variable {N δ z : ℝ} {k : ℕ}

lemma curve_cont {q : ℝ → ℝ} (hq : Continuous q) (z : ℝ) (k : ℕ) :
    Continuous (curve q z k) := by
  unfold curve; fun_prop

lemma coinCurve_cont (n : ℕ) (z : ℝ) : Continuous (coinCurve n z) := by
  exact heat_cont _

lemma curve_sq {q : ℝ → ℝ} {v : ℝ} (hz : z ∈ Ioc (0:ℝ) 1)
    (hq : q v ∈ Icc (0:ℝ) 1) : (√(1-z*q v))^2 = 1-z*q v :=
  sq_sqrt (sub_nonneg.mpr ((mul_le_of_le_one_left hq.1 hz.2).trans hq.2))

lemma weight_int {f W : ℝ → ℝ} (hW : Continuous W) (hf : Continuous f) (d : ℝ) :
    IntegrableOn (fun v => v^2*W v*f v) (Ioo 0 d) :=
  ((((continuous_id'.pow 2).mul hW).mul hf).continuousOn.integrableOn_Icc).mono_set
    Ioo_subset_Icc_self

end Zolotarev.Book
