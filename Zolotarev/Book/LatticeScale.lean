module
public import Zolotarev.Book.LatticeRead
public import Zolotarev.Book.LatticeMoment
@[expose] public section

/-! Scale the signed Fourier integral and extend it by zero to the half-line. -/
noncomputable section
namespace Zolotarev.Book.Lattice
open Set Real Direct MeasureTheory Filter Topology

def variance (n : ℕ) (b : ℝ) := (n:ℝ)*(1-b^2)
def zoom (n : ℕ) (b : ℝ) := √(variance n b/2)
def window (s : ℝ) := Ioo (0:ℝ) (s*(π/2))
def rescaled (n : ℕ) (b : ℝ) :=
  (window (zoom n b)).indicator (fun z => response b n (z/zoom n b))

variable {b v : ℝ} {n : ℕ}

lemma variance_pos (hn : 0 < n) (hb : b ∈ Icc (0:ℝ) (1/6)) : 0 < variance n b :=
  mul_pos (by positivity) (by nlinarith [hb.1,hb.2])

lemma zoom_pos (hn : 0 < n) (hb : b ∈ Icc (0:ℝ) (1/6)) : 0 < zoom n b :=
  sqrt_pos.mpr (by have := variance_pos hn hb;positivity)

lemma zoom_eq (hn : 0 < n) (hb : b ∈ Icc (0:ℝ) (1/6)) (v : ℝ) :
    variance n b * (v/zoom n b)^2 = 2*v^2 := by
  have hh := variance_pos hn hb
  rw [div_pow,zoom,sq_sqrt (by positivity)]
  field_simp

lemma zoom_mem (hn : 0 < n) (hb : b ∈ Icc (0:ℝ) (1/6)) (hv : v ∈ window (zoom n b)) :
    v/zoom n b ∈ Ioc 0 (π/2) := by
  have hs := zoom_pos hn hb
  exact ⟨div_pos hv.1 hs,(div_le_iff₀ hs).mpr (by rw [mul_comm];exact hv.2.le)⟩

lemma rescaled_eq (hn : 0 < n) (hb : b ∈ Icc (0:ℝ) (1/6)) (hv : v ∈ window (zoom n b)) :
    rescaled n b v = heat 1 v * latticeValue (v/zoom n b) (Z b (v/zoom n b)^n) := by
  rw [rescaled,indicator_of_mem hv,response_eq]
  have he : heat (n*(1-b^2)/2) (v/zoom n b) = heat 1 v := by
    unfold heat
    rw [show (n:ℝ)*(1-b^2)/2*(v/zoom n b)^2 = 1*v^2 by
      have hh := zoom_eq hn hb v
      unfold variance at hh
      linarith only [hh]]
  rw [he]

lemma envelope (hb : b ∈ Icc (0:ℝ) (1/6)) (n : ℕ) (v : ℝ) :
    ‖rescaled n b v‖ ≤ major v := by
  by_cases hv : v ∈ window (zoom n b)
  · have hn : 0 < n := Nat.pos_of_ne_zero (by
      intro he
      simp [window,zoom,variance,he] at hv)
    rw [rescaled_eq hn hb hv,Real.norm_eq_abs,abs_mul,abs_of_pos (heat_pos _ _)]
    have hh := (signed_bounds hb (zoom_mem hn hb hv) (show variance n b = n*(1-b^2) from rfl)).1
    rw [zoom_eq hn hb] at hh
    exact mul_le_mul_of_nonneg_left hh (heat_pos _ _).le
  rw [rescaled,indicator_of_notMem hv,norm_zero]
  exact mul_nonneg (heat_pos _ _).le (by positivity)

lemma response_measurable (b : ℝ) (n : ℕ) : Measurable (response b n) := by
  have hc : Continuous (coin b) := by
    rw [show coin b = fun w => ((cos w*cos (b*w)+b*sin w*sin (b*w) : ℝ):ℂ) +
        ((cos w*sin (b*w)-b*sin w*cos (b*w) : ℝ):ℂ)*Complex.I by
      funext w; apply Complex.ext <;> simp only [coin,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im] <;> ring]
    fun_prop
  have hf : Measurable freq := measurable_const.sub
    (continuous_cos.measurable.div continuous_sinc.measurable)
  unfold response latticeValue
  exact (Complex.continuous_re.comp (hc.pow n)).measurable.sub
    (((measurable_const.sub hf).div measurable_id).mul
      (Complex.continuous_im.comp (hc.pow n)).measurable)

lemma rescaled_measurable (n : ℕ) (b : ℝ) : Measurable (rescaled n b) :=
  ((response_measurable b n).comp (measurable_id.div_const _)).indicator measurableSet_Ioo

lemma undo_zoom (hn : 0 < n) (hb : b ∈ Icc (0:ℝ) (1/6)) :
    unitRate 1*(∫ v in Ioi (0:ℝ), rescaled n b v) =
    unitRate (variance n b/2)*(∫ w in Ioo (0:ℝ) (π/2), response b n w) := by
  have hs := zoom_pos hn hb
  rw [rescaled,setIntegral_indicator (show MeasurableSet (window _) from measurableSet_Ioo),
    inter_eq_self_of_subset_right (show window _ ⊆ Ioi 0 from fun _ hx => hx.1),
    window,← scale_Ioo _ (by positivity : 0 ≤ π/2) hs.le]
  simp_rw [mul_div_cancel_left₀ _ hs.ne']
  rw [← mul_assoc,unitRate,unitRate,sqrt_one,zoom]
  ring

end Zolotarev.Book.Lattice
