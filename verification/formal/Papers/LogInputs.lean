import Papers.QuadraticNumbers
/-! Two explicit external number-theory inputs in Paper II. Both are ordinary propositions passed to theorems. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {κ : Param} {a b c d e t z w x y r p l v K : ℝ}

def HermiteLindemann := ∀ z : ℂ, z≠0 → IsAlgebraic ℚ z → Transcendental ℚ (Complex.exp z)
def GelfondSchneider := ∀ z : ℂ, Complex.exp z≠1 → IsAlgebraic ℚ (Complex.exp z) →
  ∀ K : ℝ, IsAlgebraic ℚ K → Irrational K → Transcendental ℚ (Complex.exp (K*z))

structure AngleNumber (t : ℝ) : Prop where
  hs : IsAlgebraic ℚ (sin t)
  hc : IsAlgebraic ℚ (cos t)

lemma AngleNumber.of_sin (h : IsAlgebraic ℚ (sin t)) : AngleNumber t :=
  ⟨h,IsAlgebraic.of_pow (n:=2) (by decide)
    (by rw [cos_sq'];exact (isAlgebraic_one (R:=ℚ)).sub (h.pow 2))⟩

lemma as_angle (h : IsAlgebraic ℚ x) : AngleNumber (arctan x) := by
  apply AngleNumber.of_sin
  rw [sin_arctan]
  exact alg_div h (alg_sqrt (isAlgebraic_one.add (h.pow 2)))

lemma AngleNumber.sub (h : AngleNumber x) (k : AngleNumber y) : AngleNumber (x-y) := by
  apply AngleNumber.of_sin
  rw [sin_sub]
  exact (h.hs.mul k.hc).sub (h.hc.mul k.hs)

lemma AngleNumber.exp (h : AngleNumber t) : IsAlgebraic ℚ (Complex.exp (t*Complex.I)) := by
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  exact (alg_of_real h.hc).add ((alg_of_real h.hs).mul (Complex.isIntegral_I ℚ).isAlgebraic)

lemma AngleNumber.no_flat (h : AngleNumber t) (H : HermiteLindemann) (ht : 0<t) :
    Transcendental ℚ t :=
  fun e => H _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero)
    ((alg_of_real e).mul (Complex.isIntegral_I ℚ).isAlgebraic) h.exp

lemma AngleNumber.no_turn (h : AngleNumber t) (H : GelfondSchneider)
    (ht : t∈Ioo 0 (π/2)) (hk : IsAlgebraic ℚ K) (hi : Irrational K) : ¬ AngleNumber (K*t) := by
  have he : Complex.exp (t*Complex.I)≠1 := by
    intro e
    apply (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,pi_pos])).ne'
    rw [← Complex.exp_ofReal_mul_I_im,e,Complex.one_im]
  intro e
  apply H _ he h.exp K hk hi
  simpa only [Complex.ofReal_mul,mul_assoc] using e.exp

structure Arithmetic (κ : Param) : Prop where
  a : IsAlgebraic ℚ κ.a
  m : IsAlgebraic ℚ κ.m

namespace Arithmetic
variable (H : Arithmetic κ)
include H
lemma bnum : IsAlgebraic ℚ κ.b := alg_div (H.a.add H.m) H.a
lemma knum : IsAlgebraic ℚ κ.K := alg_sqrt H.bnum
lemma nnum : IsAlgebraic ℚ κ.n := isAlgebraic_one.sub H.m
lemma pnum : IsAlgebraic ℚ κ.p := alg_div H.a (isAlgebraic_one.add H.a)
end Arithmetic

end PL01.Family.RealSigns.Rates
