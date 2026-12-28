import Papers.BlockLine
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open _root_.PL01.Family.Lift
variable {m n : ℕ} {p ℓ e Q r s h η : ℝ} {D : Smooth Plane} {v U Y : Plane}

namespace Block
variable (K : Block E m n)

variable (H : Valid p ℓ) (L : Anchor D v Y p ℓ e Q)
include H L

lemma wall (z : E) :
    Q+⟪K.J (D.g Y),z⟫+p/2*‖z-K.J Y‖^2 ≤ (K.model D H).f z := by
  have hs := K.support H D (le_refl p) (K.J Y) z (by rw [back]; exact L.support _)
  have hv : (K.model D H).f (K.J Y)=Q := by simp [model,L.optimal]
  have hg : (K.model D H).g (K.J Y)=K.J (D.g Y) := by simp [model]
  rw [hv,hg,inner_sub_right,K.J.inner_map_map,L.center,sub_zero] at hs
  exact hs

theorem hidden (hp' : p<1) (he : 0≤e) :
    Hidden (K.model D H) (K.read D H v) (basis K.J) (basis K.A) (basis K.B)
      p Q (ca p e ‖D.g Y‖) (cb p e ‖D.g Y‖) := by
  have h (i : Fin 2) : ‖basis K.J i‖=1 :=
    ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.comp_linearIsometry K.J).1 i
  refine ⟨H.hp,fun i => basis_normal (h i) (K.ja _),fun i => basis_normal (h i) (K.jb _),
    K.J (D.g Y),K.J Y,K.wall H L,fun x r s => ?_,fun x r s => ?_⟩
  · rw [mass_eq,mass_eq]
    exact K.observable D H v x r s _
  rw [mass_eq,sqrt_sq (norm_nonneg _)]
  exact K.line H L hp' he x r s

end Block

def limitFee (m n : ℕ) (p e η Q : ℝ) :=
  2*η*Q/(p*(1-p)^2)*((2+e)^2/((m:ℝ)-2)+(1+p+e)^2/((n:ℝ)-2))

lemma exact_fee (m n : ℕ) (L : Anchor D v Y p ℓ e Q) :
    reserve m n p (ca p e ‖D.g Y‖) (cb p e ‖D.g Y‖)=
      limitFee m n p e (‖D.g 0‖^2/2) Q := by
  unfold reserve pen ca cb limitFee
  simp only [mul_pow,L.norm,div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

variable [MeasurableSpace E] [BorelSpace E]

theorem right_gain (H : Valid p ℓ) (he : 0≤e) (hp : p<1)
    (L : Anchor D v Y p ℓ e Q) (hm : 2 < m) (hn : 2 < n)
    (hd : 2+m+n ≤ finrank ℝ E) :
    Q-value E p ℓ e ≤ limitFee m n p e (‖D.g 0‖^2/2) Q := by
  obtain ⟨K⟩ := block_exists hd
  have w := (K.hidden H L hp he).obstruction (K.answer D H v L) hm hn
  rw [exact_fee m n L] at w
  have hv : Q-limitFee m n p e (‖D.g 0‖^2/2) Q ≤ value E p ℓ e :=
    le_csInf ⟨_,immediate E H he 1⟩ w
  linarith only [hv]

end PL01.Family.Relative.OneQuery.Haar
