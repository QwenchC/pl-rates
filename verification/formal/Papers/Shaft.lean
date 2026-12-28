import Papers.MassTicks
/-! Representation of the linear price and finite weighted cumulative sums. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open BoundedContinuousFunction
open scoped Classical
namespace Dual
variable (D : Dual P δ X L)

def tail (P : Arena E ι) (X : ℝ → E) (s : ℝ) (z : E) : Readout ι P.T :=
  let f := fun j : Tick ι P.T =>
    if s ≤ j.pt then ⟪P.normal j.lab (X j.pt),z⟫ else 0
  if h : ∃ C : ℝ, ∀ j, ‖f j‖ ≤ C then
    ofNormedAddCommGroup f continuous_of_discreteTopology h.choose h.choose_spec
  else 0

lemma tail_apply (H : Pilot P.T P.x X L) (s : ℝ) (z : E) (j : Tick ι P.T) :
    tail P X s z j=if s ≤ j.pt then ⟪P.normal j.lab (X j.pt),z⟫ else 0 := by
  unfold tail
  dsimp only
  split
  · rfl
  next h =>
    exfalso
    obtain ⟨K,hk,hk'⟩ := H.normal_bound
    apply h;refine ⟨K*‖z‖,?_⟩
    intro i;split
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (hk' _ _ i.atTime) (norm_nonneg _))
    rw [norm_zero];positivity

def priceMap (s : ℝ) : E →ₗ[ℝ] ℝ where
  toFun z := D.F (z,tail P X s z)
  map_add' z y := by
    rw [← map_add]
    congr 1;ext j
    · rfl
    simp only [Prod.snd_add,BoundedContinuousFunction.add_apply,tail_apply D.best.pilot]
    split <;> simp [inner_add_right]
  map_smul' c z := by
    rw [RingHom.id_apply,← map_smul]
    congr 1;ext j
    · rfl
    change tail P X s (c • z) j=c*tail P X s z j
    rw [tail_apply D.best.pilot,tail_apply D.best.pilot]
    split <;> simp [real_inner_smul_right]

section
variable [FiniteDimensional ℝ E]
def shaft (s : ℝ) : E :=
  (InnerProductSpace.toDual ℝ E).symm (D.priceMap s).toContinuousLinearMap

lemma shaft_eq (s : ℝ) (z : E) : ⟪D.shaft s,z⟫=D.F (z,tail P X s z) := by
  rw [← InnerProductSpace.toDual_apply_apply,shaft,LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma pay (s t : ℝ) (z : E) :
    ⟪D.shaft t-D.shaft s,z⟫=D.μ (tail P X s z-tail P X t z) := by
  rw [inner_sub_left,D.shaft_eq,D.shaft_eq,← map_sub]
  change _ = -D.F (0,_)
  rw [← map_neg]
  simp
end

def rangeWeight (s t : ℝ) (f : ι → ℝ) : Readout ι T :=
  ∑ i, f i • (flag i t-flag i s)

lemma range_apply (h : s ≤ t) (f : ι → ℝ) (j : Tick ι T) :
    rangeWeight s t f j = if s ≤ j.pt ∧ j.pt<t then f j.lab else 0 := by
  have he : (∑ i, f i • (flag i t-flag i s) : Readout ι T) j =
      ∑ i, f i*((flag i t-flag i s) : Readout ι T) j := by
    exact map_sum (BoundedContinuousFunction.evalCLM ℝ j) _ _
  rw [rangeWeight,he]
  simp_rw [flag_gap _ h]
  split
  · next ht => simp [ht.1,ht.2]
  next h' => simp [h']

lemma range_value (s t : ℝ) (f : ι → ℝ) :
    D.μ (rangeWeight s t f)=∑ i, f i*(D.mass t i-D.mass s i) := by
  simp only [rangeWeight,map_sum,map_smul,smul_eq_mul,map_sub,mass]

end Dual

end PL01.Family.Interp.Billiard
