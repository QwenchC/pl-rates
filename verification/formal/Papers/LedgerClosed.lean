import Papers.LedgerStep
/-! Closure of the two-point inequalities and boundedness over a bounded clock. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
variable {A B C D : Entry E ι} {K : ℝ}

lemma closed_step (P : Arena E ι) (hc : Continuous X) (δ K : ℝ) :
    IsClosed {w : Entry E ι × Entry E ι | Step P X δ K w.1 w.2} := by
  let S := {w : Entry E ι × Entry E ι | Step P X δ K w.1 w.2}
  apply isClosed_of_closure_subset
  rintro ⟨A,B⟩ h
  have get (f g : Entry E ι × Entry E ι → ℝ) (hf : Continuous f) (hg : Continuous g)
      (he : ∀ A B, Step P X δ K A B → f (A,B) ≤ g (A,B)) : f (A,B) ≤ g (A,B) :=
    closure_minimal (show S ⊆ {w | f w ≤ g w} from fun ⟨u,v⟩ => he u v)
      (isClosed_le hf hg) h
  constructor
  · exact get (fun _ => 0) (fun p => p.1.1) continuous_const (by fun_prop) (fun _ _ => Step.start)
  · exact get (fun p => p.2.1) (fun _ => P.T) (by fun_prop) continuous_const (fun _ _ => Step.stop)
  · exact get (fun p => p.1.1) (fun p => p.2.1) (by fun_prop) (by fun_prop) (fun _ _ => Step.time)
  · intro i
    exact get (fun p => p.1.2.1 i) (fun p => p.2.2.1 i) (by fun_prop) (by fun_prop)
      (fun _ _ h => h.grow i)
  · exact get (fun p => ‖p.2.2.2-p.1.2.2‖) (fun p => K*(amount p.2.2.1-amount p.1.2.1))
      (by fun_prop) (by unfold amount;fun_prop) (fun _ _ => Step.cost)
  · intro i
    exact get (fun p => (δ-P.slack i p.1.1 (X p.1.1)-(K+P.a*P.T)*(p.2.1-p.1.1))*
      (p.2.2.1 i-p.1.2.1 i)) (fun _ => 0) (by unfold Arena.slack;fun_prop) continuous_const
      (fun _ _ h => h.active i)
  · intro z
    exact get (fun p => ⟪p.2.2.2-p.1.2.2,z⟫) (fun p => ∑ i,
      (⟪P.normal i (X p.1.1),z⟫+P.l*(p.2.1-p.1.1)*‖z‖)*(p.2.2.1 i-p.1.2.1 i))
      (by fun_prop) (by unfold Arena.normal;fun_prop) (fun _ _ h => h.drift z)
  intro z hz
  exact get (fun p => (p.2.1-p.1.1)*(⟪p.1.2.2,z⟫-‖z‖))
    (fun p => ⟪p.1.2.2,X p.2.1-X p.1.1⟫-‖X p.2.1-X p.1.1‖+
      K*(2*(p.2.1-p.1.1))*(amount p.2.2.1-amount p.1.2.1))
    (by fun_prop) (by unfold amount;fun_prop) (fun _ _ h => h.policy z hz)

lemma bounded_graph {W : Set (Entry E ι)} (hk : 0 ≤ K) (h : Fill.Coherent (Step P X δ K)
    stamp (stamp A) (stamp B) W) (hA : A ∈ W) : Bornology.IsBounded W := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨‖A‖+(1+K)*(stamp B-stamp A),?_⟩
  intro Z hZ
  have he : Step P X δ K A Z := by
    rcases h.2 _ hA _ hZ with he|he
    · exact he
    have e := he.eq hk (le_antisymm he.up (h.1 _ hZ).1);exact e ▸ he
  linarith only [norm_sub_norm_le Z A,he.length hk,
    mul_le_mul_of_nonneg_left (h.1 _ hZ).2 (show 0 ≤ 1+K by positivity)]

end PL01.Family.Interp.Billiard
