import Papers.Effective
/-! A nonzero common projection makes the coefficients sum to one. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
open Module Submodule
open scoped Classical
variable {I : Finset ι} {A B : E × ℝ}

omit [Fintype ι] in
lemma count_pos {w : ι → ℝ} (h : ∑ i ∈ I,w i=1) : 0 < I.card := by
  by_contra! h0
  have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
  simp [he] at h

variable [FiniteDimensional ℝ E]
lemma member {S : Set ι} {N : ι → E}
    (hn : ∀ i, N i=P.l • x+P.c i)
    (hspan : y ∈ span ℝ (N '' S)) (hy : y=P.l • x+A.1)
    (hp : 0 < p) (hzy : ⟪y,z⟫=p)
    (hz : ∀ i ∈ S, ⟪N i,z⟫=p)
    (hwall : ∀ i ∈ S, ⟪P.c i,x⟫+P.d i=⟪A.1,x⟫+A.2)
    (hperp : ∀ i ∈ S, ⟪N i,y⟫=‖y‖^2) :
    A ∈ P.faces := by
  obtain ⟨I,hI,hcard,r,hr⟩ := basis_select N S hspan
  have he : ∑ i ∈ I,r i=1 := by
    apply mul_right_cancel₀ hp.ne'
    rw [one_mul,Finset.sum_mul]
    calc
      _ = ∑ i ∈ I,⟪r i • N i,z⟫ := Finset.sum_congr rfl (fun i hi =>
        by rw [real_inner_smul_left,hz i (hI hi)])
      _ = p := by rw [← sum_inner,hr,hzy]
  have hq (w : E) : ∑ i ∈ I,r i*⟪P.c i,w⟫=⟪A.1,w⟫ := by
    have hh : ∑ i ∈ I,r i*⟪N i,w⟫=⟪y,w⟫ := by
      rw [← hr,sum_inner];simp only [real_inner_smul_left]
    simp only [hn,hy,inner_add_left,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,he,
      one_mul] at hh
    exact add_left_cancel hh
  have hc : ∑ i ∈ I,r i*P.d i=A.2 := by
    have hi : ∑ i ∈ I,r i*(⟪P.c i,x⟫+P.d i)=(∑ i ∈ I,r i)*(⟪A.1,x⟫+A.2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [hwall i (hI hi)]
    simp only [mul_add,Finset.sum_add_distrib,hq,he,one_mul] at hi
    exact add_left_cancel hi
  apply Determines.mem (I:=I) _ (count_pos he) hcard
  refine ⟨?_,?_,⟨x,fun i hi => by simpa only [one_mul] using hwall i (hI hi)⟩⟩
  · intro w k b hh
    have hh' : ∑ i ∈ I,r i*(⟪P.c i,w⟫+k*P.d i)=(∑ i ∈ I,r i)*b := by
      rw [Finset.sum_mul];exact Finset.sum_congr rfl fun i hi => by rw [hh _ hi]
    simp only [mul_add,Finset.sum_add_distrib,hq,he,one_mul,
      show ∀ i,r i*(k*P.d i)=k*(r i*P.d i) from fun i => by ring,
      ← Finset.mul_sum,hc] at hh'
    exact hh'
  intro i hi
  have hv := hperp i (hI hi)
  rw [← real_inner_self_eq_norm_sq,hn,hy,inner_add_left,inner_add_left (𝕜:=ℝ) (P.l • x) A.1] at hv
  have hh := add_left_cancel hv
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hh
  linarith only [hh,congrArg (fun z => P.l*z) (hwall i (hI hi))]

end PL01.Family.Interp.Billiard
