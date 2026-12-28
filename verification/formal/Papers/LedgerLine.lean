import Papers.LedgerMid
/-! Straight interpolation of any part of a cumulative jump. -/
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

def blend (u : ℝ) (x y : E) : E := (1-u) • x+u • y
def line (u : ℝ) (A B : Entry E ι) : Entry E ι :=
  (A.1,fun i => (1-u)*A.2.1 i+u*B.2.1 i,blend u A.2.2 B.2.2)

omit [Fintype ι] in
lemma line_same (u : ℝ) (A : Entry E ι) : line u A A=A := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
  · change (1-u)*A.2.1 i+u*A.2.1 i=A.2.1 i;ring
  change blend u A.2.2 A.2.2=A.2.2;unfold blend;module

lemma line_sum (u : ℝ) (A B : Entry E ι) :
    amount (line u A B).2.1=(1-u)*amount A.2.1+u*amount B.2.1 := by
  simp only [line,amount,Finset.sum_add_distrib,Finset.mul_sum]

lemma stamp_line (u : ℝ) (h : A.1=B.1) :
    stamp (line u A B)=(1-u)*stamp A+u*stamp B := by
  rw [stamp,line_sum,stamp,stamp];simp only [line,h];ring

lemma Step.mix (h : Step P X δ K A B) (g : Step P X δ K C D)
    (h₁ : A.1=C.1) (h₂ : B.1=D.1) (hu : u ∈ Icc (0:ℝ) 1) :
    Step P X δ K (line u A C) (line u B D) := by
  have hp := sub_nonneg.mpr hu.2
  refine ⟨h.start,h.stop,h.time,?_,?_,?_,?_,?_⟩
  · intro i
    exact add_le_add (mul_le_mul_of_nonneg_left (h.grow i) hp) (mul_le_mul_of_nonneg_left
      (g.grow i) hu.1)
  · rw [line_sum,line_sum]
    change ‖blend u B.2.2 D.2.2-blend u A.2.2 C.2.2‖ ≤ _
    rw [blend,blend,add_sub_add_comm,← smul_sub,← smul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg hu.1]
    linarith only [mul_le_mul_of_nonneg_left h.cost hp,mul_le_mul_of_nonneg_left g.cost hu.1]
  · intro i
    have hi := g.active i
    rw [← h₁,← h₂] at hi
    simp only [line]
    linarith only [mul_le_mul_of_nonneg_left (h.active i) hp,mul_le_mul_of_nonneg_left hi hu.1]
  · intro z
    have hi := g.drift z
    rw [← h₁,← h₂] at hi
    simp only [line,blend,inner_sub_left,real_inner_smul_left,inner_add_left]
    rw [inner_sub_left] at hi
    have h' := h.drift z
    rw [inner_sub_left] at h'
    apply le_trans _ ((add_le_add (mul_le_mul_of_nonneg_left h' hp)
      (mul_le_mul_of_nonneg_left hi hu.1)).trans ?_)
    · exact le_of_eq (by ring)
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)
  intro z hz
  have hi := g.policy z hz
  rw [← h₁,← h₂] at hi
  rw [line_sum,line_sum]
  simp only [line,blend,real_inner_smul_left,inner_add_left]
  linarith only [mul_le_mul_of_nonneg_left (h.policy _ hz) hp,mul_le_mul_of_nonneg_left hi hu.1]

lemma Step.sectional (h : Step P X δ K A B) (he : A.1=B.1) (huv : u ≤ v) :
    Step P X δ K (line u A B) (line v A B) := by
  have hp := sub_nonneg.mpr huv
  have ee (i : ι) : (line v A B).2.1 i-(line u A B).2.1 i=(v-u)*(B.2.1 i-A.2.1 i) := by
    simp only [line];ring
  have ey : (line v A B).2.2-(line u A B).2.2=(v-u) • (B.2.2-A.2.2) := by
    simp only [line,blend];module
  refine ⟨h.start,h.time.trans h.stop,le_rfl,?_,?_,?_,?_,?_⟩
  · intro i;apply sub_nonneg.mp;rw [ee];exact mul_nonneg hp (sub_nonneg.mpr (h.grow i))
  · rw [ey,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,line_sum,line_sum]
    linarith only [mul_le_mul_of_nonneg_left h.cost hp]
  · intro i
    have hi := h.active i
    rw [← he] at hi
    rw [ee]
    simp only [line];linarith only [mul_le_mul_of_nonneg_left hi hp]
  · intro z
    have hi := h.drift z
    rw [← he] at hi
    rw [ey,real_inner_smul_left]
    apply (mul_le_mul_of_nonneg_left hi hp).trans
    rw [Finset.mul_sum]
    apply le_of_eq;apply Finset.sum_congr rfl;intro i _
    rw [ee];simp only [line];ring
  simp [line]

end PL01.Family.Interp.Billiard
