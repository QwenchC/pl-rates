import Papers.LedgerClosed
/-! Interpolation of two price and mass records at the same physical time. -/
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

def avg (x y : E) : E := (1/2:ℝ) • (x+y)
def fuse (A B : Entry E ι) : Entry E ι := (A.1,fun i => (A.2.1 i+B.2.1 i)/2,avg A.2.2 B.2.2)

omit [Fintype ι] in
lemma fuse_same (A : Entry E ι) : fuse A A=A := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
  · change (_+_)/2=A.2.1 i;ring
  change avg A.2.2 A.2.2=A.2.2;unfold avg;module

lemma fuse_sum (A B : Entry E ι) :
    amount (fuse A B).2.1=(amount A.2.1+amount B.2.1)/2 := by
  simp only [fuse,amount,← Finset.sum_div,Finset.sum_add_distrib]

lemma stamp_fuse (h : A.1=B.1) :
    stamp (fuse A B)=(stamp A+stamp B)/2 := by
  rw [stamp,fuse_sum,stamp,stamp];simp only [fuse,h];ring

lemma Step.both (h : Step P X δ K A B) (g : Step P X δ K C D)
    (h₁ : A.1=C.1) (h₂ : B.1=D.1) :
    Step P X δ K (fuse A C) (fuse B D) := by
  refine ⟨h.start,h.stop,h.time,?_,?_,?_,?_,?_⟩
  · intro i
    exact div_le_div_of_nonneg_right (add_le_add (h.grow i) (g.grow i)) (by norm_num : (0:ℝ) ≤ 2)
  · rw [fuse_sum,fuse_sum]
    change ‖avg B.2.2 D.2.2-avg A.2.2 C.2.2‖ ≤ _
    rw [avg,avg,← smul_sub,add_sub_add_comm,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith only [h.cost,g.cost,norm_add_le (B.2.2-A.2.2) (D.2.2-C.2.2)]
  · intro i
    have hi := g.active i
    rw [← h₁,← h₂] at hi
    simp only [fuse];linarith only [h.active i,hi]
  · intro z
    have hi := g.drift z
    rw [← h₁,← h₂] at hi
    simp only [fuse,avg,← smul_sub,add_sub_add_comm,real_inner_smul_left,inner_add_left]
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (h.drift z) hi)
      (by norm_num : (0:ℝ) ≤ 1/2))
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)
  intro z hz
  have hi := g.policy z hz
  rw [← h₁,← h₂] at hi
  rw [fuse_sum,fuse_sum]
  simp only [fuse,avg,real_inner_smul_left,inner_add_left]
  linarith only [h.policy _ hz,hi]

lemma Step.left (h : Step P X δ K A B) (g : Step P X δ K A C)
    (ht : B.1=C.1) : Step P X δ K A (fuse B C) := by
  simpa only [fuse_same] using h.both g rfl ht
lemma Step.right (h : Step P X δ K A C) (g : Step P X δ K B C)
    (ht : A.1=B.1) : Step P X δ K (fuse A B) C := by
  simpa only [fuse_same] using h.both g ht rfl

end PL01.Family.Interp.Billiard
