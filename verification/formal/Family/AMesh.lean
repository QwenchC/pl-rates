import Family.AMove
/-! Secants of a trajectory on a mesh, with a bound on the variation. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp
namespace Arcs
open Module Submodule
variable {ι : Type*} [Fintype ι] {g : ι → E} {I J : Finset ι}
variable {a b c d r s t z : ℝ} {x y q : E} {U : ℝ → E} {Z : ℝ → ℝ}

omit [CompleteSpace E]
open scoped Classical
variable {S : Finset ℝ} {w : ℝ → ℝ}
variable {κ : Type*} [Fintype κ] {G : κ → E} {C τ ν : κ → ℝ}


lemma tail_diff {M : Type*} [AddCommGroup M] (S : Finset ℝ) (V : ℝ → M) (hst : s ≤ t) :
    tail S V s-tail S V t = ∑ r ∈ S with s ≤ r ∧ r < t,V r := by
  rw [tail,tail,←Finset.sum_sub_distrib,Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : t ≤ r
  · simp [h,hst.trans h,not_lt.mpr h]
  simp [h,lt_of_not_ge h]

lemma Mesh.error (m : Mesh S b w) (hs : s ∈ S) (ht : t ∈ S) (hst : s ≤ t)
    {V : ℝ → E} {K : ℝ}
    (hc : ∀ u ∈ Icc s t, ‖V u-y‖ ≤ K) :
    let D := tail S (fun u => w u • V u)
    ‖D s-D t-(t-s) • y‖ ≤ (t-s)*K := by
  let T := S.filter (fun u => s ≤ u ∧ u < t)
  have he : t-s=∑ u ∈ T,w u := by
    unfold T
    rw [←tail_diff S w hst,m.width _ hs,m.width _ ht];ring
  dsimp only
  rw [tail_diff _ _ hst,he,Finset.sum_smul,←Finset.sum_sub_distrib,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun u hu => ?_
  obtain ⟨hu',ha,hb⟩ := Finset.mem_filter.mp hu
  rw [←smul_sub,norm_smul_of_nonneg (m.nn u hu')]
  exact mul_le_mul_of_nonneg_left (hc u ⟨ha,hb.le⟩) (m.nn u hu')

lemma Mesh.lip (m : Mesh S b w) (hs : s ∈ S) (ht : t ∈ S) (hst : s ≤ t) :
    ‖tail S (fieldV w G τ ν) s-tail S (fieldV w G τ ν) t‖ ≤ t-s := by
  unfold fieldV
  simpa using (m.error (V:=fun r => unit (loadAt G τ ν r))
    (y:=0) (K:=1) hs ht hst (fun r _ => by simp only [sub_zero];exact unit_bd _))

def center (g : ι → E) (B : ι → ℝ) := ∑ i,B i • g i

def rangeCost (g : ι → E) (A B : ι → ℝ) :=
  ∑ i,(B i-A i)*‖g i‖

lemma center_diff {A B X Y : ι → ℝ} (ha : A ≤ X) (hb : X ≤ B)
    (hc : A ≤ Y) (hd : Y ≤ B) :
    ‖unit (center g X)-unit (center g Y)‖ ≤ rangeCost g A B := by
  apply (unit_short _ _).trans
  rw [center,center,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←sub_smul,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact abs_le.mpr ⟨by linarith only [ha i,hd i],by linarith only [hc i,hb i]⟩

lemma Mesh.approx (m : Mesh S b w) {B : ℝ → ι → ℝ}
    (hb : Monotone B) (he : ∀ t,loadAt G τ ν t = center g (B t))
    (hs : s ∈ S) (ht : t ∈ S) (hst : s ≤ t) (hr : r ∈ Icc s t) :
    let D := tail S (fieldV w G τ ν)
    ‖D s-D t-(t-s) • unit (center g (B r))‖ ≤ (t-s)*rangeCost g (B s) (B t) := by
  apply m.error (V:=fun t => unit (loadAt G τ ν t)) hs ht hst
  intro u hu
  rw [he]
  exact center_diff (hb hu.1) (hb hu.2) (hb hr.1) (hb hr.2)

lemma Mesh.stop (m : Mesh S b w) (hb : b ∈ S) :
    tail S (fieldV w G τ ν) b=0 := by
  have e := m.width b hb
  rw [sub_self,tail] at e
  apply Finset.sum_eq_zero
  intro t ht
  split
  next h =>
    have hu : w t ≤ 0 := by
      have he := Finset.single_le_sum (s:=S) (f:=fun u => if b ≤ u then w u else 0)
        (fun u hu => ite_nonneg (m.nn _ hu) le_rfl) ht
      rwa [ite_eq_left h,e] at he
    rw [fieldV,hu.antisymm (m.nn _ ht),zero_smul]
  rfl
