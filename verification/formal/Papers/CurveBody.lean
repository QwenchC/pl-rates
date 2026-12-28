import Papers.FaceSelect
/-! The convex hull of one lifted trajectory and its coercive energy bound. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.CurveHull
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c p T K : ℝ} {S : Set (E × ℝ)} {P g x y z : E}
variable {w r : E × ℝ} {X : ℝ → E}

def gen (a m : ℝ) (X : ℝ → E) (s : ℝ) := (X s,a*s^2/2+m/2*‖X s‖^2)
def seedSet (a m T : ℝ) (X : ℝ → E) := gen a m X '' Icc (0:ℝ) T
def body (a m T : ℝ) (X : ℝ → E) := closure (convexHull ℝ (seedSet a m T X))

structure Trail (a m T : ℝ) (X : ℝ → E) : Prop where
  ha : 0 < a
  hm : m ≤ 1/2
  pos : 0 < a+m
  ht : 0 < T
  initial : X 0=0
  moves : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖X t-X s‖ ≤ t-s

omit [InnerProductSpace ℝ E] in
lemma gen_energy (a m t : ℝ) (X : ℝ → E) : energy m (gen a m X t)=a*t^2/2 := by
  simp [energy,gen]

namespace Trail
variable (D : Trail a m T X)
include D
section
omit [InnerProductSpace ℝ E]

lemma size (ht : t ∈ Icc (0:ℝ) T) : ‖X t‖ ≤ t := by
  simpa [D.initial] using D.moves 0 t le_rfl ht.1 ht.2

lemma cont : ContinuousOn X (Icc 0 T) := by
  apply LipschitzOnWith.continuousOn (K:=1)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [NNReal.coe_one,one_mul,dist_eq_norm,Real.dist_eq]
  rcases le_total s t with e|e
  · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e)]
    exact D.moves _ _ hs.1 e ht.2
  rw [abs_of_nonneg (sub_nonneg.mpr e)]
  exact D.moves _ _ ht.1 e hs.2

lemma gen_cont : ContinuousOn (gen a m X) (Icc 0 T) := by
  have := D.cont
  unfold gen;fun_prop

lemma compact : IsCompact (seedSet a m T X) := isCompact_Icc.image_of_continuousOn D.gen_cont

end

omit D in
lemma member (ht : t ∈ Icc (0:ℝ) T) : gen a m X t ∈ body a m T X :=
  subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ ht))

lemma start : (0:E × ℝ) ∈ body a m T X := by
  simpa [gen,D.initial] using! (member (X:=X) (m:=m) (a:=a) (left_mem_Icc.mpr D.ht.le))

lemma lower_bound (hw : w ∈ body a m T X) :
    a/2*‖w.1‖^2 ≤ energy m w := by
  have hb (v) (hv : v ∈ seedSet a m T X) :
      -(a+m)/2*‖w.1‖^2 ≤ form 1 ((-(a+m)) • w.1) v := by
    obtain ⟨r,hr,rfl⟩ := hv
    rw [form,gen,real_inner_smul_left]
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (D.size hr) 2) D.ha.le
    have h := mul_nonneg D.pos.le (sq_nonneg ‖w.1-X r‖)
    rw [norm_sub_sq_real] at h
    dsimp only
    linarith only [he,h]
  have h := linear_bound hb hw
  rw [form,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  unfold energy;linarith

lemma nn (hw : w ∈ body a m T X) : 0 ≤ energy m w :=
  (mul_nonneg (div_nonneg D.ha.le two_pos.le) (sq_nonneg _)).trans (D.lower_bound hw)

lemma high (hm : 0 < m) (hw : w ∈ body a m T X) : w.2 ≤ (a+m)*T^2/2 := by
  have h (v) (hv : v ∈ seedSet a m T X) : -((a+m)*T^2/2) ≤ form (-1) 0 v := by
    obtain ⟨r,hr,rfl⟩ := hv
    simp only [form,gen,inner_zero_left,add_zero]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 2) D.ha.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((D.size hr).trans hr.2) 2) hm.le]
  have he := linear_bound h hw
  rw [form,inner_zero_left] at he;linarith

end Trail

end PL01.Family.Interp.CurveHull
