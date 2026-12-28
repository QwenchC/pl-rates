import Family.IPResult
/-! Extend a bounded lift by an offset quadratic graph and take a closed convex hull. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable {M : Lift E} {B R C U : ℝ}

structure Cloud (M : Lift E) (o : E) (B : ℝ) : Prop where
  m : 0 < M.m
  pos : 0 < B
  energy_nn : ∀ v ∈ M.S, 0 ≤ energy M.m v
  bound : ∀ v ∈ M.S, ‖v.1-o‖ ≤ B
  center : ∃ u ∈ M.S, u.1=o ∧ energy M.m u=0

lemma growth {m : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) {S : Set (E × ℝ)}
    (hs : ∀ v ∈ S, a/2*‖v.1-o‖^2-C ≤ energy m v) {u : E × ℝ} (hu : u ∈ hull S) :
    a/2*‖u.1-o‖^2-C ≤ energy m u := by
  let h := a/2*‖u.1-o‖^2-C+m/2*‖u.1‖^2
  let g := m • u.1 + a • (u.1-o)
  have hh : ∀ v ∈ S, 0 ≤ (Form.slack (u.1,h) g).f v := by
    intro v hv
    have h1 := mul_nonneg hm (sq_nonneg ‖v.1-u.1‖)
    have h2 := mul_nonneg ha (sq_nonneg ‖v.1-o-(u.1-o)‖)
    rw [norm_sub_sq_real,real_inner_comm u.1 v.1] at h1
    rw [norm_sub_sq_real,real_inner_comm (u.1-o) (v.1-o)] at h2
    have h3 := hs v hv
    change 0 ≤ v.2-h-⟪g,v.1-u.1⟫
    unfold h g
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_sub_right (𝕜:=ℝ) u.1,
      real_inner_self_eq_norm_sq,show v.1-u.1=v.1-o-(u.1-o) by abel,inner_sub_right,
      real_inner_self_eq_norm_sq]
    unfold energy at h3
    linarith only [h1,h2,h3]
  have he := (Form.slack (u.1,h) g).extend hh hu
  simp only [Form.slack,sub_self,inner_zero_right,sub_zero,h] at he
  unfold energy
  linarith only [he]

lemma extend_support {m : ℝ} {S : Set (E × ℝ)} {u : E × ℝ} {g : E}
    (h : Support S m u g) : Support (hull S) m u g := by
  intro v hv
  have he : ∀ w ∈ S, 0 ≤ (Form.slack u (g+m • u.1)).f w := fun w hw =>
    sub_nonneg.mpr (le_sub_iff_add_le'.mpr (h w hw))
  exact le_sub_iff_add_le'.mp (sub_nonneg.mp ((Form.slack _ _).extend he hv))

def expand (M : Lift E) (o : E) (b C : ℝ) :=
  M.S ∪ {u : E × ℝ | energy M.m u=b/2*‖u.1-o‖^2+C}

namespace Cloud
variable (D : Cloud M o B)
include D

lemma nn (hb : 0 ≤ b) (hC : 0 ≤ C) {u : E × ℝ} (hu : u ∈ hull (expand M o b C)) :
    0 ≤ energy M.m u := by
  have hn : ∀ v ∈ expand M o b C, 0/2*‖v.1-o‖^2-0 ≤ energy M.m v := by
    intro v hv
    simp only [zero_div,zero_mul,sub_zero]
    rcases hv with h|h
    · exact D.energy_nn _ h
    rw [show energy M.m v=_ from h]
    positivity
  simpa only [zero_div,zero_mul,sub_zero] using growth D.m.le le_rfl hn hu

def lift [CompleteSpace E] (H : Cloud M o B) (hb : 0 ≤ b) (hC : 0 ≤ C) : Lift E where
  S := hull (expand M o b C)
  m := M.m
  cap := M.cap
  cvx := (convex_convexHull ℝ _).closure
  att := Interp.attain ⟨_,in_hull (Or.inl (M.mem o))⟩ isClosed_closure
    (convex_convexHull ℝ _).closure (fun _ => H.nn hb hC) M.cap

lemma global_bound {x : E} :
    M.value x ≤ ‖x-o‖^2/2 := by
  obtain ⟨u,hu,he,hh⟩ := D.center
  apply (isMinOn_iff.mp (M.minimal x) u hu).trans
  simp only [cost,he,hh,zero_add,le_refl]

end Cloud

end PL01.Family.Ties
