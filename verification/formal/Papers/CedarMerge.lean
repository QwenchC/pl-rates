import Papers.CedarPhysical
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}
variable {D E : Patch A} {F : System} {P : List Rule} {x y b : ℝ}

namespace Patch
def FitsAt (D : Patch A) (x : ℝ) (v : Point A) :=
  ∀ i,|v i-D.centerline x i|≤D.r

lemma Tested.identify (H : D.Tested F) (h : D.interior x) {v : Point A}
    (hv : D.FitsAt x v) (he : F.real A.n x v=0) : v=D.branch F x := by
  let u : Point A := fun i => (v i-D.centerline x i)/D.r
  have hu : ‖lift u‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [lift,Complex.norm_real,Real.norm_eq_abs]
    simp only [u,abs_div,abs_of_pos H.radius_pos,div_le_one H.radius_pos]
    exact hv i
  have h₀ : D.realPoint (D.coord x) u=v := by
    funext i
    change D.centerline x i+D.r*((v i-D.centerline x i)/D.r)=_
    rw [mul_div_cancel₀ _ H.radius_pos.ne'];ring
  have eq := H.isolated (show |D.coord x|≤1 from le_of_lt h) hu
    (by rw [H.time_coord,h₀,he])
  rw [← h₀,eq]
  rfl
lemma Tested.agree (H : D.Tested F) (K : E.Tested F)
    (hx : D.interior x) (hy : E.interior x)
    (he : ∀ i,|D.branch F x i-E.centerline x i|<E.r) :
    D.branch F =ᶠ[𝓝 x] E.branch F := by
  have hb : ∀ᶠ t in 𝓝 x,E.FitsAt t (D.branch F t) := by
    apply eventually_all.mpr
    intro i
    have h := ((H.branch_an hx i).continuousAt.sub (E.center_cont i x)).abs
    exact (h.eventually_lt continuousAt_const (he i)).mono (fun _ hv => hv.le)
  filter_upwards [hb,hx.near,hy.near] with t ht h₁ h₂
  exact K.identify h₂ ht (H.satisfies h₁)

lemma Tested.merge (H : D.Tested F) (K : E.Tested F)
    (hx : D.interior x) (hy : E.interior x)
    (he : ∀ i,D.r/8+|D.centerline x i-E.centerline x i|<E.r) :
    D.branch F =ᶠ[𝓝 x] E.branch F := by
  apply H.agree K hx hy
  intro i
  exact (abs_sub_le _ (D.centerline x i) _).trans_lt
    ((add_le_add_left (H.error hx i) _).trans_lt (he i))
end Patch

end PL01.Family.TwoQuery.Slate
