import Papers.CedarSpan
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}
variable {D E : Patch A} {F : System} {P : List Rule} {x y b : ℝ}

lemma Strip.append {B C : Patch A} (H : Strip F P D E) (K : Strip F P B C)
    (ht : E.touches B) (hj : E.joint B=true) : Strip F P D C := by
  obtain ⟨v,hv,vl,vr⟩ := H.path
  obtain ⟨w,hw,wl,wr⟩ := K.path
  have h₀ := H.sorted
  have h₁ : E.right<C.right := ht.eq.trans_lt K.sorted
  have hh : v =ᶠ[𝓝 E.right] w := by
    rw [← ht.eq] at wl
    exact (vr.trans (H.finish.join_at K.start.toTested ht hj)).trans wl.symm
  let u := fun t => if t≤E.right then v t else w t
  have hL (x : ℝ) (hx : x<E.right) : u =ᶠ[𝓝 x] v := by
    filter_upwards [Iio_mem_nhds hx] with y hy using ite_eq_left (le_of_lt hy)
  have hR (x : ℝ) (hx : E.right<x) : u =ᶠ[𝓝 x] w := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using ite_eq_right (not_le_of_gt hy)
  refine ⟨H.start,K.finish,h₀.trans h₁,u,?_,(hL _ h₀).trans vl,(hR _ h₁).trans wr⟩
  intro t hy
  rcases lt_trichotomy t E.right with h|rfl|h
  · exact (hv _ ⟨hy.1,h.le⟩).congr (hL _ h)
  · apply (hv _ ⟨h₀.le,le_rfl⟩).congr
    filter_upwards [hh] with x hx
    simp [u,hx]
  exact (hw _ ⟨ht.eq.ge.trans h.le,hy.2⟩).congr (hR _ h)

lemma Follows.an {v : ℝ → Point A} (H : Follows A F P v x) (i : Fin A.n) :
    AnalyticAt ℝ (fun s => v s i) x := by
  obtain ⟨D,H,hx,hv⟩ := H
  exact (H.branch_an hx.nh i).congr (hv.symm.mono fun _ ht => congrFun ht i)
lemma Follows.satisfies {v : ℝ → Point A} (H : Follows A F P v x) :
    F.real A.n x (v x)=0 := by
  obtain ⟨D,H,hx,hv⟩ := H
  rw [hv.self_of_nhds]
  exact H.satisfies hx.nh

end PL01.Family.TwoQuery.Slate
