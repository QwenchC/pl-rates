import Papers.FlowStack
/-! Strong compactness at every level, including zero, without assuming
compactness of bounded sets in the ambient Hilbert space. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Flow
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a m t s u v r b x y : ℝ} {F : Smooth E} {S : Set (Site E)}
variable {P Q : ℕ → E × ℝ} {i j n : ℕ}
variable {K : Set (E × ℝ)} {z : Site E}

lemma length_lim (a u v : ℝ) : Tendsto (fun n => stretch a (time n) u v) grid (𝓝 (v-u)) := by
  have h : Continuous (fun t => stretch a t u v) := by unfold stretch;fun_prop
  simpa [stretch,Function.comp_def] using (h.tendsto _).comp zero

namespace Stack
variable (D : Stack a m z K)
omit [CompleteSpace E] in
lemma cauchy_pair (hu : 0 ≤ u) (hr : 0 < r) :
    ∀ᶠ ij : ℕ × ℕ in square, ‖D.atLevel u ij.1-D.atLevel u ij.2‖ < r := by
  have hp := z.radius_nn a
  let w := r/(4*(z.radius a+1))
  have hw : 0 < w := by unfold w;positivity
  have hh : (u+w-u)*z.radius a < r/3 := by
    rw [add_sub_cancel_left]
    have he : w*(4*(z.radius a+1))=r := by unfold w;field_simp
    linarith
  have ht := ((length_lim a u (u+w)).mul_const (z.radius a)).eventually (gt_mem_nhds hh)
  have hs := le_add_of_nonneg_right (a:=u) hw.le
  filter_upwards [ht.prod_inl grid,ht.prod_inr grid,D.cauchy_pos (hu.trans_lt (lt_add_of_pos_right u hw))
    (show 0<r/3 by positivity)] with p h1 h2 h3
  apply (norm_sub_le_norm_sub_add_norm_sub _ (D.atLevel (u+w) p.1) _).trans_lt
  have ha := norm_sub_le_norm_sub_add_norm_sub (D.atLevel (u+w) p.1)
    (D.atLevel (u+w) p.2) (D.atLevel u p.2)
  rw [norm_sub_rev (D.atLevel (u+w) p.2)] at ha
  linarith only [ha,h3,(D.reach hu hs p.1).trans_lt h1,(D.reach hu hs p.2).trans_lt h2]

def limit (D : Stack a m z K) (u : ℝ) := limUnder grid (D.atLevel u)

lemma converges (hu : 0 ≤ u) : Tendsto (D.atLevel u) grid (𝓝 (D.limit u)) := by
  apply tendsto_nhds_limUnder
  apply CompleteSpace.complete
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨p,hp,q,hq,he⟩ := eventually_prod_iff.mp (D.cauchy_pair hu hε)
  let C := {n | p n ∧ q n}
  refine ⟨D.atLevel u '' C,mem_map.mpr ((hp.and hq).mono (fun i h => mem_image_of_mem _ h)),?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  rw [dist_eq_norm]
  exact he hi.1 hj.2

lemma lip (hu : 0 ≤ u) (hv : u ≤ v) :
    ‖D.limit u-D.limit v‖ ≤ (v-u)*z.radius a :=
  le_of_tendsto_of_tendsto ((D.converges hu).sub (D.converges (hu.trans hv))).norm
    ((length_lim a u v).mul_const (z.radius a)) (Eventually.of_forall (D.reach hu hv))

lemma end_eq : D.limit 1=z.y := by
  apply tendsto_nhds_unique (D.converges zero_le_one)
  apply tendsto_const_nhds.congr
  intro n
  change z.y=(D.path n ((D.step n).toDescent.cut 1)).1
  rw [Descent.cut_one,D.start]
  rfl

end Stack

end PL01.Family.Interp.Flow
