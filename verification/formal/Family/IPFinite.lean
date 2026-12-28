import Family.IPBounds
import Family.Ultra
/-! Feasibility of all finite windows in a fixed dimension. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}
variable {ι : Type*} {d : ι → Site E} {z : Req ι → E × ℝ} {N : ℕ}

open Ultra
omit [CompleteSpace E] in
lemma finite_limit [ProperSpace E] (H : ∀ n, ∃ y, Window a m d y n) :
    ∃ y, ∀ n, Window a m d y n := by
  choose y hy using H
  let C (i : ι) := ‖(d i).lift m‖
  have coord (u : Req ι) : ∃ p : E × ℝ,
      Tendsto (fun i => y i u) along (𝓝 p) := by
    let g (i : ℕ) := trim (y i) i u
    have hm : (↑(ultr.map g) : Filter (E × ℝ)) ≤
        𝓟 (closedBall 0 (bound a m C u)) := by
      rw [Ultrafilter.coe_map,le_principal_iff]
      apply mem_map.mpr
      filter_upwards with i
      rw [mem_preimage,mem_closedBall,dist_zero_right]
      exact (hy _).trim_bound (fun _ => le_refl _) _
    obtain ⟨x,_,hx⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ hm
    rw [Ultrafilter.coe_map] at hx
    refine ⟨x,(show Tendsto g along (𝓝 x) from hx).congr' ?_⟩
    filter_upwards [along_le (eventually_ge_atTop (level u))] with i hi
    simp [g,trim,show level u ≤ i from hi]
  choose x hx using coord
  have he (u : Req ι) : Tendsto (fun i => energy m (y i u)) along (𝓝 (energy m (x u))) :=
    ((hx u).snd_nhds).sub ((((hx u).fst_nhds.norm).pow 2).const_mul (m/2))
  refine ⟨x, fun n => ⟨?_,?_,?_,?_,?_⟩⟩
  · intro j
    exact tendsto_nhds_unique (hx (.start j))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => ((hy i).root j).symm))
  · intro u _
    apply ge_of_tendsto (he u)
    filter_upwards [along_le (eventually_ge_atTop (level u))] with i hi
    exact (hy i).nn u hi
  · intro j u _
    have hl : Continuous (fun v : E × ℝ =>
        ((d j).lift m).2+⟪(d j).g+m • (d j).y,v.1-(d j).y⟫) := by fun_prop
    apply le_of_tendsto_of_tendsto ((hl.tendsto _).comp (hx u)) (hx u).snd_nhds
    filter_upwards [along_le (eventually_ge_atTop (level u))] with i hi
    exact (hy i).obs j u hi
  · intro u v _
    apply tendsto_nhds_unique (hx (.combine u v))
    apply (((hx u).const_smul (1/2:ℝ)).add ((hx v).const_smul (1/2:ℝ))).congr'
    filter_upwards [along_le (eventually_ge_atTop (level (.combine u v)))] with i hi
    exact ((hy i).combine u v hi).symm
  · intro u k _
    let v := u.refine k
    apply le_of_tendsto_of_tendsto
      ((he v).add (((((hx v).fst_nhds.sub (hx u).fst_nhds).norm).pow 2).div_const (2*time k)))
      ((he u).const_mul (factor a m (time k)))
    filter_upwards [along_le (eventually_ge_atTop (level v))] with i hi
    exact (hy i).descend u k hi

/-- Finite dimensional completeness with a fixed ambient space. -/
theorem fixed_dimension [FiniteDimensional ℝ E] [Nonempty ι] (ha : 0 < a)
    (hm : m ≤ 1/2) (d : ι → Site E) :
    (∃ F : Smooth E, Realizes F (a/(1+a)) (-m/(1-m)) (range d)) ↔
      ∀ n, ∃ y, Window a m d y n := by
  rw [tree_equiv ha hm]
  exact ⟨fun ⟨y,h⟩ n => ⟨y,h n⟩,finite_limit⟩

/-- Allowed enlargements preserve every input inner product. -/
structure Host (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  V : Type u
  [grp : NormedAddCommGroup V]
  [hilbert : InnerProductSpace ℝ V]
  [compl : CompleteSpace V]
  send : E →ₗᵢ[ℝ] V

attribute [instance] Host.grp Host.hilbert Host.compl

namespace Host
variable (H : Host E)

def post (s : Site E) : Site H.V := ⟨H.send s.x,s.val,H.send s.g⟩

omit [CompleteSpace E] in
lemma base (s : Site E) : (H.post s).y = H.send s.y := by simp [post,Site.y]

omit [CompleteSpace E] in
lemma shift (s : Site E) (m : ℝ) :
    ((H.post s).lift m).2 = (s.lift m).2 := by
  simp only [Site.lift,base,LinearIsometry.norm_map]
  simp [Site.rest,post]

omit [CompleteSpace E] in
lemma norm_lift (s : Site E) (m : ℝ) :
    ‖(H.post s).lift m‖=‖s.lift m‖ := by
  rw [Prod.norm_def,Prod.norm_def,shift]
  change max ‖(H.post s).y‖ _ = max ‖s.y‖ _
  rw [base,LinearIsometry.norm_map]

/-- Only the underlying spaces are needed from the bounded-sequence construction. -/
def ambient : Ultra.Model.{u} 0 0 where
  V := H.V
  F := ⟨fun _ => 1,fun _ => 0,by intro x;exact hasGradientAt_const _ _,by simp⟩
  start := rfl
  nn _ := zero_le_one
  pl := by intro x;simp
  lower := by intro x y;simp

variable (A : ℕ → Host E)

def U := fun n => (A n).ambient

def seq (v : E) : Vec (U A) :=
  ⟨fun i => (A i).send v,‖v‖,fun i => ((A i).send.norm_map v).le⟩

open UniformSpace

def joint : Host E where
  V := Space (U A)
  send :=
    { toFun := fun x => (seq A x : Space (U A))
      map_add' := by
        intro x y
        rw [← Completion.coe_add]
        apply congrArg
        apply Subtype.ext
        funext i
        exact (A i).send.map_add _ _
      map_smul' := by
        intro r v
        rw [RingHom.id_apply,← Completion.coe_smul]
        apply congrArg
        apply Subtype.ext
        funext i
        exact (A i).send.map_smul _ _
      norm_map' := by
        intro x
        change ‖(seq A x : Space (U A))‖ = ‖x‖
        rw [Completion.norm_coe]
        exact tendsto_nhds_unique (tnorm (seq A x))
          (tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
            ((A i).send.norm_map x).symm)) }
end Host
