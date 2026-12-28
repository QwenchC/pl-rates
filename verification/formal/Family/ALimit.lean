import Family.ANodes
/-! Passing to a common limit on all finite sets of times. -/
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
variable {S : Finset ℝ} {w : ℝ → ℝ} {B : ℝ → ι → ℝ}
variable {T : Set ℝ} {D : ℝ → E} {H : ι → ℝ} {ε : ℝ}


variable {κ : Type*} {l : Filter κ} [l.NeBot]

lemma ultralimit {M : Type*} [TopologicalSpace M] [Nonempty M] {F : Ultrafilter κ}
    {f : κ → M} {C : Set M} (hc : IsCompact C) (hm : ∀ᶠ i in (F:Filter κ), f i ∈ C) :
    Tendsto f (F:Filter κ) (𝓝 (limUnder (F:Filter κ) f)) := by
  have he : (↑(F.map f) : Filter M) ≤ 𝓟 C := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact mem_map.mpr hm
  obtain ⟨x,_,hx⟩ := hc.ultrafilter_le_nhds _ he
  apply tendsto_nhds_limUnder
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x,hx⟩

lemma center_cont (g : ι → E) : Continuous (center g) := by unfold center;fun_prop
omit [InnerProductSpace ℝ E] in
lemma range_cont (g : ι → E) :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) => rangeCost g p.1 p.2) := by
  unfold rangeCost;fun_prop

lemma net_limit {A : κ → ℝ → ι → ℝ} {X : κ → ℝ → E} {P : κ → Set ℝ}
    (hn : ∀ n, Net g H b (P n) (A n) (X n))
    (hp : ∀ t ∈ T, ∀ᶠ n in l, t ∈ P n)
    (hb : b ∈ T)
    (ha : ∀ t, Tendsto (fun n => A n t) l (𝓝 (B t)))
    (hx : ∀ t ∈ T, Tendsto (fun n => X n t) l (𝓝 (D t))) : Net g H b T B D := by
  have coord (t : ℝ) (i : ι) := (tendsto_pi_nhds.mp (ha t)) i
  have values (s : ℝ) (hs : s ∈ T) (i : ι) :
      Tendsto (fun n => s^2/2+⟪g i,X n s⟫) l (𝓝 (s^2/2+⟪g i,D s⟫)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.inner (hx _ hs))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro s t hst i
    exact le_of_tendsto_of_tendsto (coord s i) (coord t i)
      (Eventually.of_forall fun n => (hn n).up hst i)
  · exact tendsto_nhds_unique (hx _ hb) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (hn n).stop.symm))
  · intro s hs t ht hst
    apply le_of_tendsto ((hx _ hs).sub (hx _ ht)).norm
    filter_upwards [hp _ hs,hp _ ht] with n hn1 hn2
    exact (hn n).lip _ hn1 _ hn2 hst
  · intro s hs i
    apply ge_of_tendsto (values s hs i)
    filter_upwards [hp _ hs] with n hs'
    exact (hn n).wall _ hs' i
  · intro i s hs t ht hst he
    apply le_of_tendsto (values s hs i)
    filter_upwards [hp _ hs,hp _ ht,(coord s i).eventually_lt (coord t i) he] with n hs' ht' hi
    exact (hn n).tight i _ hs' _ ht' hst hi
  · intro s hs t ht hst r hr
    have hu := ((unit_cont.comp (center_cont g)).tendsto _).comp (ha r)
    have hv := ((range_cont g).tendsto _).comp ((ha s).prodMk_nhds (ha t))
    apply le_of_tendsto_of_tendsto
      (((hx _ hs).sub (hx _ ht)).sub (hu.const_smul (t-s))).norm (hv.const_mul (t-s))
    filter_upwards [hp _ hs,hp _ ht] with n hs' ht'
    exact (hn n).secant _ hs' _ ht' hst _ hr

lemma continuous_net [ProperSpace E] (h : Possible g H b D) (hb : 0 ≤ b) (he : 0 < ε) :
    ∃ B X, Net g (relax H ε) b (Icc 0 b) B X := by
  let S (n : Finset ℝ) := insert 0 (insert b (n.filter (fun t => t ∈ Icc 0 b)))
  have h0 (n : Finset ℝ) : 0 ∈ S n := Finset.mem_insert_self _ _
  have hb' (n : Finset ℝ) : b ∈ S n := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hs (n : Finset ℝ) : ∀ t ∈ S n, t ∈ Icc 0 b := by
    intro t ht
    simp only [S,Finset.mem_insert,Finset.mem_filter] at ht
    rcases ht with rfl|rfl|⟨_,hu⟩
    · exact ⟨le_rfl,hb⟩
    · exact ⟨hb,le_rfl⟩
    exact hu
  let F := Ultrafilter.of (atTop : Filter (Finset ℝ))
  have hp (t : ℝ) (ht : t ∈ Icc 0 b) : ∀ᶠ n in (F:Filter (Finset ℝ)), t ∈ S n := by
    filter_upwards [Ultrafilter.of_le atTop (eventually_ge_atTop ({t} : Finset ℝ))] with n hn
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨hn (Finset.mem_singleton_self _),ht⟩))
  choose A X hA hX using fun n => finite_net h (h0 n) (hb' n) (hs n) he
  let B (t : ℝ) := limUnder (F:Filter (Finset ℝ)) (fun n => A n t)
  let Y (t : ℝ) := limUnder (F:Filter (Finset ℝ)) (fun n => X n t)
  refine ⟨B,Y,net_limit (P:=fun n => (S n:Set ℝ)) (l:=(F:Filter (Finset ℝ)))
    hA hp ⟨hb,le_rfl⟩ ?_ ?_⟩
  · intro t
    exact ultralimit (F:=F) (f:=fun n => A n t)
      (isCompact_pi_infinite (s:=fun _ : ι => Icc 0 (b/ε)) (fun _ => isCompact_Icc))
      (Eventually.of_forall fun n => hX n t)
  intro t ht
  apply ultralimit (F:=F) (f:=fun n => X n t) (isCompact_closedBall (0:E) b)
  filter_upwards [hp _ ht] with n hn
  have hl := (hA n).lip _ hn _ (hb' n) ht.2
  rw [(hA n).stop,sub_zero] at hl
  rw [mem_closedBall,dist_zero_right]
  linarith only [hl,ht.1]
