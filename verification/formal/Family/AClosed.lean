import Family.ACircle
/-! Closedness of a single curved segment, including collapsed intervals. -/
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


variable {κ : Type*} {F : Ultrafilter κ} {A X Y : κ → E} {S' T' : κ → ℝ}
    {J' : κ → ι → ℝ} {l : Filter κ} [l.NeBot]



omit [l.NeBot] in
lemma pick {M : Type*} [Nonempty M] {P : κ → M → Prop}
    (h : ∀ᶠ n in l, ∃ m, P n m) : ∃ v : κ → M, ∀ᶠ n in l, P n (v n) := by
  let v (n : κ) := if he : ∃ m, P n m then he.choose else Classical.arbitrary M
  refine ⟨v,?_⟩
  filter_upwards [h] with n hn
  rw [show v n=hn.choose from dite_eq_left hn];exact hn.choose_spec

omit [Fintype ι] in
lemma at_limit (h : ∀ᶠ n in l, At g (J' n) (S' n) (X n))
    (hj : Tendsto J' l (𝓝 H)) (hs : Tendsto S' l (𝓝 s)) (hx : Tendsto X l (𝓝 x)) :
    At g H s x := by
  intro i
  apply le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hj i)
    (((hs.pow 2).div_const 2).add (tendsto_const_nhds.inner hx))
  exact h.mono fun _ hn => hn i

omit [l.NeBot] in
lemma track_limit (q : E) (ha : Tendsto A l (𝓝 y)) (hs : Tendsto S' l (𝓝 s)) :
    Tendsto (fun n => track q (A n) (S' n)) l (𝓝 (track q y s)) :=
  ((((hs.pow 2).div_const 2).smul (tendsto_const_nhds (x:=q)))).add
    ((((span_cont ‖q‖).tendsto s).comp hs).smul ha)

lemma single_limit [ProperSpace E] (h : ∀ᶠ n in (F:Filter κ),
      Single g (J' n) (S' n) (T' n) (X n) (Y n))
    (h0 : ∀ᶠ n in (F:Filter κ), S' n ≤ T' n)
    (hj : Tendsto J' F (𝓝 H)) (hs : Tendsto S' F (𝓝 s)) (ht : Tendsto T' F (𝓝 t))
    (hx : Tendsto X F (𝓝 x)) (hy : Tendsto Y F (𝓝 y)) : Single g H s t x y := by
  unfold Single at h
  obtain ⟨I,hI⟩ := Ultrafilter.eventually_exists_iff.mp h
  obtain ⟨A,ha⟩ := pick hI
  let v := limUnder (F:Filter κ) A
  have hv : Tendsto A F (𝓝 v) := ultralimit (F:=F) (isCompact_closedBall (0:E) 1)
    (ha.mono fun n hn => mem_closedBall.mpr (by rw [dist_zero_right];exact hn.1.1))
  let q := normal g I
  refine ⟨I,v,⟨le_of_tendsto hv.norm (ha.mono fun _ h => h.1.1),?_,?_,?_⟩,?_⟩
  · exact tendsto_nhds_unique (hv.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=q)))
      (tendsto_const_nhds.congr' (ha.mono fun _ h => h.1.2.1.symm))
  · exact le_of_tendsto (ht.const_mul ‖q‖) (ha.mono fun _ h => h.1.2.2.1)
  · exact tendsto_nhds_unique (hy.add (track_limit q hv ht))
      ((hx.add (track_limit q hv hs)).congr' (ha.mono fun _ h => h.1.2.2.2.symm))
  intro r hr
  let R (n : κ) := max (S' n) (min r (T' n))
  have hl : Tendsto R F (𝓝 r) := by
    simpa only [max_eq_right hr.1,min_eq_left hr.2] using
      (hs.max ((tendsto_const_nhds (x:=r)).min ht))
  apply at_limit (X:=fun n => plot q (A n) (X n) (S' n) (R n)) _ hj hl
    ((hx.add (track_limit q hv hs)).sub (track_limit q hv hl))
  filter_upwards [ha,h0] with n hn hn'
  exact hn.2 _ ⟨le_max_left _ _,max_le hn' (min_le_right _ _)⟩
