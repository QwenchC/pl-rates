import Family.DSmooth
/-! Closed graph generators, their supporting slopes and smooth envelopes. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Radial
open Interp Interp.PairTest intervalIntegral
variable {p t u r c T S a : ℝ} {g w x y z : E}

variable {K : Set (E × ℝ)} {u : E × ℝ} {d : ℝ}

/-- A closed convex generator, possibly the whole epigraph. Its lower surface
satisfies PL at every point admitting a finite supporting slope. -/
structure Body (a : ℝ) (K : Set (E × ℝ)) : Prop where
  closed : IsClosed K
  cvx : Convex ℝ K
  nn : ∀ u ∈ K, 0 ≤ u.2
  slope : ∀ u ∈ K, ∀ g, Support K 0 u g → 2*a*u.2 ≤ ‖g‖^2

def Foot (K : Set (E × ℝ)) (x z : E) :=
  (z,0) ∈ K ∧ ∀ v, (v,0) ∈ K → ⟪x-z,v-z⟫ ≤ 0

namespace Body

variable (B : Body a K) (h : K.Nonempty)

include B in
omit [CompleteSpace E] in
lemma energy_nn : ∀ u ∈ K, 0 ≤ energy 0 u := by
  simpa only [energy,zero_div,zero_mul,sub_zero] using B.nn

def surface (B : Body a K) (h : K.Nonempty) : Lift E where
  S := K
  m := 0
  cap := by norm_num
  cvx := B.cvx
  att := attain h B.closed B.cvx B.energy_nn (by norm_num)

def env (B : Body a K) (h : K.Nonempty) := smooth (B.surface h)

lemma read (hu : (x,d) ∈ K) (hg : Support K 0 (x,d) g) :
    (B.env h).g (x+g)=g ∧ (B.env h).f (x+g)=d+‖g‖^2/2 := by
  have he : x+g-(x,d).1=g := add_sub_cancel_left _ _
  obtain ⟨hh,hv⟩ := (B.surface h).hit (u:=(x,d)) (x+g) hu (by rw [he]; exact hg)
  refine ⟨hh.trans he,hv.trans ?_⟩
  change cost 0 (x+g) (x,d)=_
  simp [cost,energy]

lemma zeros (z : E) : (B.env h).f z=0 ↔ (z,0) ∈ K := by
  constructor
  · intro e
    let u := (B.surface h).pt z
    have hm : u ∈ K := (B.surface h).mem z
    change energy 0 u+‖z-u.1‖^2/2=0 at e
    simp only [energy,zero_div,zero_mul,sub_zero] at e
    have hv : z=u.1 := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [B.nn u hm]))
    have ht : 0=u.2 := by nlinarith [B.nn u hm]
    rw [hv,ht]
    exact hm
  intro e
  have hh : Support K 0 (z,0) 0 := by
    intro u hu
    simpa only [zero_smul,add_zero,inner_zero_left] using B.nn _ hu
  simpa using (B.read h e hh).2

lemma data (ha : 0 < a) (hz : (z,0) ∈ K) :
    Strong (B.env h) 0 ∧ PL (B.env h) (a/(1+a)) ∧ IsGLB (range (B.env h).f) 0 := by
  let M := B.surface h
  have hl : Strong (B.env h) 0 := by
    have he : -M.m/(1-M.m)=0 := by change -(0:ℝ)/(1-0)=0; norm_num
    exact he ▸ lower M
  have hn (x : E) : 0 ≤ (B.env h).f x := M.nonneg B.energy_nn x
  refine ⟨hl,?_,⟨?_,?_⟩⟩
  · intro x
    have he := B.slope _ (M.mem x) (M.grad x) (M.support x)
    change 2*(a/(1+a))*(energy 0 (M.pt x)+‖M.grad x‖^2/2) ≤ _
    simp only [energy,zero_div,zero_mul,sub_zero]
    change _ ≤ ‖M.grad x‖^2
    field_simp
    linarith only [he]
  · rintro _ ⟨x,rfl⟩
    exact hn x
  intro t ht
  exact ht ⟨z,(B.zeros h z).mpr hz⟩

end Body

/-- No smoothness bound. A complete epigraph can be used verbatim. -/
theorem closed_bound (ha : 0 < a) (hc : Critical 0 c)
    (B : Body a K) (hx : (x,d) ∈ K) (hg : Support K 0 (x,d) g)
    (hz : Foot K x z) : Bound a (extent 0 c/c) x z g d := by
  rcases eq_or_ne x z with h|h
  · simp [Bound,h]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hh := B.slope _ hx g hg
  have hn := B.nn (x,d) hx
  change 0 ≤ d at hn
  change 2*a*d ≤ ‖g‖^2 at hh
  have hgp : 0 < ‖g‖ := by
    by_contra! e
    rw [le_antisymm e (norm_nonneg _),sq,zero_mul] at hh
    have hd := le_antisymm (nonpos_of_mul_nonpos_right hh (by positivity)) hn
    have hf := hz.2 x (hd ▸ hx)
    rw [real_inner_self_eq_norm_sq] at hf
    nlinarith
  have ne : K.Nonempty := ⟨_,hx⟩
  obtain ⟨hl,hpl,hi⟩ := B.data ne ha hz.1
  obtain ⟨he,hd⟩ := B.read ne hx hg
  obtain ⟨_,hs,r,D,hD,hr,hb,hZ⟩ :=
    extract ha hl hpl hi (x+g) ((B.zeros ne z).mpr hz.1)
  simp only [Site.rest,sample,he,hd,add_sub_cancel_right] at hs hD hb hZ
  refine upper (p:=0) le_rfl zero_lt_one hc ha ha (by ring) hgp hp hn hb hr hh
    ?_ (by ring) hD ?_
  · linarith only [mul_le_mul_of_nonneg_left hs ha.le]
  have hv := hz.2 _ ((B.zeros ne _).mp hZ)
  rw [show x-D 0-z=x-z-D 0 by abel,inner_sub_right,real_inner_self_eq_norm_sq] at hv
  linarith only [mul_le_mul_of_nonneg_left hv ha.le]
