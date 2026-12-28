import Family.ARoute
/-! A bounded-speed curve from a finite arc description. -/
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


open scoped Classical
variable {S : Finset ℝ} {w : ℝ → ℝ} {B : ℝ → ι → ℝ}
variable {T : Set ℝ} {D : ℝ → E} {H : ι → ℝ} {ε : ℝ}


open intervalIntegral

omit [CompleteSpace E] in
lemma speed_bound {A : E} (ha : ‖A‖ ≤ 1) (ho : ⟪A,q⟫=0)
    (ht : 0 ≤ t) (hk : ‖q‖*t ≤ 1) : ‖speed q A t‖ ≤ 1 := by
  have hr : 0 ≤ 1-(‖q‖*t)^2 := by nlinarith only [hk,mul_nonneg (norm_nonneg q) ht]
  apply le_of_sq_le_sq _ zero_le_one
  rw [speed,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm A q,
      ho,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,
      PairTest.ordinate,sq_sqrt hr]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg A) ha 2) hr]

lemma track_short {A : E} (ha : ‖A‖ ≤ 1) (ho : ⟪A,q⟫=0)
    (hs : 0 ≤ s) (hst : s ≤ t) (hk : ‖q‖*t ≤ 1) :
    ‖track q A t-track q A s‖ ≤ t-s := by
  have hc : Continuous (speed q A) := by unfold speed PairTest.ordinate;fun_prop
  have hd (r : ℝ) (hr : r ∈ Ioo s t) : HasDerivAt (track q A) (speed q A r) r := by
    apply track_deriv _ _ (hs.trans_lt hr.1)
    rcases (norm_nonneg q).eq_or_lt with e|e
    · rw [←e,zero_mul];exact zero_lt_one
    exact (mul_lt_mul_of_pos_left hr.2 e).trans_le hk
  have h := integral_eq_sub_of_hasDerivAt_of_le (f':=speed q A) hst
    (track_fixed q A).continuousOn hd (hc.intervalIntegrable _ _)
  have hu : ‖∫ r in s..t, speed q A r‖ ≤ 1*|t-s| := by
    apply norm_integral_le_of_norm_le_const
    intro r hr
    have he := uIoc_subset_uIcc hr
    rw [uIcc_of_le hst] at he
    exact speed_bound ha ho (hs.trans he.1)
      ((mul_le_mul_of_nonneg_left he.2 (norm_nonneg _)).trans hk)
  rwa [h,abs_of_nonneg (sub_nonneg.mpr hst),one_mul] at hu

def Travel (g : ι → E) (H : ι → ℝ) (s t : ℝ) (x y : E) :=
  ∃ D : ℝ → E, D s=x ∧ D t=y ∧ (∀ r ∈ Icc s t, At g H r (D r)) ∧
    ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, u ≤ v → ‖D u-D v‖ ≤ v-u

section
omit [Fintype ι]
lemma Single.travel (h : Single g H s t x y) (hs : 0 ≤ s) :
    Travel g H s t x y := by
  obtain ⟨I,A,⟨ha,ho,hk,hp⟩,he⟩ := h
  refine ⟨plot (normal g I) A x s,by rw [plot,add_sub_cancel_right],
    by rw [plot,←hp,add_sub_cancel_right],he,?_⟩
  intro u hu v hv huv
  rw [plot,plot,sub_sub_sub_cancel_left]
  exact track_short ha ho (hs.trans hu.1) huv
    ((mul_le_mul_of_nonneg_left hv.2 (norm_nonneg _)).trans hk)

omit [CompleteSpace E] in
lemma Travel.join {m : E} (h : Travel g H s r x m) (k : Travel g H r t m y)
    (hr : s ≤ r) (ht : r ≤ t) : Travel g H s t x y := by
  obtain ⟨U,h1,h2,h3,h4⟩ := h
  obtain ⟨V,k1,k2,k3,k4⟩ := k
  let D := fun u => if u ≤ r then U u else V u
  have hl (u : ℝ) (hu : u ≤ r) : D u=U u := ite_eq_left hu
  have hh (u : ℝ) (hu : r ≤ u) : D u=V u := by
    rcases hu.eq_or_lt with rfl|he
    · rw [hl _ le_rfl,h2,k1]
    exact ite_eq_right (not_le.mpr he)
  refine ⟨D,(hl _ hr).trans h1,(hh _ ht).trans k2,?_,?_⟩
  · intro u hu
    rcases le_total u r with e|e
    · rw [hl _ e];exact h3 u ⟨hu.1,e⟩
    rw [hh _ e];exact k3 u ⟨e,hu.2⟩
  intro u hu v hv huv
  rcases le_total v r with hv'|hv'
  · rw [hl _ (huv.trans hv'),hl _ hv']
    exact h4 _ ⟨hu.1,huv.trans hv'⟩ _ ⟨hv.1,hv'⟩ huv
  rcases le_total r u with hu'|hu'
  · rw [hh _ hu',hh _ hv']
    exact k4 _ ⟨hu',hu.2⟩ _ ⟨hv',hv.2⟩ huv
  rw [hl _ hu',hh _ hv']
  have hx := h4 _ ⟨hu.1,hu'⟩ _ ⟨hr,le_rfl⟩ hu'
  have hy := k4 _ ⟨le_rfl,ht⟩ _ ⟨hv',hv.2⟩ hv'
  rw [h2] at hx
  rw [k1] at hy
  linarith only [hx,hy,norm_sub_le_norm_sub_add_norm_sub (U u) m (V v)]

omit [CompleteSpace E] in
lemma Travel.same (h : At g H s x) : Travel g H s s x x := by
  refine ⟨fun _ => x,rfl,rfl,?_,?_⟩
  · intro u hu;rw [hu.2.antisymm hu.1];exact h
  intro u _ v _ huv;rw [sub_self,norm_zero];exact sub_nonneg.mpr huv

lemma Route.travel {k : ℕ} (h : Route g H b k s t x y) (hs : 0 ≤ s) :
    Travel g H s t x y := by
  induction k generalizing s t x y with
  | zero =>
    obtain ⟨rfl,rfl,he⟩ := h
    exact .same he
  | succ k ih =>
    rcases h with ⟨rfl,rfl,he⟩|⟨u,v,m,n,hu,hv,ht,_,_,hl,hm,hr⟩
    · exact .same he
    exact ((ih hl hs).join (hm.travel (hs.trans hu)) hu hv).join
      (ih hr ((hs.trans hu).trans hv)) (hu.trans hv) ht

end

lemma Formula.sufficient (h : Formula g H b) : ∃ D, Possible g H b D := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨D,_,hd,h1,h2⟩ := hx.travel le_rfl
  exact ⟨D,⟨hd,h2⟩,h1⟩

theorem formula_iff [ProperSpace E] (g : ι → E) (H : ι → ℝ) (hb : 0 ≤ b) :
    (∃ D, Possible g H b D) ↔ Formula g H b :=
  ⟨fun ⟨_,h⟩ => necessity hb h,Formula.sufficient⟩
