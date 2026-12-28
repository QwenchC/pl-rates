import Family.IPHull
import Family.IPForce
/-! Sufficiency, reconstruction and a global interpolation equivalence. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}

lemma to_target {p : ℝ} (hp : 0 < p) (hpl : PL F p) (hn : ∀ x, 0 ≤ F.f x) :
    IsGLB (range F.f) 0 := by
  have hb : 0 ∈ lowerBounds (range F.f) := by rintro _ ⟨x,rfl⟩;exact hn x
  have hi := isGLB_csInf (range_nonempty F.f) (show BddBelow (range F.f) from ⟨0,hb⟩)
  refine ⟨hb,fun r hr => (hi.2 hr).trans ?_⟩
  by_contra! h
  let c := sInf (range F.f)
  have h1 : c+p*c ∈ lowerBounds (range F.f) := by
    rintro _ ⟨x,rfl⟩
    have h2 := upper_quad F x (x-F.g x)
    rw [sub_self,norm_zero] at h2
    have h3 : c ≤ F.f (x-F.g x) := hi.1 (mem_range_self _)
    have h4 : c ≤ F.f x := hi.1 (mem_range_self _)
    linarith only [h2,h3,mul_le_mul_of_nonneg_left h4 hp.le,hpl x]
  have h5 : c+p*c ≤ c := hi.2 h1
  exact (not_lt.mpr h5) (lt_add_of_pos_right _ (mul_pos hp h))

def smooth (M : Lift E) : Smooth E where
  f := M.value
  g := M.grad
  grad := M.gradient
  lip := M.lip

lemma lower (M : Lift E) : Strong (smooth M) (-M.m/(1-M.m)) := by
  intro x y
  let u := M.pt x
  let v := M.pt y
  have hh : energy M.m u+⟪x-u.1,v.1-u.1⟫-M.m/2*‖v.1-u.1‖^2 ≤ energy M.m v :=
    (M.support x).weak (M.mem y)
  change energy M.m u+‖x-u.1‖^2/2+⟪x-u.1,y-x⟫+_ ≤
    energy M.m v+‖y-v.1‖^2/2
  have hp : 0 < 1-M.m := by linarith only [M.cap]
  have aux (s t : E) : (-M.m/(1-M.m))/2*‖s‖^2 ≤ -M.m/2*‖t‖^2+‖s-t‖^2/2 := by
    have h := sq_nonneg ‖s-(1-M.m) • t‖
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at h
    rw [norm_sub_sq_real]
    field_simp
    linarith only [h]
  rw [show y-v.1=x-u.1+((y-x)-(v.1-u.1)) by abel,norm_add_sq_real,
    inner_sub_right (𝕜:=ℝ) (x-u.1) (y-x)]
  linarith only [hh,aux (y-x) (v.1-u.1)]

lemma extract {w d : ℝ} (ha : 0 < a) (hm : m ≤ 1/2)
    (h : ∀ n : ℕ, w+d/2 ≤ factor a m (time n)*w+d/(2*(1-time n))) :
    2*a*w ≤ d := by
  let R (t : ℝ) := denominator a m t*d-2*a*w*(1-m*t)*(1-t)
  have hR : Continuous R := by unfold R denominator;fun_prop
  have hn (n : ℕ) : 0 ≤ R (time n) := by
    have ht := time_pos n
    have ht' := sub_pos.mpr (time_lt n)
    have hd := den_pos ha hm ht (time_lt n)
    have hh := h n
    rw [factor] at hh
    field_simp at hh
    apply nonneg_of_mul_nonneg_left _ ht
    unfold R denominator
    unfold denominator at hh
    linarith only [hh]
  have he := ge_of_tendsto ((hR.tendsto _).comp time_lim) (Eventually.of_forall hn)
  simp [R,denominator] at he
  linarith

namespace Rules
variable (H : Rules a m S K) (hs : S.Nonempty) (hm : m ≤ 1/2)

lemma global_pl (ha : 0 < a) : PL (smooth (H.model hs hm)) (a/(1+a)) := by
  let M := H.model hs hm
  intro x
  let u := M.pt x
  have hp : 2*a*energy m u ≤ ‖M.grad x‖^2 := by
    apply extract ha hm
    intro n
    let t := time n
    let g (r : E × ℝ) := factor a m t * energy m r+‖x-r.1‖^2/(2*(1-t))
    have hg : Continuous g := by unfold g energy;fun_prop
    have hh : K ⊆ {r | cost m x u ≤ g r} := by
      intro r hr
      obtain ⟨z,hz,h1⟩ := H.step r hr n
      have h2 : cost m x u ≤ cost m x z :=
        isMinOn_iff.mp (M.minimal x) z (subset_closure hz)
      change cost m x u ≤ g r
      apply h2.trans
      unfold g cost
      change energy m z + ‖z.1-r.1‖^2/(2*t) ≤ factor a m t * energy m r at h1
      have h3 := combine_square x r.1 z.1 (show 0<t from time_pos n) (time_lt n)
      linarith only [h1,h3]
    exact closure_minimal hh (isClosed_le continuous_const hg) (M.mem x)
  change 2*(a/(1+a))*(energy m u+‖M.grad x‖^2/2) ≤ ‖M.grad x‖^2
  field_simp
  linarith only [hp]

lemma reproduce {s : Site E} (he : s ∈ S) :
    (smooth (H.model hs hm)).f s.x = s.val ∧ (smooth (H.model hs hm)).g s.x=s.g := by
  let M := H.model hs hm
  let v := s.lift m
  have e : s.x-v.1=s.g := sub_sub_cancel _ _
  have hc : Support M.S M.m v (s.x-v.1) := by
    rw [e]
    have hh : K ⊆ {w | v.2+⟪s.g + m • v.1,w.1-v.1⟫ ≤ w.2} :=
      fun _ hw => H.contact s he _ hw
    exact fun _ hw => closure_minimal hh (isClosed_le (by fun_prop) (by fun_prop)) hw
  have hv : v ∈ M.S := subset_closure (H.first s he)
  obtain ⟨hg,hv'⟩ := M.hit s.x hv hc
  refine ⟨?_,hg.trans e⟩
  change M.value s.x = _
  rw [hv']
  change energy m (s.lift m)+‖s.x-v.1‖^2/2=s.val
  rw [Site.energy_lift,e]
  unfold Site.rest
  ring

lemma realizes (ha : 0 < a) :
    Realizes (smooth (H.model hs hm)) (a/(1+a)) (-m/(1-m)) S := by
  have hp := H.global_pl hs hm ha
  exact ⟨lower _,hp,to_target (by positivity) hp ((H.model hs hm).nonneg H.closed_nn),
    fun _ h => H.reproduce hs hm h⟩

end Rules

theorem interpolation (ha : 0 < a) (hm : m ≤ 1/2) (hs : S.Nonempty) :
    (∃ F : Smooth E, Realizes F (a/(1+a)) (-m/(1-m)) S) ↔
      ∃ K, Rules a m S K := by
  exact ⟨fun ⟨_,h⟩ => ⟨_,necessary ha hm h⟩, fun ⟨_,h⟩ => ⟨_,h.realizes hs hm ha⟩⟩

theorem given_parameters {p ℓ : ℝ} (hp : 0 < p) (hp' : p < 1) (hl : -1 ≤ ℓ)
    (hl' : ℓ ≤ p) (hs : S.Nonempty) :
    (∃ F : Smooth E, Realizes F p ℓ S) ↔
      ∃ K, Rules (p/(1-p)) (-ℓ/(1-ℓ)) S K := by
  have h1 := sub_pos.mpr hp'
  have h2 := sub_pos.mpr (hl'.trans_lt hp')
  have h3 : -ℓ/(1-ℓ) ≤ 1/2 := by rw [div_le_iff₀ h2];linarith
  have h4 := interpolation (div_pos hp h1) h3 hs
  have e1 : p/(1-p)/(1+p/(1-p))=p := by field_simp;ring
  have e2 : -(-ℓ/(1-ℓ))/(1- -ℓ/(1-ℓ))=ℓ := by field_simp;ring
  rwa [e1,e2] at h4
