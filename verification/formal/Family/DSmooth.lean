import Family.DUpper
/-! The exact upper bound for normalized smooth convex objectives. -/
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

variable {F : Smooth E} {d : ℝ}

/-- Global data are used to force the free end onto the zero set. -/
lemma extract (ha : 0 < a) (hl : Strong F 0) (hpl : PL F (a/(1+a)))
    (hn : IsGLB (range F.f) 0) (x : E) (hz : F.f z=0) :
    0 ≤ (sample F x).rest ∧ (sample F x).rest ≤ ⟪F.g x,(x-F.g x)-z⟫ ∧
    ∃ r D, Tail (F.g x) a r D ∧ 0 ≤ r ∧ a*r ≤ ‖F.g x‖ ∧
      F.f (x-F.g x-D 0)=0 := by
  have H : Realizes F (a/(1+a)) 0 (range (sample F)) :=
    ⟨hl,hpl,hn,fun s hs => by obtain ⟨y,rfl⟩ := hs;exact ⟨rfl,rfl⟩⟩
  obtain ⟨X,hX⟩ := (walks_iff ha (m:=0) le_rfl (by linarith) (sample F)).mp
    ⟨F, by simpa only [neg_zero,zero_div] using H⟩
  have h0 := hX.nn x
  have hz' : F.g z=0 := by
    have h := hX.nn z
    change 0 ≤ F.f z-‖F.g z‖^2/2 at h
    exact norm_eq_zero.mp (by nlinarith)
  have hh := from_path hX x x
  refine ⟨h0,?_,_,fun t => (sample F x).y-X x t,⟨hh.tip,hh.short,?_⟩,
    Site.radius_nn _ _,pl_cap ha H (mem_range_self _) h0,?_⟩
  · have he := hX.test z 1 (right_mem_Icc.mpr zero_le_one) x
    rw [hX.tip] at he
    simp only [Site.test,Site.rest,Site.y,sample,hz',hz,norm_zero,zero_div,
      zero_mul,inner_sub_right,inner_zero_right] at he ⊢
    linarith only [he]
  · rw [price_eq ha h0]
    exact hh.own
  change F.f ((sample F x).y-((sample F x).y-X x 0))=0
  rw [sub_sub_cancel]
  have hi := hX.test x 0 (left_mem_Icc.mpr zero_le_one) (X x 0)
  simp only [Site.test,Site.rest,Site.y,sample,sub_sub_cancel,real_inner_self_eq_norm_sq,
    zero_div,zero_mul,zero_pow (by decide : 2≠0)] at hi
  exact le_antisymm (by nlinarith) (hn.1 (mem_range_self _))

theorem smooth_bound (hp : 0 < p) (hp' : p < 1) (hc : Critical p c)
    (hl : Strong F 0) (hpl : PL F p) (hn : IsGLB (range F.f) 0)
    (hz : Normal F.f x z) :
    Bound p (extent p c/c) x z (F.g x) (F.f x) := by
  rcases eq_or_ne x z with h|h
  · simp [Bound,h]
  have hx := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hg : 0 < ‖F.g x‖ := by
    by_contra! e
    have he := hpl x
    rw [le_antisymm e (norm_nonneg _),sq,zero_mul] at he
    have hf := hz.2 x (le_antisymm (nonpos_of_mul_nonpos_right he (by positivity))
      (hn.1 (mem_range_self _)))
    rw [real_inner_self_eq_norm_sq] at hf
    nlinarith
  let a := p/(1-p)
  have ha := div_pos hp (sub_pos.mpr hp')
  have haa : p=(1-p)*a := (mul_div_cancel₀ _ (sub_pos.mpr hp').ne').symm
  have eq : a/(1+a)=p := (div_eq_iff (by change 1+p/(1-p)≠0;positivity)).mpr
    (by linarith only [haa])
  obtain ⟨h0,hz',r,D,hD,hr,hb,hZ⟩ :=
    extract ha hl (by rw [eq];exact hpl) hn x hz.1
  refine upper hp.le hp' hc hp ha haa hg hx h0 hb hr (hpl x) ?_ ?_ hD ?_
  · rw [inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq] at hz'
    rw [inner_sub_right]
    linarith only [mul_le_mul_of_nonneg_left hz' hp.le]
  · simp only [Site.rest,sample]
    ring
  have hi := hz.2 _ hZ
  rw [show x-F.g x-D 0-z = x-z-F.g x-D 0 by abel,inner_sub_right,
    inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm (F.g x) _] at hi
  linarith only [mul_le_mul_of_nonneg_left hi hp.le]
