import Papers.LastKnot
/-! Interpolate a set of contact data, keeping zero as the unique minimizer. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.CurveHull
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c p T K : ℝ} {S : Set (E × ℝ)} {P g x y z : E}
variable {w r : E × ℝ} {X : ℝ → E}


def Recorded (a m T : ℝ) (X : ℝ → E) (z : Site E) :=
  (∃ t ∈ Icc (0:ℝ) T, z.y=X t ∧ z.rest=a*t^2/2) ∧
    ∀ t ∈ Icc (0:ℝ) T, z.test m (X t) ≤ a*t^2/2

variable {d : Site E}
lemma Recorded.mem (h : Recorded a m T X d) : d.lift m ∈ body a m T X := by
  obtain ⟨s,hs,he,hf⟩ := h.1
  rw [Site.lift,he,hf]
  exact Trail.member hs

lemma Recorded.support (h : Recorded a m T X d) : Support (body a m T X) m (d.lift m) d.g := by
  apply supporting_iff.mpr
  have hs : Support (seedSet a m T X) m (d.lift m) d.g := by
    rw [support_iff]
    rintro _ ⟨s,hs,rfl⟩
    rw [Site.energy_lift,gen_energy]
    exact h.2 s hs
  exact fun _ hw => linear_bound (supporting_iff.mp hs) hw

variable [CompleteSpace E]
namespace Trail
variable (D : Trail a m T X)
include D

def model (D : Trail a m T X) : Lift E where
  S := body a m T X
  m := m
  cap := D.hm
  cvx := (convex_convexHull ℝ _).closure
  att := attain ⟨_,D.start⟩ isClosed_closure (convex_convexHull ℝ _).closure (fun _ => D.nn) D.hm

lemma reproduces (h : Recorded a m T X d) :
    D.model.value d.x=d.val ∧ D.model.grad d.x=d.g := by
  have he : d.x-(d.lift m).1=d.g := sub_sub_cancel _ _
  have hs : Support D.model.S D.model.m (d.lift m) (d.x-(d.lift m).1) := by
    rw [he];exact h.support
  obtain ⟨hg,hv⟩ := D.model.hit _ h.mem hs
  refine ⟨?_,hg.trans he⟩
  rw [hv]
  change energy m (d.lift m)+‖d.x-(d.lift m).1‖^2/2=d.val
  rw [Site.energy_lift,he];unfold Site.rest;ring

lemma unique (x : E) (h : D.model.value x=0) : x=0 := by
  let w := D.model.pt x
  change energy m w+‖x-w.1‖^2/2=0 at h
  have hn := D.nn (D.model.mem x)
  have he : x=w.1 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith only [h,hn,sq_nonneg ‖x-w.1‖])))
  have hu : w.1=0 := by
    have hi := D.lower_bound (D.model.mem x)
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    apply nonpos_of_mul_nonpos_right _ (div_pos D.ha two_pos)
    linarith only [hi,h,sq_nonneg ‖x-w.1‖]
  exact he.trans hu

theorem reconstruct {Y : Set (Site E)} (safe : Safe a m T X)
    (seen : ∀ d ∈ Y, Recorded a m T X d) :
    ∃ F : Smooth E, Realizes F (a/(1+a)) (-m/(1-m)) Y ∧ ∀ x, F.f x=0 → x=0 := by
  have hp : PL (smooth D.model) (a/(1+a)) :=
    D.model.pl D.ha fun _ h _ hs => D.gradient_bound safe h hs
  have ha := D.ha
  exact ⟨smooth D.model,⟨lower _,hp,to_target (by positivity) hp
    (D.model.nonneg fun _ h => D.nn h),fun z hz => D.reproduces (seen z hz)⟩,D.unique⟩

end Trail

end PL01.Family.Interp.CurveHull
