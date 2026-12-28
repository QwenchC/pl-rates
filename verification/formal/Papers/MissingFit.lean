import Papers.ReadPrime
/-! Reconstruct an interpolant for any subfamily that omits the distinguished wall. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c T K h ε δ r d x y : ℝ} {i j k n : ℕ}
open Ladder (long lat)
namespace Layout
variable (L : Layout a m) (B : Axes E)
variable (R : Repair L.b ε n j)

namespace Ready
variable {L : Layout a m} {B : Axes E} {R : Repair L.b ε n j} (H : L.Ready B R h)
include H

lemma pin :
    CurveHull.Recorded a m (clock h n) (L.actual B R h) (site 0 0 0) := by
  refine ⟨⟨0,left_mem_Icc.mpr H.trail.ht.le,?_⟩,?_⟩
  · rw [site_y,site_height,Ready.origin (L:=L) (B:=B) (R:=R) (h:=h)];simp
  intro t ht
  rw [Site.test,site_height,site_y,sub_zero,show (site (0:E) 0 0).g=0 from rfl,
    inner_zero_left]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (H.trail.size ht) 2) L.ha.le,
    mul_nonneg L.pos.le (sq_nonneg ‖L.actual B R h t‖)]

lemma missing_fit [CompleteSpace E] (hs : CurveHull.Stable a m L.d0 B.e L.δ)
    (hk : 0<K) (he : 2*a+max (-m) 0=K*(L.u/4))
    (z : Fin n) (hz : z.val=j) :
    ∃ F : Smooth E, Realizes F (a/(1+a)) (-m/(1-m))
      (L.data B n ε K h '' {q | q ≠ some z}) ∧ ∀ x, F.f x=0 ↔ x=0 := by
  let D := L.data B n ε K h '' {q | q ≠ some z}
  have seen (d) (hd : d ∈ insert (site 0 0 0) D) :
      CurveHull.Recorded a m (clock h n) (L.actual B R h) d := by
    rcases hd with rfl|⟨q,hq,rfl⟩
    · exact H.pin
    cases q with
    | none => exact H.recorded_prime hk he
    | some i =>
      have hi : i.val≠j := fun e => hq (congrArg some (Fin.ext (e.trans hz.symm)))
      exact H.recorded_wall i.isLt hi
  obtain ⟨F,⟨hl,hp,hm,hf⟩,hu⟩ := H.trail.reconstruct (hs _ _ H.trail H.near) seen
  have h0 := (hf _ (mem_insert (site 0 0 0) D)).1
  simp only [site,add_zero,norm_zero,zero_pow (by decide : 2≠0),zero_div] at h0
  exact ⟨F,⟨hl,hp,hm,fun d hd => hf d (mem_insert_of_mem _ hd)⟩,fun x =>
    ⟨hu x,fun he => he.symm ▸ h0⟩⟩

end Ready

end Layout

end PL01.Family.Interp.PlaneTest
