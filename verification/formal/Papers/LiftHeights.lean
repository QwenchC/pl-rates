import Papers.ArcSupport
/-! Every lifted point of the chain belongs to the lower boundary, including the limit. -/
open Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : Param} {r d w : ℝ}

namespace Trace
variable (T : Trace E κ)

def fiber (y : E) : Set ℝ := {t | ∃ v ∈ hull T.S, v.1=y ∧ t=energy κ.m v}

lemma at_support {k : E × ℝ} (_hk : k ∈ T.K) (q : E) (hm : IsMinOn (score κ q) T.K k) :
    Support (hull T.S) κ.m (tag κ k) (q-κ.m • k.1) := by
  apply hull_support
  rintro _ ⟨v,hv,rfl⟩
  have h := isMinOn_iff.mp hm v hv
  simp only [tag,sub_add_cancel,inner_sub_right,score] at h ⊢
  linarith only [h]

lemma least_raw {k : E × ℝ} (hk : k ∈ T.K) (q : E) (hm : IsMinOn (score κ q) T.K k) :
    IsLeast (T.fiber k.1) (k.2^2/(2*κ.a)) := by
  refine ⟨⟨tag κ k,in_hull (mem_image_of_mem _ hk),rfl,(energy_tag k).symm⟩,?_⟩
  rintro _ ⟨v,hv,he,rfl⟩
  have h := T.at_support hk q hm v hv
  change (tag κ k).2+⟪_,v.1-(tag κ k).1⟫ ≤ v.2 at h
  rw [show (tag κ k).1=k.1 from rfl,he,sub_self,inner_zero_right,add_zero] at h
  rw [← energy_tag (κ:=κ) k,energy,energy,he]
  exact sub_le_sub h le_rfl

end Trace

namespace Pattern
variable (C : Pattern κ d r) (D : Axes E)
lemma supported {k : E × ℝ} (hk : k ∈ (C.chain D).K) (hp : 0 < k.2) :
    ∃ q : E, IsMinOn (score κ q) (C.chain D).K k := by
  obtain ⟨i,hi,_⟩ := (C.chain D).pos_block hk hp
  obtain ⟨q,hm,h0,h1⟩ := C.local_support (C.basis D i) (C.basePt D i) (pow_pos C.rpos i) hi
  rw [C.basis_sector] at h0 h1
  refine ⟨q,(C.chain D).propagate (i:=i) hm h0 ?_⟩
  change Forward (C.sector D) (C.tangentPlane D (i+1)-q)
  rwa [C.tangentPlane_next]

variable [FiniteDimensional ℝ E]
theorem lifted_curve {k : E × ℝ} (hk : k ∈ (C.chain D).K) :
    IsLeast ((C.chain D).trace.fiber k.1) (k.2^2/(2*κ.a)) := by
  rcases ((C.chain D).between hk).1.eq_or_lt with h|h
  · refine ⟨⟨tag κ k,in_hull (mem_image_of_mem _ hk),rfl,(Trace.energy_tag k).symm⟩,?_⟩
    rintro _ ⟨v,hv,_,rfl⟩
    rw [← h,zero_pow (by decide : 2≠0),zero_div]
    have ha := κ.ha
    have h0 : ∀ u ∈ (C.chain D).trace.S, κ.a/2*‖u.1-k.1‖^2 ≤ energy κ.m u := by
      rintro _ ⟨u,hu,rfl⟩
      have ht := ((C.chain D).chord (C.in_sector_end D) hu hk
        (h ▸ ((C.chain D).between hu).1)).1
      rw [← h,sub_zero,norm_sub_rev] at ht
      rw [Trace.energy_tag]
      change κ.a/2*‖u.1-k.1‖^2 ≤ u.2^2/(2*κ.a)
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [pow_le_pow_left₀ (by positivity) ht 2]
    exact le_trans (by positivity) (Trace.hull_growth (κ:=κ) h0 _ hv)
  obtain ⟨q,hq⟩ := C.supported D hk h
  exact (C.chain D).trace.least_raw hk q hq

theorem lifted_vertex (j : ℕ) :
    Support (hull (C.chain D).trace.S) κ.m (tag κ ((C.chain D).data j)) (C.gradAt D j) := by
  have h := (C.chain D).trace.at_support ((C.chain D).vertex j) _ ((C.chain D).contact j)
  change Support _ _ _ (C.gradAt D j+κ.m • C.basePt D j-κ.m • C.basePt D j) at h
  rwa [add_sub_cancel_right] at h
end Pattern

end PL01.Family
