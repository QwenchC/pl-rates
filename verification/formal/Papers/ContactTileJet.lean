import Papers.ContactTile
import Papers.ContactRates
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

namespace Seed
variable (B : Seed p ℓ β L)

variable (hk : 0<k) (he : (1-p)*k^2=p-ℓ)
include hk he

lemma arc_reparam (i : Readout) : ∀ t∈Icc B.A B.M,
    HasDerivWithinAt (fun u => i.val p ℓ k (B.tile u)) (i.vel p ℓ (B.tile t)) (Icc B.A B.M) t := by
  apply close_curve B.ordered
  · have hc : ContinuousOn (fun u => i.val p ℓ k (B.arc u)) (Icc (-B.z) B.z) :=
      fun _ h => ((B.arc_jet h).read B.run.hp B.run.lt hk he i).continuousAt.continuousWithinAt
    exact (hc.comp B.angle_cont (fun _ h => (B.read_angle h).1)).congr
      (fun _ h => congrArg (i.val p ℓ k) (B.tile_arc h.2))
  · have hc : ContinuousOn (fun u => i.vel p ℓ (B.arc u)) (Icc (-B.z) B.z) :=
      fun _ h => ((B.arc_jet h).vel_cont B.run.lt i).continuousWithinAt
    exact (hc.comp B.angle_cont (fun _ h => (B.read_angle h).1)).congr
      (fun _ h => congrArg (i.vel p ℓ) (B.tile_arc h.2))
  intro t ht
  have hh := ((B.arc_jet (Ioo_subset_Icc_self (B.inside ht))).read B.run.hp
    B.run.lt hk he i).comp t (B.angle_deriv ht)
  rw [mul_inv_cancel_right₀ (B.faster (B.inside ht)).ne'] at hh
  rw [B.tile_arc ht.2.le]
  exact hh.congr_of_eventuallyEq (eventually_of_mem (ge_mem_nhds ht.2)
    (fun _ e => congrArg (i.val p ℓ k) (B.tile_arc e)))

lemma bar_reparam (i : Readout) (ht : t∈Icc B.M (L*B.A)) :
    HasDerivWithinAt (fun u => i.val p ℓ k (B.tile u))
      (i.vel p ℓ (B.tile t)) (Icc B.M (L*B.A)) t := by
  have hh := ((B.bar_jet (t-B.M)).read B.run.hp B.run.lt hk he i).comp t
    ((hasDerivAt_id' t).sub_const B.M)
  rw [mul_one,mul_one] at hh
  rw [B.tile_bar ht.1]
  exact hh.hasDerivWithinAt.congr
    (fun _ e => congrArg (i.val p ℓ k) (B.tile_bar e.1))
    (congrArg (i.val p ℓ k) (B.tile_bar ht.1))

lemma tile_deriv (i : Readout) (ht : t∈Icc B.A (L*B.A)) :
    HasDerivWithinAt (fun u => i.val p ℓ k (B.tile u))
      (i.vel p ℓ (B.tile t)) (Icc B.A (L*B.A)) t := by
  rcases lt_trichotomy t B.M with h|e|h
  · exact (B.arc_reparam hk he i _ ⟨ht.1,h.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds h)))
        (fun _ hx => ⟨hx.1.1,hx.2⟩))
  · subst t
    rw [← Icc_union_Icc_eq_Icc B.ordered.le B.space]
    exact (B.arc_reparam hk he i _ (right_mem_Icc.mpr B.ordered.le)).union
      (B.bar_reparam hk he i (left_mem_Icc.mpr B.space))
  exact (B.bar_reparam hk he i ⟨h.le,ht.2⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (le_mem_nhds h)))
      (fun _ hx => ⟨hx.2,hx.1.2⟩))
end Seed
end PL01.Family.PG.Transfer
