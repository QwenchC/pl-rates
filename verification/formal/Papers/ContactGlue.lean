import Papers.ContactGlobal
import Papers.ContactTileJet
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

namespace Seed
variable (B : Seed p ℓ β L)

variable {i j : ℤ}

variable (hk : 0<k) (he : (1-p)*k^2=p-ℓ)
include hk he

lemma step_deriv (q : Readout) (ht : t∈Icc (B.step i) (B.step (i+1))) :
    HasDerivWithinAt (fun u => q.val p ℓ k (B.path u))
      (q.vel p ℓ (B.path t)) (Icc (B.step i) (B.step (i+1))) t := by
  have h := B.tile_deriv hk he q (B.scaled ht)
  have hm : MapsTo (fun u => u/L^i) (Icc (B.step i) (B.step (i+1))) (Icc B.A (L*B.A)) :=
    fun _ h => B.scaled h
  have hc := (h.comp t ((hasDerivAt_id' t).div_const (L^i)).hasDerivWithinAt hm).const_mul
    (L^i*q.jac (L^i) (alt i))
  have hv : ∀ u∈Icc (B.step i) (B.step (i+1)), q.val p ℓ k (B.path u)=
      L^i*q.jac (L^i) (alt i)*q.val p ℓ k (B.tile (u/L^i)) := by
    intro u hu
    rw [B.on_step hu,q.val_scale _ _ _ _ (alt_sq i)]
  have h1 := hc.congr (f₁:=fun u => q.val p ℓ k (B.path u)) hv (hv _ ht)
  rw [B.on_step ht,q.vel_scale _ _ _ (alt_sq i)]
  convert! h1 using 1
  have := B.cp i
  field_simp

lemma pos_deriv (q : Readout) (ht : 0<t) :
    HasDerivAt (fun u => q.val p ℓ k (B.path u)) (q.vel p ℓ (B.path t)) t := by
  obtain ⟨i,h1,h2⟩ := B.cover ht
  have h3 := B.step_deriv hk he q (show t∈Icc (B.step i) (B.step (i+1)) from ⟨h1,h2.le⟩)
  rcases h1.eq_or_lt with e|e
  · have hi := B.order (show i-1 < i by omega)
    have h4 : t∈Icc (B.step (i-1)) (B.step (i-1+1)) := by
      rw [sub_add_cancel,← e]
      exact right_mem_Icc.mpr hi.le
    have h5 := B.step_deriv hk he q h4
    rw [sub_add_cancel] at h5
    have h6 := h5.union h3
    rw [Icc_union_Icc_eq_Icc hi.le (h1.trans h2.le)] at h6
    exact h6.hasDerivAt (Icc_mem_nhds (hi.trans_eq e) h2)
  exact h3.hasDerivAt (Icc_mem_nhds e h2)

lemma global_deriv (q : Readout) (ht : t≠0) :
    HasDerivAt (fun u => q.val p ℓ k (B.path u)) (q.vel p ℓ (B.path t)) t := by
  rcases ht.lt_or_gt with h|h
  · have hs : (-1:ℝ)^2=1 := by norm_num
    have hd := ((B.pos_deriv hk he q (neg_pos.mpr h)).comp t (hasDerivAt_id' t).neg).const_mul
      ((-1)*q.jac (-1) (-1))
    have heq (u : ℝ) : q.val p ℓ k (B.path u)=
        (-1)*q.jac (-1) (-1)*q.val p ℓ k (B.path (-u)) := by
      rw [← q.val_scale _ _ _ _ hs,← B.reflect,neg_neg]
    have hh := hd.congr_of_eventuallyEq (f₁:=fun u => q.val p ℓ k (B.path u))
      (Eventually.of_forall heq)
    rw [B.reflect,q.vel_scale _ _ _ hs] at hh
    convert! hh using 1
    cases q <;> simp [Readout.jac]
  exact B.pos_deriv hk he q h
end Seed
end PL01.Family.PG.Transfer
