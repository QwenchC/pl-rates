import Papers.WeaveBright
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma last_barrier (hc : ∀ t∈Icc a b, ContinuousAt f t) (hb : f b=0)
    (hd : ∀ t∈Icc a b, f t=0 → ∃ u<0, HasDerivAt f u t)
    (ht : t∈Ico a b) : 0<f t := by
  obtain ⟨u,hu,hf⟩ := hd b (right_mem_Icc.mpr (ht.1.trans ht.2.le)) hb
  have h := hf.tendsto_slope.mono_left (show 𝓝[<] b ≤ 𝓝[≠] b from
    nhdsWithin_mono _ (fun _ hy => (ne_of_lt hy)))
  obtain ⟨s,hs,hv⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.2)).and
    (h.eventually (gt_mem_nhds hu))).exists
  change _root_.slope f b s<0 at hv
  rw [slope_def_field,hb,sub_zero,div_neg_iff] at hv
  have he : 0<f s := hv.elim (fun h => h.1) (fun h => (by linarith only [h.2,hs.2] : False).elim)
  have ss : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2.le
  exact backward (fun x hx => hc x (ss hx)) he (fun x hx => hd x (ss hx))
    (show t∈Icc a s from ⟨ht.1,hs.1.le⟩)

def target (B : Seed p ℓ β L) (c : ℝ) := ray B c (mark B)
namespace Scope
variable (H : Scope B c)
include H

lemma term : target B c B.z=mark B := tip H.hr H.hc (mark_pos B)
lemma clear (ht : t∈B.arcSet) (h : 0≤t) :
    (1-ℓ)*rwgt ℓ t≤B.U (day B) t*(B.back (day B) c t+B.j (day B) t) :=
  (daytime ht h).clear_day H h (sunRow (H.sun ht h))

lemma active (ht : t∈B.arcSet) : B.Room (target B c) c t := by
  have he := nn H.hr H.hc (mark_gt B) H.test ht
  refine Seed.room ht H.hr H.hc he.le ?_ (Mirror.cap H.kind H.low H.hc H.hu H.test ht).le
    (angular_deriv ht H.hr (positive H.hr H.hc (mark_pos B) ht)).1
  rcases le_total 0 t with h|h
  · exact (line H.hr H.hc (mark_gt B) ⟨h,ht.2⟩).le
  exact h.trans he.le

lemma law (ht : t∈B.arcSet) : Ω p ℓ (target B c) t=
    B.U (target B c) t*(B.back (target B c) c t-B.j (target B c) t) :=
  ode ht H.hr H.hc (positive H.hr H.hc (mark_pos B) ht)

lemma meet (ht : t∈B.arcSet) (h : 0≤ t) (he : target B c t=day B t) :
    deriv (target B c) t-deriv (day B) t<0 := by
  have hq := H.sun ht h
  have h1 := daytime ht h
  have h2 := h1.back H (r:=3) (Or.inr ⟨div_nonneg h B.run.hz.le,rfl⟩) hq.disc
  have h3 := h1.flow (by linarith only [hq.omega])
  have h4 := H.law ht
  have h5 := mul_nonpos_of_nonneg_of_nonpos (h1.within H).hu.le (sub_nonpos.mpr h2)
  rw [U,Seed.back,j,he] at h4
  have e : Ω p ℓ (target B c) t≤0 := h4.le.trans h5
  rw [Ω,he] at e
  rw [Ω] at h3
  apply neg_of_mul_neg_left _ (H.active ht).hw.le
  linarith only [e,h3]

lemma higher (ht : t∈Ico 0 B.z) : day B t< target B c t := by
  have sub : Icc 0 B.z ⊆ B.arcSet := Icc_subset_Icc_left (neg_nonpos.mpr B.run.hz.le)
  have hd (s : ℝ) (hs : s∈Icc 0 B.z) :=
    (H.active (sub hs)).smooth.hasDerivAt.sub (daytime (sub hs) hs.1).smooth.hasDerivAt
  apply sub_pos.mp
  refine last_barrier (f:=fun s => target B c s-day B s)
    (fun s hs => (hd s hs).continuousAt) ?_ ?_ ht
  · rw [H.term,mark,day,div_self B.run.hz.ne',front]
    ring_nf
  intro s hs e
  exact ⟨_,H.meet (sub hs) hs.1 (sub_eq_zero.mp e),hd s hs⟩
end Scope

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
