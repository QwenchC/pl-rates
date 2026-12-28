import Papers.FlintCells
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

def feeRatio (K : Couple N k) (δ : ℝ) := Saddle.total (K.row δ).first/(K.row δ).t/earn (K.block δ)
def weights (K : Couple N k) (δ : ℝ) := Saddle.coef (K.mat δ) (group N k)

lemma group_eq (hq : q.val=p.val+1) : group N p.val={p,q} := by
  ext i
  simp only [group,Finset.mem_sdiff,Finset.mem_univ,free_mem,true_and,Finset.mem_insert,
    Finset.mem_singleton,Fin.ext_iff]
  rw [hq]
  tauto

structure Window {p : Ix N} {K : Couple N p.val} (T : Tail K) (q : Ix N) (δ L : ℝ) : Prop where
  nextIndex : q.val=p.val+1
  big : 1≤L
  card : (N:ℝ)+1≤L
  pt : Point p.val δ (K.block δ) (K.row δ)
  tight : Star.tight δ (K.block δ) (K.row δ)
  det : (block K δ).det≠0
  lim : δ≤1
  coeff : ∀ i j,|K.scheme δ i j|≤L
  coefH : ∀ i j,|tweak K p q δ i j|≤L
  positive : ∀ j<p,1≤L*tilt K p q δ j
  cost : |K.diagMass p δ|≤L
  speed : Saddle.speed (K.mat δ)≤L
  length : (K.row δ).len≤L
  ratio : feeRatio K δ≤L
  weight : ∀ i∈group N p.val,1≤L*weights K δ i
  high : ∀ i,|weights K δ i|≤L
  box : Cells T δ L
  h : 0<T.span δ
  arc : Segment (K.mat δ) δ (group N p.val) (T.start δ) (T.span δ) (K.row δ).t
  stop : K.row δ=T.atStep δ (T.span δ)

lemma fee_cont (K : Couple N k) : ContinuousAt (feeRatio K) 0 := by
  have he : earn (K.block 0)≠0 := by
    rw [K.initial_eq,earn_ref K.npos]
    have := K.hw
    positivity
  exact ((first_cda K.varies).continuousAt.div K.varies.t.continuousAt
    (by rw [K.time0];norm_num)).div (earn_cda K.analytic).continuousAt he

lemma weight_cda (K : Couple N k) :
    ContDiffAt ℝ ω (weights K) 0 :=
  coef_cda K.mat_cda (by rw [K.matrix0];exact regular_diag (share_pos K.npos) _)

lemma weight_pos (K : Couple N k) (i : Ix N) (hi : i∈group N k) : 0<weights K 0 i := by
  simp [weights,K.matrix0,seed,coef_diag (share_pos K.npos),hi,share_pos K.npos i]

lemma price_window {K : Couple N p.val} (T : Tail K) (hq : q.val=p.val+1) :
    ∀ᶠ x in regime, Window T q x.2 x.1 := by
  have hq' : p<q := show p.val<q.val by omega
  have h₁ := eventually_all.mpr fun i => eventually_all.mpr fun j => base_bound
    (contDiffAt_pi.mp (contDiffAt_pi.mp K.d_cda i) j).continuousAt
  have h₂ := eventually_all.mpr fun i => eventually_all.mpr fun j => base_bound
    (contDiffAt_pi.mp (contDiffAt_pi.mp (tweak_cda K p q) i) j).continuousAt
  have h₃ := eventually_all.mpr fun i => base_bound
    (contDiffAt_pi.mp (weight_cda K) i).continuousAt
  have h₄ : ∀ᶠ x in regime,∀ j<p,1≤x.1*tilt K p q x.2 j := by
    simp only [eventually_all]
    exact fun j hj => base_pos (tilt_cont K p q j) (tilt_pos K hq' hj)
  have h₅ : ∀ᶠ x in regime,∀ i∈group N p.val,1≤x.1*weights K x.2 i := by
    simp only [eventually_all]
    exact fun j hj => base_pos (contDiffAt_pi.mp (weight_cda K) j).continuousAt (weight_pos K j hj)
  have hs := speed_cda K.mat_cda
    (by rw [K.matrix0];exact regular_diag (share_pos K.npos) _)
    (by rw [K.matrix0];exact diag_mass (share_pos K.npos))
  have ha := (nonsingular K).and (K.tight_event.and (T.analytic.continuousAt.eventually
    (lt_mem_nhds T.pos)))
  have hu := K.points.and (T.fits.and ((ha.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num))))
  filter_upwards [rise (eventually_ge_atTop (1:ℝ)),rise (eventually_ge_atTop ((N:ℝ)+1)),
    fall hu,h₁,h₂,h₃,h₄,h₅,T.cells,base_bound (K.diagonal_cont p),
    base_bound hs.continuousAt,base_bound K.varies.len.continuousAt,base_bound (fee_cont K)]
    with x a b z h₁ h₂ h₃ h₄ h₅ ht h₆ h₇ h₈ h₉
  obtain ⟨hp,⟨hm,hl⟩,⟨hn,he,hj⟩,hv⟩ := z
  exact ⟨hq,a,b,hp,he,hn,hv.2,h₁,h₂,h₄,h₆,(le_abs_self _).trans h₇,
    (le_abs_self _).trans h₈,(le_abs_self _).trans h₉,h₅,h₃,ht,hj,hl,hm⟩

end PL01.Family.Coin.Fixed.Core.Star.Fair
