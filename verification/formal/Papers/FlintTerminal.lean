import Papers.FlintLast
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

def group (N k : ℕ) := Finset.univ \ Star.free N k

lemma ratio_input (K : Couple N k) :
    ContDiffAt ℝ ω (fun t => arrange (t,issue k (K.block t))) 0 := by
  have hd := K.d_cda
  have hm := K.mat_cda
  have hv : ContDiffAt ℝ ω (fun t => (t,issue k (K.block t))) 0 :=
    contDiffAt_id.prodMk (hm.prodMk (gap_cda hd hm _))
  exact (arrange_cda _).comp _ hv

lemma terminal_order (K : Couple N k) :
    ∃ w : Word (Star.free N k),∃ Y : ℝ → Row N,
      ContDiffAt ℝ ω Y 0 ∧ Y 0=origin N k ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),Decr (Y t) w.val ∧
        K.row t=Saddle.branch (share N) w (K.mat t) t (Y t) := by
  let g := fun t => arrange (t,issue k (K.block t))
  have h₀ : g 0=refPt (share N) (origin N k) := by
    simp [g,K.initial_eq,arrange,issue,panel,origin,seed,refPt]
  have he := K.test.center.fixed _ K.test.center.bright
  obtain ⟨w,_,hz,hg,h⟩ := K.test.proof.select K.test.center.selected
    (Y:=g) (ratio_input K) (h₀.trans he.symm)
  let Y := fun t => (K.test.replies w (g t)).2
  have ha : Y 0=origin N k := congrArg Prod.snd hz
  have hc : ContDiffAt ℝ ω Y 0 := hg.snd
  refine ⟨w,Y,hc,ha,?_⟩
  have hp := hc.continuousAt.tendsto
  rw [ha] at hp
  filter_upwards [K.fits,h,(hp.eventually (bright_near K.test.center.bright)).filter_mono
    nhdsWithin_le_nhds] with t hf ht h₁
  have h₂ := ht.2.1
  change Decr (Y t) w.val at h₂
  have ex := congrArg Prod.fst ht.2.2
  change (K.test.replies w (g t)).1=(K.mat t,t) at ex
  refine ⟨h₂,?_⟩
  rw [←hf]
  change matched _ _ (K.test.ask (g t))=_
  rw [ht.1,matched,ex]
  exact (branch_eq K.test.center.wt h₂ h₁ _ _).symm

structure Tail (K : Couple N k) where
  start : ℝ → Jet (Ix N)
  span : ℝ → ℝ
  smooth : Varies start 0
  analytic : ContDiffAt ℝ ω span 0
  pos : 0< span 0
  speed : (start 0).t=Saddle.speed (seed N)
  fits : ∀ᶠ t in 𝓝[>] (0:ℝ),
    K.row t=fly (K.mat t) t (group N k) (start t) (span t) ∧
    Segment (K.mat t) t (group N k) (start t) (span t) (K.row t).t

end PL01.Family.Coin.Fixed.Core.Star.Fair
