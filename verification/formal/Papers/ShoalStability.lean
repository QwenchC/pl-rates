import Papers.ShoalCouple
import Papers.ShoalSlope
import Papers.LoomTerms
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X₀ Y₀ : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {X Y : Panel N} {R₀ : Device N k}

lemma curvature (hn : 2≤N) (R : Device N k) (he : 0<ε) :
    ∃ r>0,∀ (δ : ℝ) (X Y : Panel N), (δ,X)∈ball (atZero N k) r →
      (δ,Y)∈ball (atZero N k) r → 0<δ → Clean k X → Clean k Y →
      height R (δ,X)+quoteAt R (δ,X) (Y-X)-height R (δ,Y) ≤
        2*curve (Y.1-X.1)+ε*‖Y-X‖^2 := by
  obtain ⟨r,hr,h⟩ := dual_ball hn R (show 0<2*ε by positivity)
  refine ⟨r,hr,?_⟩
  intro δ X Y hx hy hd c₁ c₂
  have hh := h δ X Y hx hy hd c₁ c₂
  have hs : symm (Y-X).1 := fun i j => by
    simp only [Prod.fst_sub,Pi.sub_apply,c₁.1 i j,c₂.1 i j]
  rw [differential_eq hn R hs,Prod.fst_sub] at hh
  linarith only [hh,sq_nonneg (drift (Y.1-X.1))]

lemma issue_limit (K : Couple N k) :
    Tendsto (fun δ => (δ,issue k (K.block δ))) (𝓝 (0:ℝ)) (𝓝 (atZero N k)) := by
  have hb := K.analytic
  have hp : Local (K.block 0) := by rw [K.initial_eq];exact init_local (by have := K.hn;omega)
  have hm := matrix_cda hb hp.pos
  have hg := gap_cda (table_cda hb) hm k
  have hc : ContinuousAt (fun δ => (δ,issue k (K.block δ))) 0 :=
    continuousAt_id.prodMk (hm.continuousAt.prodMk hg.continuousAt)
  simpa only [K.initial_eq,issue,panel,matrix_initial,table_initial,atZero,typical,origin] using hc.tendsto

theorem Couple.defect (K : Couple N k) (he : 0<ε) :
    ∀ᶠ x in 𝓝 (atZero N k),0<x.1 → Clean k x.2 →
    Saddle.bound x.1 (K.row x.1) x.2.1 x.2.2-height K.test x ≤
      2*curve (x.2.1-matrix (K.block x.1))+ε*‖x.2-issue k (K.block x.1)‖^2 := by
  obtain ⟨r,hr,h⟩ := curvature K.hn K.test he
  have hc : Tendsto (@Prod.fst ℝ (Panel N)) (𝓝 (atZero N k)) (𝓝 0) := continuousAt_fst
  have ht := (issue_limit K).comp hc
  have hu := eventually_nhdsWithin_iff.mp K.fits
  have hv := eventually_nhdsWithin_iff.mp K.points
  filter_upwards [ht.eventually (ball_mem_nhds _ hr),ball_mem_nhds _ hr,
    hc.eventually hu,hc.eventually hv] with x h₁ h₂ h₃ h₄ hd hy
  have h₅ := h₄ hd
  have hs : Clean k (issue k (K.block x.1)) := ⟨h₅.price.shape,gap_pin _ _ _⟩
  have h₆ := h x.1 _ x.2 h₁ h₂ hd hs hy
  rw [map_sub,priced_at,priced_at,height,h₃ hd] at h₆
  have he' : Saddle.bound x.1 (K.row x.1) (issue k (K.block x.1)).1 (issue k (K.block x.1)).2=(K.row x.1).t^2/2 := h₅.price.sharp
  rw [he',add_sub_cancel] at h₆
  exact h₆

end PL01.Family.Coin.Fixed.Core.Star
