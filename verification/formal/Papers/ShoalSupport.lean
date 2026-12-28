import Papers.ShoalDefect
import Papers.ShoalPanel
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X₀ Y₀ : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {X Y : Panel N} {R₀ : Device N k}

lemma priced_at (R : Device N k) (δ : ℝ) (P X : Panel N) :
    quoteAt R (δ,P) X=Saddle.bound δ (R.row (arrange (δ,P))) X.1 X.2 :=
  priced _ _ _

lemma Usable.eq (h : Usable R₀ δ X) :
    quoteAt R₀ (δ,X) X=height R₀ (δ,X) := (priced_at _ _ _ _).trans h.1.sharp

lemma Usable.holds (h : Usable R₀ δ X) (g : Usable R₀ δ Y) :
    height R₀ (δ,Y)≤quoteAt R₀ (δ,X) Y := by
  obtain ⟨_,hG⟩ := g.2
  rw [priced_at]
  exact h.1.touching hG g.1

lemma Usable.delta (h : Usable R₀ δ X) (g : Usable R₀ δ Y) :
    height R₀ (δ,Y)-height R₀ (δ,X)≤quoteAt R₀ (δ,X) (Y-X) := by
  rw [map_sub,h.eq]
  exact sub_le_sub (h.holds g) le_rfl

def differential (R : Device N k) : Panel N →L[ℝ] Panel N →L[ℝ] ℝ :=
  (fderiv ℝ (quoteAt R) (atZero N k)).comp (ContinuousLinearMap.inr ℝ ℝ (Panel N))

lemma dual_ball (hn : 2≤N) (R : Device N k) (he : 0<ε) :
    ∃ r>0,∀ (δ : ℝ) (X Y : Panel N), (δ,X)∈ball (atZero N k) r →
      (δ,Y)∈ball (atZero N k) r → 0<δ → Clean k X → Clean k Y →
      quoteAt R (δ,X) (Y-X)+(differential R (Y-X) (Y-X)-ε*‖Y-X‖^2)/2≤
        height R (δ,Y)-height R (δ,X) := by
  obtain ⟨D,hD⟩ := q_strict hn R
  obtain ⟨r,hr,hi⟩ := strict_ball hD he
  obtain ⟨s,hs,hh⟩ := Metric.mem_nhds_iff.mp (small hn R)
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro δ X Y hX hY hd cx cy
  let g := fun t : ℝ => X+t • (Y-X)
  have hm (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : (δ,g t)∈ball (atZero N k) (min r s) := by
    have e : (δ,g t)=(1-t) • (δ,X)+t • (δ,Y) := by
      apply Prod.ext
      · simp;ring
      simp [g];module
    rw [e]
    exact (convex_ball _ _) hX hY (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have ok (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : Usable R δ (g t) :=
    hh (ball_subset_ball (min_le_right _ _) (hm t ht)) hd (cx.line cy t)
  have h₁ (t u : ℝ) (ht : 0≤ t) (h : t≤u) (hu : u≤1) :
      height R (δ,g t)-height R (δ,g u)≤quoteAt R (δ,g u) ((t-u) • (Y-X)) := by
    have e := (ok u ⟨ht.trans h,hu⟩).delta (ok t ⟨ht,h.trans hu⟩)
    rwa [show g t-g u=(t-u) • (Y-X) by unfold g;module] at e
  have h₂ (v : ℝ) (hv : v∈Set.Icc (0:ℝ) 1) :
      ‖quoteAt R (δ,g v)-quoteAt R (δ,X)-differential R (v • (Y-X))‖≤ε*‖v • (Y-X)‖ := by
    have e := hi (δ,X) (ball_subset_ball (min_le_left _ _) hX) (δ,g v)
      (ball_subset_ball (min_le_left _ _) (hm _ hv))
    have q : (δ,g v)-(δ,X)=(0,v • (Y-X)) := by simp [g]
    rw [q,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at e
    rw [differential,hD.hasFDerivAt.fderiv]
    exact e
  have w := tangent_sum (X:=X) (Y:=Y-X) (D:=differential R)
    (f:=fun u => height R (δ,u)) (L:=fun u => quoteAt R (δ,u)) h₁ h₂
  rwa [add_sub_cancel] at w

end PL01.Family.Coin.Fixed.Core.Star
