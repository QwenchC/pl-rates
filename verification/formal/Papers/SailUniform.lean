import Papers.SailItinerary
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
variable {Q : E → Grid ι} {P : E → Vec ι} {I : Finset ι}
variable {A : E → Jet ι} {D X T : E → ℝ}

variable {U : Vec ι} {xs : List ι} {Y : E → Vec ι}

omit [Fintype ι] [DecidableEq ι] in
lemma peak_cda (hy : ∀ i, ContDiffAt ℝ ω (fun e => Y e i) x₀) (xs : List ι) :
    ContDiffAt ℝ ω (fun e => peak (Y e) xs) x₀ := by
  cases xs with
  | nil => exact contDiffAt_const
  | cons i _ => exact hy i

lemma run_local (hq : ContDiffAt ℝ ω Q x₀)
    (hd : ContDiffAt ℝ ω D x₀) (hz : D x₀=0)
    (hy : ∀ i, ContDiffAt ℝ ω (fun e => Y e i) x₀)
    (hu : ∀ i, 0<U i) (he : Q x₀=diag U)
    (ha : Varies A x₀) (ht : (A x₀).t=speed (diag U)) (hv : (A x₀).v=(launch (diag U)).v)
    (ok : Allowed I xs) :
    Varies (fun e => run (Q e) (D e) I (A e) (Y e) xs) x₀ ∧
    ∀ᶠ e in 𝓝 x₀, Route (Q e) (D e) I (A e) → Decr (Y e) xs →
      (∀ i∈xs, 0≤Y e i) → Route (Q e) (D e) (I \ xs.toFinset) (run (Q e) (D e) I (A e) (Y e) xs) := by
  induction xs generalizing I A with
  | nil =>
    refine ⟨ha,Eventually.of_forall fun e h _ _ => ?_⟩
    simpa using h
  | cons i is ih =>
    let L := fun e => Y e i-peak (Y e) is
    let B := fun e => fly (Q e) (D e) (I.erase i) (A e) (L e)
    have hl : ContDiffAt ℝ ω L x₀ := (hy i).sub (peak_cda hy is)
    obtain ⟨hb,leg⟩ := leg_local hq ha hd hl hz hu he ok.left ok.right ht hv
    have bt : (B x₀).t=speed (diag U) := by simp only [B,hz,fly_t,rot_flat,ht]
    have bv : (B x₀).v=(launch (diag U)).v := by
      funext j
      simp only [B,hz,fly_v,rot_flat,hv]
    obtain ⟨a,g⟩ := ih (A:=B) hb bt bv ok.tail
    refine ⟨a,?_⟩
    filter_upwards [leg,g] with e h₁ h₂ h₃ h₄ h₅
    rw [rem_cons,run_cons]
    exact h₂ (h₃.step (erase_subset _ _) (duration_nn h₄ (h₅ _ List.mem_cons_self)) h₁)
      h₄.tail (fun j hj => h₅ j (List.mem_cons_of_mem _ hj))

end PL01.Family.Coin.Fixed.Core.Saddle
