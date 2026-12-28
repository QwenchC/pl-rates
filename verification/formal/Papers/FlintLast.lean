import Papers.FlintGain
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x₀ : E} {U : Row N} {Q : E → Mat N} {Y : E → Row N} {T : E → ℝ}
  {J : Finset (Ix N)} {A₀ : E → Jet (Ix N)} {l₀ : List (Ix N)}

/-- An analytic choice of the last positive interval, retaining the
predecessor even when several earlier switches coincide. -/
lemma tail_data (hQ : ContDiffAt ℝ ω Q x₀) (hT : ContDiffAt ℝ ω T x₀)
    (h₀ : T x₀=0) (hY : ∀ i,ContDiffAt ℝ ω (fun x => Y x i) x₀)
    (hu : ∀ i,0<U i) (he : Q x₀=Saddle.diag U)
    (ok : Allowed J l₀) (hne : l₀≠[]) (hp : ∀ i∈l₀,0<Y x₀ i)
    (ha : Varies A₀ x₀) (ht : (A₀ x₀).t=Saddle.speed (Saddle.diag U))
    (hv : (A₀ x₀).v=(launch (Saddle.diag U)).v) :
    ∃ B : E → Jet (Ix N),∃ L : E → ℝ,
    Varies B x₀ ∧ ContDiffAt ℝ ω L x₀ ∧ 0<L x₀ ∧
    (B x₀).t=Saddle.speed (Saddle.diag U) ∧
    (∀ x, Saddle.run (Q x) (T x) J (A₀ x) (Y x) l₀=
      fly (Q x) (T x) (J \ l₀.toFinset) (B x) (L x)) ∧
    ∀ᶠ x in 𝓝 x₀,Route (Q x) (T x) J (A₀ x) → Decr (Y x) l₀ →
      (∀ i∈l₀,0≤Y x i) →
      (∃ I,Route (Q x) (T x) I (B x) ∧ J \ l₀.toFinset⊆I) ∧
        Leg (Q x) (T x) (J \ l₀.toFinset) (B x) (L x) := by
  induction l₀ generalizing J A₀ with
  | nil => contradiction
  | cons i is ih =>
    let c := fun x => Y x i-peak (Y x) is
    let F := fun x => fly (Q x) (T x) (J.erase i) (A₀ x) (c x)
    have hc : ContDiffAt ℝ ω c x₀ := (hY i).sub (peak_cda hY is)
    obtain ⟨hb,leg⟩ := leg_local hQ ha hT hc h₀ hu he ok.left ok.right ht hv
    rw [rem_cons]
    by_cases h : is=[]
    · subst is
      simp only [List.toFinset_nil,show J.erase i \ ∅=J.erase i by simp]
      refine ⟨A₀,c,ha,hc,by simpa [c,peak] using hp i List.mem_cons_self,ht,
        fun _ => rfl,?_⟩
      filter_upwards [leg] with _ hL h _ _
      exact ⟨⟨J,h,erase_subset _ _⟩,hL⟩
    have bt : (F x₀).t=Saddle.speed (Saddle.diag U) := by simp only [F,h₀,fly_t,rot_flat,ht]
    have bv : (F x₀).v=(launch (Saddle.diag U)).v := by
      funext j
      simp only [F,h₀,fly_v,rot_flat,hv]
    obtain ⟨B,L,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih (A₀:=F) ok.tail h
      (fun _ hj => hp _ (List.mem_cons_of_mem _ hj)) hb bt bv
    refine ⟨B,L,h₁,h₂,h₃,h₄,h₅,?_⟩
    filter_upwards [leg,h₆] with x hl he hx hy hz
    exact he (hx.step (erase_subset _ _) (duration_nn hy (hz _ List.mem_cons_self)) hl)
      hy.tail (fun _ hj => hz _ (List.mem_cons_of_mem _ hj))

end PL01.Family.Coin.Fixed.Core.Star.Fair
