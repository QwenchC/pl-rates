import Papers.TwinBase
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

lemma fixed_valid (hn : 2≤N) (R : Device N k) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),Usable R δ (typical N k) := by
  have ht : Tendsto (fun δ => (δ,typical N k)) (𝓝[>] (0:ℝ)) (𝓝 (atZero N k)) :=
    (show ContinuousAt (fun δ => (δ,typical N k)) (0:ℝ) by fun_prop).continuousWithinAt.tendsto
  filter_upwards [ht.eventually (small hn R),self_mem_nhdsWithin] with _ h hd
  exact h hd (clean_seed _ _)

lemma swap_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : Ix N → E} {H V : Row N} {X : ℝ → E} (he : ∀ i,H i.rev=V i)
    (ht : Saddle.Test G δ t H X) : Saddle.Test (fun i => G i.rev) δ t V X :=
  ⟨ht.stop,ht.lip,fun u hu i => by rw [←he];exact ht.paid _ hu _⟩

lemma switch_bound {i j : ℕ} (R : Device N i) (S : Device N j)
    (hr : Usable R δ (typical N i)) (hs : Usable S δ (typical N j))
    (he : ∀ p : Ix N, origin N i p.rev=origin N j p) :
    timeCap R (δ,typical N i)≤ timeCap S (δ,typical N j) := by
  have h₁ := hr.1.arc.choose_spec.time
  have h₂ := hs.1.arc.choose_spec.time
  change _ = timeCap R (δ,typical N i) at h₁
  change _ = timeCap S (δ,typical N j) at h₂
  rw [←h₁,←h₂]
  obtain ⟨G,hG⟩ := hr.2
  have hv : Gram (seed N) (fun i => G i.rev) :=
    fun i j => (reverse_seed N i j).symm.trans (hG i.rev j.rev)
  obtain ⟨X,hX⟩ := (hr.1.exactTest hG hr.1.tp.le).mpr le_rfl
  exact (hs.1.exactTest hv hr.1.tp.le).mp ⟨X,swap_test he hX⟩

lemma EvenPair.reflection (D : EvenPair p i) (R : Device N p.val) (S : Device N i) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),cap R (δ,typical N p.val)=cap S (δ,typical N i) := by
  filter_upwards [fixed_valid D.len R,fixed_valid D.len S,self_mem_nhdsWithin] with δ hr hs hd
  have h₁ := switch_bound S R hs hr D.reverse
  have h₂ := switch_bound R S hr hs (fun j => by rw [←D.reverse,Fin.rev_rev])
  have e := le_antisymm h₂ h₁
  exact mul_left_cancel₀ (Set.mem_Ioi.mp hd).ne' (add_left_cancel e)

end PL01.Family.Coin.Fixed.Core.Star
