import Papers.FlintProfit
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
variable {K₀ : Couple N p.val} {T : Tail K₀}
universe u₁
open Interp
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {Z : E}

def tables (K : Couple N p.val) (q : Ix N) (δ t : ℝ) (i : Fin 2) : Table :=
  absolute (lift (side K q δ (long t δ) (if i=0 then short t δ else -short t δ)))

lemma mixture (W : Window T q δ L) (he : 0<p.val) (R : Tune N L t)
    (hp : 0<μ) (hm : μ=δ^2/(1+δ^2)) (hs : μ≤δ^2) :
    Guaranty.{u₁} μ N 2 (tables K₀ q δ t) (fun _ => 1/2)
      (K₀.value δ-reward t L*μ^4) := by
  refine ⟨fun _ => by norm_num,by norm_num [Fin.sum_univ_two],?_⟩
  intro E _ _ _ F hF h₀
  have h := win_scaled W he R (prepare W.dt hm hF h₀)
  rw [proceeds,proceeds,scaled_f,smul_zero,h₀,scaled_out,scaled_out,←sub_div,←sub_div,←add_div,
    le_div_iff₀ (sq_pos_of_pos W.dt)] at h
  rw [Fin.sum_univ_two,Germ.value]
  simp only [tables,ite_true,ite_eq_right (show (1:Fin 2)≠0 by decide)]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hs 4) (reward_pos R.tp W.lp).le
  linarith only [h,h₁]

lemma select (T : Tail K₀) (hq : q.val=p.val+1) :
    ∃ L,0<L ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),Window T q δ L := by
  have h := price_window T hq
  rw [regime,eventually_curry_iff] at h
  obtain ⟨L,hL⟩ := h.exists
  exact ⟨L,hL.exists.choose_spec.lp,hL⟩

end PL01.Family.Coin.Fixed.Core.Star.Fair
