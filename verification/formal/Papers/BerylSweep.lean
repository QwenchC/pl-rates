import Papers.BerylGrid
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}

lemma shadow (x : ι → ℝ) :
    ∃ q : ℕ → ι → ℚ,Tracks q x := by
  have h (n : ℕ) (i : ι) : ∃ a : ℚ,x i-(step n:ℝ)<a ∧ (a:ℝ)<x i+(step n:ℝ) := by
    have hs : 0<(step n:ℝ) := by exact_mod_cast step_pos n
    exact exists_rat_btwn (by linarith)
  choose q h₁ h₂ using h
  refine ⟨q,fun i => ?_⟩
  have hl := (tendsto_const_nhds (x:=x i)).sub step_lim
  have hr := (tendsto_const_nhds (x:=x i)).add step_lim
  rw [sub_zero] at hl
  rw [add_zero] at hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr (fun n => (h₁ n i).le)
    (fun n => (h₂ n i).le)

namespace Test
variable [Fintype κ₀] [DecidableEq κ₀] {P : (ι ⊕ κ₀ → ℝ) → Prop}

def sweep (p : Test P) (n : ℕ) (d : ι → ℚ) :=
  decide (∀ k : κ₀ → Fin (n+1),p.run n (Sum.elim d (fun i => pin n (k i)))=true)

lemma good (p : Test P) (d : ι → ℚ) (h : p.sweep n d=true)
    {x : κ₀ → ℝ} (hx : Block x) :
    P (Sum.elim (fun i => (d i:ℝ)) x) := by
  choose k hk using (fun i => cover n (hx i))
  unfold sweep at h
  apply p.valid _ _ _ _ (of_decide_eq_true h k)
  rintro (i|i)
  · simpa using (show 0≤(step n:ℝ) by exact_mod_cast (step_pos n).le)
  exact hk i

omit [DecidableEq κ₀] [Fintype κ₀] in
lemma moving {d : ℕ → ι → ℚ} {x : ι → ℝ} {k : ∀ n, κ₀ → Fin (n+1)} {y : κ₀ → ℝ}
    (hd : Tracks d x) (hy : Tendsto (fun n => sample n (k n)) net (𝓝 y)) :
    Tracks (fun n => Sum.elim (d n) (fun i => pin n (k n i))) (Sum.elim x y) := by
  rintro (i|i)
  · exact hd _
  exact tendsto_pi_nhds.mp hy _

theorem complete (p : Test P) {x : ι → ℝ} (h : ∀ y,Block y → P (Sum.elim x y)) :
    ∃ n,∃ d : ι → ℚ,p.sweep n d=true := by
  classical
  obtain ⟨d,hd⟩ := shadow x
  by_contra! hh
  have he (n : ℕ) : ∃ k : κ₀ → Fin (n+1),
      p.run n (Sum.elim (d n) (fun i => pin n (k i)))≠true := by
    by_contra! he
    have hv : p.sweep n (d n)=true := decide_eq_true he
    exact hh n (d n) hv
  choose k hk using he
  obtain ⟨y,hy,ht⟩ := cluster k
  obtain ⟨n,hn⟩ := (p.tends _ _ (moving hd ht) (h y hy)).exists
  exact hk n hn
end Test

end PL01.Family.Coin.Noise.Compute
