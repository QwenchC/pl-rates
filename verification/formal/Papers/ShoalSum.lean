import Papers.SpireUpper
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}

/-- Integrate an affine one-sided slope bound by equal subdivisions.
No differentiability at a switch is required. -/
lemma sum_linear {f : ℝ → ℝ}
    (h : ∀ u v, 0≤u → u≤v → v≤1 → (v-u)*(a+b*v)≤f v-f u) :
    a+b/2≤f 1-f 0 := by
  have est (n : ℕ) (hn : 0< n) :
      a+b/2+b/2/n≤f 1-f 0 := by
    have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    have aux (k : ℕ) (hk : k≤ n) :
        (k:ℝ)/n*a+(k:ℝ)*(k+1)/2/(n:ℝ)^2*b≤f (k/n)-f 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hx : (k:ℝ)/n≤((k:ℝ)+1)/n :=
          div_le_div_of_nonneg_right (by linarith) hn'.le
        have hy : ((k:ℝ)+1)/n≤1 := (div_le_one hn').mpr (by exact_mod_cast hk)
        have he := h _ _ (by positivity) hx hy
        push_cast
        have hs := add_le_add he (ih (by omega))
        rw [sub_add_sub_cancel] at hs
        apply le_trans _ hs
        apply le_of_eq
        field_simp
        ring
    have t := aux n le_rfl
    rw [div_self hn'.ne'] at t
    apply le_trans _ t
    exact le_of_eq (by field_simp;ring)
  by_contra! bad
  let d := a+b/2-(f 1-f 0)
  have hd : 0<d := sub_pos.mpr bad
  obtain ⟨n,hn⟩ := exists_nat_gt (|b|/d)
  have hn' := lt_of_le_of_lt (div_nonneg (abs_nonneg _) hd.le) hn
  have he := est n (Nat.cast_pos.mp hn')
  have hv := (div_lt_iff₀ hd).mp hn
  have hb : b/2/n≤ -d := by unfold d;linarith only [he]
  linarith only [(div_le_iff₀ hn').mp hb,hv,neg_le_abs b,abs_nonneg b]

end PL01.Family.Coin.Fixed.Core.Star
