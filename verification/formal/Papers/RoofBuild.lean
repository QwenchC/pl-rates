import Papers.RoofGrow
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
open MeasureTheory
open scoped ENNReal
variable {T : Rot E} {G F : Smooth E} {A₀ : Alg E} {N : ℕ}

theorem build (ha : 0<a) (hb : 0<b) (hk : n≤N) (hr : 0<r) (hl : r < stageCap a b n)
    (hR : a+n*b+2*(n+1:ℝ) ≤ R) :
    ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d : ℕ),
      n+d+2 ≤ finrank ℝ E → Built E N (n+1) d (a+n*b) R ν r := by
  induction n generalizing r with
  | zero =>
    simp only [stageCap,pow_zero,one_mul] at hl
    simp only [Nat.cast_zero,zero_mul,add_zero,zero_add,mul_one] at hR ⊢
    exact first ha hl hR N
  | succ n ih =>
    have hh : r<share b^2*stageCap a b n := by
      unfold stageCap at hl ⊢
      rw [pow_succ'] at hl
      rwa [←mul_assoc]
    obtain ⟨q,t,ht,hq,hu,hr'⟩ := divide_step (pow_pos (share_pos hb) _) hr hh
    obtain ⟨y,hy⟩ := radius hb ht hq (hu.le.trans (cap_le ha hb n))
    rw [Nat.cast_succ] at hR ⊢
    have h1 := ih (by omega) (ht.trans hq) hu (by linarith)
    have ht' : r<threshold b y := by rwa [hy.height]
    filter_upwards [h1,same_room hy.room R,height_room hy.pos ht' R] with ν h hs hh'
    intro E _ _ _ _ _ d hd
    have h0 := h E d (by omega)
    rw [show a+((n:ℝ)+1)*b=a+n*b+b by ring]
    exact h0.grow hb hk (by rw [Nat.cast_succ];linarith) hd hy hq hs hh'

end PL01.Family.Oracle.Ill.Roof
