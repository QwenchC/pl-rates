import Papers.RoofBuild
import Papers.RoofFinish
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

theorem hard (ha : 0<a) (hb : 0<b) (hr : 0<r) (hl : r < product a b n)
    (hα : 0 < α) (hαc : α ≤ 1) (hε : (1+α)^2*(2*a+n*b) ≤ ε) :
    ∃ ν, 0<ν ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d : ℕ),
      n+1+d+2 ≤ finrank ℝ E → Hard E (n+1) d (1/(1+ε)) r ν := by
  have hh : r < share a*stageCap a b n := by
    unfold product at hl
    unfold stageCap
    rwa [show share a*((share b^2)^n*share a)=share a^2*(share b^2)^n by ring]
  obtain ⟨q,t,ht,hq,hu,hr'⟩ := divide_step (share_pos ha) hr hh
  obtain ⟨y,hy⟩ := radius ha ht hq (hu.le.trans (cap_le ha hb n))
  let M := 2*(2*a+n*b)+2*((n:ℝ)+3)
  let R := 8*M/α
  have hm : 0<M := by unfold M;positivity
  have hr0 : 0<R := by unfold R;positivity
  have hR : 8*M ≤ α*R := by rw [show R=8*M/α by rfl,mul_div_cancel₀ _ hα.ne']
  have hm' : M ≤ R := by linarith only [hR,hm,mul_le_of_le_one_left hr0.le hαc]
  have ht' : r < floorVal a y := by rwa [hy.output]
  have h1 := build ha hb (Nat.le_succ n) (ht.trans hq) hu (R:=R)
    (by unfold M at hm';linarith only [hm',ha,show 0≤n*b by positivity])
  obtain ⟨ν,⟨h,hs⟩,hn,he⟩ := ((h1.and (same_room hy.room R)).and (end_room ht' R)).exists
  refine ⟨ν,hn,?_⟩
  intro E _ _ _ _ _ d hd
  have h0 := h E d (by omega)
  exact h0.finish ha hr0 (by unfold M;rw [Nat.cast_succ];apply le_of_eq;ring) hm'
    hα.le hαc hR (by rw [show a+n*b+a=2*a+n*b by ring];exact hε)
    hd hy hs hn he

end PL01.Family.Oracle.Ill.Roof
