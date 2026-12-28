import Papers.RoofContract
import Papers.RoofPivot
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

namespace Chamber
variable (C : Chamber E ξ R)

lemma price_bound (hr : 0 < R) (hy : ‖C.Y‖+ξ+2 ≤ M) (hα : 0 ≤ α) (hαc : α ≤ 1)
    (hR : 8*M ≤ α*R) (hε : (1+α)^2*ξ ≤ ε) (hu : u ∈ C.points)
    (h : Touch C.points u v) : 2*u.2 ≤ ε*‖v‖^2 := by
  have hn := (C.bounds hu).1
  obtain ⟨W,hw,hf,hd⟩ := C.pivot hr hy hα hαc hR hu
  have ha := (C.contact hu hw hf h).trans (real_inner_le_norm _ _)
  have h1 := pow_le_pow_left₀ (by positivity) (ha.trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg v))) 2
  rw [mul_pow ‖v‖,mul_pow (1+α)] at h1
  have h2 : ‖C.P.starProjection u.1-C.Y‖^2 ≤ 2*ξ*u.2 :=
    C.cell.size (C.P.starProjection u.1,u.2) hu.1
  have he := (mul_nonneg (sq_nonneg _) C.cell.pos).trans hε
  rcases hn.eq_or_lt with h0|h0
  · rw [←h0,mul_zero];positivity
  apply le_of_mul_le_mul_left _ h0
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ ‖v‖^2*(1+α)^2 by positivity),
    mul_le_mul_of_nonneg_right hε (show 0 ≤ ‖v‖^2*u.2 by positivity)]

lemma nn (x : E) : 0 ≤ C.fn.f x := by
  rw [C.val]
  have := (C.bounds (C.mem x)).1
  positivity

lemma zero_at : C.fn.f C.Y=0 := by
  have h : cost 0 C.Y (C.opt C.Y) ≤ cost 0 C.Y (C.Y,0) :=
    isMinOn_iff.mp (C.model.minimal C.Y) _ C.tip
  exact le_antisymm (h.trans (by simp [cost,energy])) (C.nn _)

theorem convex_pl (hr : 0 < R) (hy : ‖C.Y‖+ξ+2 ≤ M) (hα : 0 ≤ α) (hαc : α ≤ 1)
    (hR : 8*M ≤ α*R) (hε : (1+α)^2*ξ ≤ ε) :
    Coin.ConvexPL (1/(1+ε)) C.fn := by
  refine ⟨?_,?_,⟨?_,?_⟩⟩
  · have h := Interp.lower C.model
    change Strong C.fn (-(0:ℝ)/(1-0)) at h
    simpa using h
  · intro x
    have hd := C.price_bound hr hy hα hαc hR hε (C.mem x) (C.support x)
    have he := (mul_nonneg (sq_nonneg _) C.cell.pos).trans hε
    rw [C.val]
    change 2*(1/(1+ε))*((C.opt x).2+‖C.fn.g x‖^2/2) ≤ _
    field_simp
    linarith only [hd]
  · rintro _ ⟨x,rfl⟩
    exact C.nn _
  intro z hz
  exact hz ⟨C.Y,C.zero_at⟩

end Chamber

end PL01.Family.Oracle.Ill.Roof
