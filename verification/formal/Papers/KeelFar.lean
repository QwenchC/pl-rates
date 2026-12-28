import Papers.KeelReserve
import Papers.KeelLog
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}
variable {R : Schedule N}

open Oracle Oracle.Ill.Batch
variable {C D₁ : Steps.Sheet E R.δ} {M₀ : Alg E}

structure High (R : Schedule N) (C : Steps.Sheet E R.δ) (M₀ : Alg E) (n : ℕ) : Prop where
  origin : R.ht n≤(C.opt 0).2
  before : ∀ i≤ n,R.ht n≤(C.opt (query C.fn M₀ i)).2

structure Outer (R : Schedule N) (C : Steps.Sheet E R.δ) (M₀ : Alg E) (W : Submodule ℝ E)
    (u : E) (k l n : ℕ) : Prop where
  log : Steps.History C M₀ W k l n
  high : High R C M₀ n
  dual : Dual C.P C.H u
  budget : ‖u‖^2+reserveCost R n≤1/2

lemma High.step (h : High R C M₀ n) (hn : n+1≤N)
    (follow : Steps.Follows C D₁ M₀ n)
    (hh : R.ht (n+1)≤(D₁.opt (query C.fn M₀ (n+1))).2) :
    High R D₁ M₀ (n+1) := by
  have hr := R.lower (Nat.le_succ n) hn
  refine ⟨by rw [follow.origin];exact hr.trans h.origin,?_⟩
  intro j hj
  rcases hj.eq_or_lt with h₀|h₀
  · rw [h₀,follow.steps _ le_rfl];exact hh
  rw [follow.opt _ (by omega)]
  exact hr.trans (h.before _ (by omega))

namespace Outer
variable (F : Outer R C M₀ W u k l n)
include F

lemma append (A : NextAxis C M₀ V e k l n) (a : ℝ) :
    ∃ D₁, Adds C D₁ e (√a • e) (-R.cost n) ∧ Steps.Follows C D₁ M₀ n := by
  have h (x) (hx : R.ht n≤(C.opt x).2) :
      Wall R.δ (√a • e,-R.cost n) (C.opt x).1≤(C.opt x).2 := by
    rw [known_off A.perp (C.mem x).1]
    simpa [Schedule.ht,Schedule.cost,heightAt,sub_eq_add_neg] using hx
  have h₀ := h 0 F.high.origin
  obtain ⟨D,hD⟩ := add_sheet C A.perp A.norm (mem_sup_right
    (Submodule.smul_mem _ _ (mem_span_singleton_self _))) h₀
  exact ⟨D,hD,hD.follows A h₀ (fun j hj => h _ (F.high.before _ hj))⟩

lemma finish (A : NextAxis C M₀ V e k l n) (hn : n+1=N) : Lower R M₀ := by
  let p := Fin.last N
  have hp := R.step_pos p
  obtain ⟨D,H,f⟩ := F.append A (R.step p)
  have h := dual_insert H hp F.dual
  have hs : ‖u+(√(R.step p))⁻¹ • e‖^2≤1/2 := by
    rw [(more_axis A.perp A.norm hp F.dual.1).2.1]
    have h₀ := F.budget
    rw [reserve_last R hn] at h₀
    exact h₀
  refine ⟨D.fn,D.global R.hd h hs,f.start.trans F.log.start,?_⟩
  have hu : (√(R.step p) • e,-R.cost n)∈D.H := by rw [H.walls];exact Set.mem_insert _ _
  have hg := D.guard hu (query C.fn M₀ N)
  rw [f.steps N (by omega)]
  rw [norm_axis hp A.norm,real_inner_smul_left,real_inner_comm _ e,A.fresh (by omega : N≤ n+1)] at hg
  rw [Schedule.prize,R.last_value hn]
  unfold p at hg
  linarith only [hg]
end Outer

end PL01.Family.Coin.Fixed.Core.Star.Play
