import Papers.KeelFar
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

namespace Outer
variable (F : Outer R C M₀ W u k l n)
include F

lemma advance (A : NextAxis C M₀ V e k l n) (hn : n+1<N) :
    ∃ D₁ W' u',Outer R D₁ M₀ W' u' k l (n+1) := by
  let p : Ix N := ⟨n+1,by omega⟩
  have hp := R.step_pos p
  have hq : R.cost (n+1)=R.cost n+R.step p := R.grow (by omega)
  obtain ⟨D,H,f⟩ := F.append A (R.step p)
  refine ⟨D,extended V e,_,f.history F.log A H,?_,dual_insert H hp F.dual,?_⟩
  · apply F.high.step hn.le f
    have h : (√(R.step p) • e,-R.cost n)∈D.H := by rw [H.walls];exact Set.mem_insert _ _
    apply D.high R.hd h _ _ (R.charge hn.le)
    · rw [H.walls]
      rintro w (rfl|hw)
      · exact (real_inner_self_eq_norm_sq _).le
      rw [real_inner_smul_right,Oracle.Ill.Roof.polar (C.axes w hw) A.perp,mul_zero]
      exact sq_nonneg _
    rw [norm_axis hp A.norm,real_inner_smul_left,real_inner_comm _ e,A.fresh le_rfl,hq]
    exact le_of_eq (by ring)
  rw [(more_axis A.perp A.norm hp F.dual.1).2.1,add_assoc]
  have hx := F.budget
  rw [reserve_step R (by omega)] at hx
  exact hx

omit F in
theorem done (h : Outer R C M₀ W u k l n) (acc : Access M₀ N k l) (hn : n<N) :
    Lower R M₀ := by
  induction he : N-n generalizing n C W u with
  | zero => omega
  | succ j ih =>
    obtain ⟨V,e,A⟩ := h.log.reserve acc hn
    rcases (show n+1≤N from hn).eq_or_lt with h₁|h₁
    · exact h.finish A h₁
    obtain ⟨D,W',u',H⟩ := h.advance A h₁
    exact ih H h₁ (by omega)
end Outer

end PL01.Family.Coin.Fixed.Core.Star.Play
