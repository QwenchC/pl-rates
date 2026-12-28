import Papers.FixedRun
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

variable {N : ℕ} {G H M T S : ℕ → E}

variable {o : ℕ}

variable {s : ℕ}
variable {d : ℝ}

def depth (N : ℕ) := cost N (copies N)
lemma depth_gt (N : ℕ) : 1 ≤ depth N := cost_pos _ _

lemma chi_range (hn : 2 ≤ N) : 0<chi N ∧ chi N ≤ 1 := by
  rw [←total hn]
  exact exp_pos _ _

lemma residual (hn : 2 ≤ N) (h : Grid δ r k) : √δ ≤ r^(chi N) ∧ r^(chi N) ≤ 1 := by
  have hu := chi_range hn
  exact ⟨h.even.trans (by simpa using Real.rpow_le_rpow_of_exponent_ge h.pos h.cap hu.2),
    Real.rpow_le_one h.pos.le h.cap hu.1.le⟩

namespace Scene
variable (m : Scene F N δ)
include m

theorem final_close (h : Grid δ r k) (run : Done F N k (schedule N)) :
    close F N 0 (N-1) ≤ depth N*r^(chi N) := by
  have hh := m.schedule_bound h (ordered m.hn) run
  rw [depth,←number m.hn,←total m.hn]
  rcases finished m.hn with h'|⟨he,hh'⟩
  · exact hh _ _ h'
  rw [he,simple]
  exact hh _ _ hh'

omit m in
lemma self_fee (F : Smooth E) (N i : ℕ) : fee F (loc F N i) (loc F N i)=0 := by
  simp [fee]

lemma on_diag (hi : 1 ≤ i) (hn : i<N) :
    |‖gp F N i‖^2-2*weight N| ≤ diag N*√δ := by
  have hh := m.diagonal hn.le
  rwa [interior hi hn,one_mul] at hh
lemma before_axis (hj : j < i) (hi : i ≤ N) :
    |⟪gp F N j,partialSum F N i⟫-2*weight N| ≤ (loose N+diag N)*√δ := by
  have hh := m.other hj (by omega)
  have hu := m.diagonal (hj.le.trans hi)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,
    (abs_le.mp hu).1,(abs_le.mp hu).2]

end Scene

end Coin.Fixed
end PL01.Family
