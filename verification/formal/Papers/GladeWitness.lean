import Papers.GladePosition
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Ladder
variable {ι κ₀ : Type} [Fintype ι] [Fintype κ₀]
variable {f g ρ q v w u : ι → ℝ} {x y z c d b r s t e u₀' ℓ α m₁ : ℝ}

namespace Book
variable {J : Chart ι κ₀} {M : Book ι κ₀} {i j h k : ℚ}
  {p P : ι ⊕ κ₀ → ℝ} {σ : ι → ℝ}

def τ (j : ℚ) := (1+(j:ℝ))⁻¹
lemma pos (hj : 0<j) : 0<τ j :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (by exact_mod_cast hj.le))
lemma unit (hj : 0<j) : (1+(j:ℝ))*τ j=1 :=
  mul_inv_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one (by exact_mod_cast hj.le)).ne'
lemma one (hj : 0<j) : τ j≤1 := by
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by exact_mod_cast hj.le))

structure Witness (M : Book ι κ₀) (J : Chart ι κ₀) where
  ord : ℚ → ι ⊕ κ₀ → ℝ
  zero : ℚ → ι → ℝ
  E : ℚ → ℝ
  rate : ℚ → ℝ
  standard : ∀ j>0,Solves (M.ax (τ j)) M.R J.idx (τ j) j (ord j)
  prices : ∀ j>0,Dual J.idx (linear (M.ax (τ j)) M.R (τ j) (ord j)) j (ord j) (E j)
  actual : ∀ h : ℚ,0<h → Solves M.zcost M.rad M.time 1 (M.depth*h) (zero h)
  fees : ∀ h : ℚ,0<h → Dual M.time (linear M.zcost M.rad 1 (zero h)) (M.depth*h) (zero h) (rate h)

def setup (A : M.Sound J c) : Witness M J := by
  have ho (j : ℚ) (hj : 0<j) : ∃ p,∃ E,Solves (M.ax (τ j)) M.R J.idx (τ j) j p ∧
      Dual J.idx (linear (M.ax (τ j)) M.R (τ j) p) j p E := by
    have ht : J.idx J.B<(j:ℝ) := by rw [J.zero];exact_mod_cast hj
    obtain ⟨p,hp⟩ := attainable (M.ax (τ j)) M.R J.idx (τ j) j ht.le
    obtain ⟨E,hE⟩ := hp.dual ht
    exact ⟨p,E,hp,hE⟩
  have hz (h : ℚ) (hh : 0<h) : ∃ p,∃ t,Solves M.zcost M.rad M.time 1 (M.depth*h) p ∧
      Dual M.time (linear M.zcost M.rad 1 p) (M.depth*h) p t := by
    have ht : M.time J.far<M.depth*h := by rw [A.start];exact mul_pos A.dp (by exact_mod_cast hh)
    obtain ⟨p,hp⟩ := attainable M.zcost M.rad M.time 1 (M.depth*h) ht.le
    obtain ⟨t,h⟩ := hp.dual ht
    exact ⟨p,t,hp,h⟩
  choose! ord E h₁ h₂ using ho
  choose! zr rate h₃ h₄ using hz
  exact ⟨ord,zr,E,rate,h₁,h₂,h₃,h₄⟩

namespace Witness
variable (F : Witness M J)
def line (j : ℚ) : Row :=
  ⟨OracleGame.Ladder.avg (F.ord j) M.L,OracleGame.Ladder.avg (F.ord j) M.P+M.pad,OracleGame.Ladder.avg (F.ord j) M.R,F.E j⟩
def top (h : ℚ) := M.fee J-cost M.zcost M.rad 1 (F.zero h)
def turn (h : ℚ) : Turn := ⟨F.top h,M.depth*F.rate h,OracleGame.Ladder.avg (F.zero h) M.rad⟩
def plan (F : Witness M J) : Plan :=
  ⟨√M.depth,M.depth^2,M.fee J+2*M.pad,M.α+M.pad,M.U,M.x,F.line,F.turn⟩
end Witness
end Book

end PL01.Family.Coin.Noise.Compute
