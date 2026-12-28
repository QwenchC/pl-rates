import Papers.GladeWitness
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

namespace Witness
variable (F : Witness M J)

lemma unit_cost (b : ℝ) (p : ι ⊕ κ₀ → ℝ) :
    OracleGame.Ladder.avg p (linear (M.ax b) M.R b p)=OracleGame.Ladder.avg p M.L+b*OracleGame.Ladder.avg p M.P+b*OracleGame.Ladder.avg p M.R*OracleGame.Ladder.avg p M.R := by
  unfold linear ax
  rw [avg_add,avg_add,avg_scale,avg_scale]

lemma lower_row (hj : 0<j) (l : ι ⊕ κ₀) :
    (1+(j:ℝ))*(F.line j).l+OracleGame.Ladder.avg (F.ord j) M.P+(F.line j).r^2+
        (1+(j:ℝ))*j*F.E j ≤
    (1+(j:ℝ))*M.L l+M.P l+M.R l*(F.line j).r+(1+(j:ℝ))*J.idx l*F.E j := by
  have he := (F.prices j hj).line l
  rw [unit_cost,linear,ax] at he
  have hp : (0:ℝ)<j := by exact_mod_cast hj
  simp only [line]
  unfold τ at he
  field_simp at he
  linarith only [he]

lemma transport {δ : Type} [Fintype δ] {g : δ → ι ⊕ κ₀} {w : δ → ℝ}
    (hw : Prob w) (hj : 0<j) :
    (1+(j:ℝ))*(F.line j).l+OracleGame.Ladder.avg (F.ord j) M.P+(F.line j).r^2+
        (1+(j:ℝ))*j*F.E j ≤
    (1+(j:ℝ))*OracleGame.Ladder.avg w (fun i => M.L (g i))+OracleGame.Ladder.avg w (fun i => M.P (g i))+
      OracleGame.Ladder.avg w (fun i => M.R (g i))*(F.line j).r+
      (1+(j:ℝ))*OracleGame.Ladder.avg w (fun i => J.idx (g i))*F.E j := by
  have h := hw.ge (f:=fun i =>
    (1+(j:ℝ))*M.L (g i)+M.P (g i)+M.R (g i)*(F.line j).r+
    (1+(j:ℝ))*J.idx (g i)*F.E j) (fun i _ => F.lower_row hj _)
  rwa [avg_add,avg_add,avg_add,avg_scale,avg_right,avg_right,avg_scale] at h

lemma cross (hi : 0< i) (hj : 0<j) : Cross i j (F.line i) (F.line j) := by
  have h := F.standard _ hi
  have he := F.transport (g:=id) h.prob hj
  have hp := (F.prices j hj).nonneg
  have hv : (0:ℝ)<j := by exact_mod_cast hj
  have hh := mul_le_mul_of_nonneg_left h.bound (show 0≤(1+(j:ℝ))*F.E j by positivity)
  simp only [id_eq,line,Cross,Rat.cast_sub] at he ⊢
  linarith only [he,hh]

lemma value (h : M.Sound J c) (hj : 0<j) :
    Target c M.x (M.α+M.pad) j (F.line j) := by
  have hp : (0:ℝ)<j := by exact_mod_cast hj
  have hg := F.standard _ hj
  have hx : 1/τ j-1=j := by unfold τ;simp
  have hb := h.position (pos hj) (one hj) (by rwa [hx] : Solves (M.ax (τ j)) M.R J.idx
    (τ j) (1/τ j-1) (F.ord j))
  have he := h.ordinary (τ j) ⟨(pos hj).le,one hj⟩ (F.ord j) hg.prob hb
  have hr : 1-τ j=τ j*j := by linarith only [unit hj]
  have eq : √((τ j)^2*Y^2+(1-τ j)^2*X^2)=τ j*√(Y^2+(j:ℝ)^2*X^2) := by
    rw [hr,mul_pow,mul_assoc,←mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pos hj).le]
  rw [GoodAt,barrier,eq,hr] at he
  rw [Target,line]
  dsimp only
  apply le_of_mul_le_mul_left _ (pos hj)
  linarith only [he,congrArg (M.pad*·) (unit hj),mul_le_mul_of_nonneg_left hg.bound
    (mul_nonneg (pos hj).le h.α)]
end Witness
end Book

end PL01.Family.Coin.Noise.Compute
