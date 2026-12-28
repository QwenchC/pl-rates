import Papers.KeelCost
import Papers.KeelBudget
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

variable {U : Row N}

namespace Prefix
variable (K : Prefix R C M₀ W k l n Z G)
include K

lemma residual (a₀ : NextAxis C M₀ V e k l n) (U : Row N) (p : Ix N)
    (hx : query C.fn M₀ (n+1)-input R Z G n p U∈C.Pᗮ) :
    query C.fn M₀ (n+1)-input R Z G n p U∈(extended C.P e)ᗮ := by
  apply ortho_extend hx
  rw [inner_sub_left,a₀.fresh le_rfl,
    Oracle.Ill.Roof.polar (show input R Z G n p U∈C.P by rw [K.axes];exact input_mem _ _ _ _ _ _) a₀.perp,
    sub_self]

lemma high : High R C M₀ n := by
  constructor
  · rw [K.zero,recordAt]
    exact R.lower (Nat.zero_le _) K.age.le
  intro j hj
  rw [K.hit _ hj,recordAt]
  exact R.lower hj K.age.le

lemma pays (a₀ : NextAxis C M₀ V e k l n) (hn : n+1<N) (hp : p.val=n+1)
    (hs : Same Z Z' n) (hz : R.safe Z') (hZ : Z' p=U)
    (hu : U∈face p R.rad) (ha : 1≤a)
    (hx : query C.fn M₀ (n+1)-input R Z G n p (a • U)∈C.Pᗮ)
    (A : Addition (R:=R) C D₁ M₀ n G H Z' e) :
    R.ht (n+1)≤ (D₁.opt (query C.fn M₀ (n+1))).2 := by
  have hh : (spread H (n+1),plane R Z' H (n+1))∈D₁.H := by
    rw [A.walls];exact ⟨n+1,le_rfl,rfl⟩
  have hl : spread H (n+1)∈D₁.P := by rw [A.enter];exact old _ le_rfl
  apply D₁.high R.hd hh _ _ (R.charge hn.le)
  · rw [A.walls]
    rintro _ ⟨j,hj,rfl⟩
    change ⟪spread H j,spread H (n+1)⟫≤_
    rw [←real_inner_self_eq_norm_sq,← A.gram j hj _ le_rfl,← A.gram _ le_rfl _ le_rfl]
    rw [lift,lift,R.sym Z' (Fin.ofNat _ j)]
    exact R.diagonal hz _ _
  have ht := K.residual a₀ (a • U) p hx
  rw [←show D₁.P=extended C.P e from A.big.big] at ht
  have h₁ := (D₁.P.mem_orthogonal _).mp ht _ hl
  rw [inner_sub_right] at h₁
  have h₂ := resisting hp A.gram hZ A.old Z a
  have h₃ := mul_nonpos_of_nonneg_of_nonpos R.hd.le
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (R.good.clip p U hu))
  have he := new_input hp hs A.old R
  rw [hZ] at he
  rw [←he,realPoint,real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq] at h₂
  rw [plane]
  linarith only [h₁,h₂,h₃]
end Prefix

end PL01.Family.Coin.Fixed.Core.Star.Play
