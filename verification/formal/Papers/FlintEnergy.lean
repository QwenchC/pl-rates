import Papers.FlintSample
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
variable {K₀ : Couple N p.val} {T : Tail K₀}
universe u₁
open Interp
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {Z : E}

lemma book_eq (K : Couple N k) (δ L : ℝ) (F : Smooth E) (X : E → ℝ → E)
    (D : Mat N) (Z : E) (A : Jet (Ix N)) (hd : 0<δ) :
    book K δ F X D (δ • Z) L A=book K δ F X D 0 0 A+
      ⟪Z,readX K δ F X D A⟫+δ*⟪Z,evalVec (vectors F D) A.path⟫+L*A.len := by
  simp only [book,Saddle.score,Saddle.loss,real_inner_smul_left,inner_zero_left,zero_div,
    zero_mul,add_zero,readX,mul_div_cancel_left₀ _ hd.ne']

omit [CompleteSpace E] in
lemma vec_sub (G : Ix N → E) (U V : Row N) :
    evalVec G (U-V)=evalVec G U-evalVec G V := by
  simp only [evalVec,Pi.sub_apply,sub_smul,sum_sub_distrib]

namespace Play
variable (S : Play T q δ L F X)
include S

lemma stopX (D : Mat N) : readX K₀ δ F X D (K₀.row δ)=0 := by
  rw [readX,div_self S.data.row_pos.ne']
  exact (S.trial D).test.stop

lemma len_nn (hx : x∈Set.Icc (0:ℝ) (T.span δ)) : 0≤(T.atStep δ x).len := by
  have R := S.data.arc.part hx
  have h := R.speed_le S.data.dt
  rw [R.time] at h
  exact nonneg_of_mul_nonneg_right (show 0≤δ*(fly (K₀.mat δ) δ (group N p.val) (T.start δ) x).len by linarith only [h]) S.data.dt

lemma displacement (D : Mat N) (Z : E) (hx : x∈Set.Icc (0:ℝ) (T.span δ)) :
    ⟪Z,readX K₀ δ F X D (T.atStep δ x)⟫-δ*⟪Z,evalVec (vectors F D) (T.leg δ x)⟫ ≤
      L*space K₀ δ F D+δ^2*L^2*‖Z‖^2 := by
  have hs := S.data.speed
  have ht : 0<Saddle.speed (K₀.mat δ) :=
    one_div_pos.mpr (sqrt_pos.mpr S.data.pt.price.arc.choose_spec.mass_pos)
  have hδ := S.data.dt
  let c := δ^2*L*‖Z‖^2
  have hL := S.data.lp
  have hc : 0≤c := by unfold c;positivity
  have he : ‖δ • Z‖^2≤2*c*(1/Saddle.speed (K₀.mat δ)) := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_one_div,le_div_iff₀ ht]
    unfold c
    exact (mul_le_mul_of_nonneg_left (show Saddle.speed (K₀.mat δ)≤2*L by linarith only [hs,hL])
      (mul_nonneg (sq_nonneg δ) (sq_nonneg _))).trans_eq (by ring)
  have h := S.data.arc.mono (S.trial D) hc he hx (Set.right_mem_Icc.mpr S.data.h.le) hx.2
  change book K₀ δ F X D (δ • Z) c (T.atStep δ x)≤
    book K₀ δ F X D (δ • Z) c (T.atStep δ (T.span δ)) at h
  rw [←S.data.stop,book_eq _ _ _ _ _ _ _ _ hδ,book_eq _ _ _ _ _ _ _ _ hδ,
    S.stopX,inner_zero_right] at h
  rw [Tail.leg,vec_sub,inner_sub_right]
  have h₁ : c*(K₀.row δ).len≤δ^2*L^2*‖Z‖^2 :=
    (mul_le_mul_of_nonneg_left S.data.length hc).trans_eq (by unfold c;ring)
  linarith only [h,h₁,mul_nonneg hc (S.len_nn hx),S.step_cost D hx,S.total_cost D]
end Play

end PL01.Family.Coin.Fixed.Core.Star.Fair
