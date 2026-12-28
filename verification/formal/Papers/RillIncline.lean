import Papers.RillTilt
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

def root := ofSeq fun i => √(D.s i)
lemma root_sq : D.root^2=D.S := lift_eq (u:=fun i => √(D.s i)^2) (v:=D.s)
  (fun i => sq_sqrt (D.sp i).le)
lemma rootP : 0<D.root := ofSeq_lt_ofSeq.mpr (Eventually.of_forall fun i => sqrt_pos.mpr (D.sp i))
lemma rootN : Near D.root 0 :=
  Near.of_sq (by rw [D.root_sq,zero_pow (by decide : 2≠0)];exact D.Sn) D.rootP.le le_rfl

def delta : D.Vector := fun i => (√(D.s i)*a) • (D.R i).gen
def ext := D.xb+D.delta
def P := D.slope D.ext-D.B
def V := D.spot (D.site (bend 0))-D.spot D.xb-D.delta

lemma delta_dot (Z : D.Vector) : D.delta ⬝ Z=D.root*a*D.gen ⬝ Z :=
  vec_seq (k:=fun i => √(D.s i)*a) D.gen Z
lemma delta_lim : Lim (len D.delta) := by
  apply Lim.from_dot
  rw [D.delta_dot,dot_sym D.gen,D.delta_dot]
  have h := D.rootN.lim.mul (const a).lim
  exact h.mul (h.mul (D.genLim.dot D.genLim))
lemma V_lim : Lim (len D.V) := by
  have hr : D.spot (D.site (bend 0))=D.back (bend 0)+D.A := by rw [←D.diff,sub_add_cancel]
  rw [V,hr,D.spot_b,D.xb_eq]
  have hw : Lim (len (W • D.gen)) := by
    apply Lim.from_dot
    rw [smul_left,smul_right]
    exact (const W).lim.mul ((const W).lim.mul (D.genLim.dot D.genLim))
  exact (((D.backLim _).plus_vec D.first).minus_vec (hw.plus_vec D.middle)).minus_vec D.delta_lim

lemma gapP : D.spot D.ext-D.spot D.xb=D.delta+D.P := by
  rw [spot,D.spot_b,P,ext]
  abel

lemma P_bound : len D.P^2≤ -(D.delta ⬝ D.P) := by
  have h := D.fee_change D.ext D.ext D.xb
  rw [D.fee_self,D.slope_b,←show D.P=D.slope D.ext-D.B from rfl,
    D.gapP,add_dot,dot_sq,dot_sym D.P D.delta] at h
  linarith only [h,D.fee_nn D.ext D.xb,D.fee_nn D.xb D.ext]

lemma P_small : Lim (len D.P) := by
  rcases (len_nn D.P).eq_or_lt with h|h
  · rw [←h];exact zero.lim
  apply D.delta_lim.of_nn (len_nn _)
  apply le_of_mul_le_mul_right _ h
  rw [←sq]
  exact D.P_bound.trans ((neg_le_abs _).trans (dot_le _ _))

lemma P_C :
    D.C ⬝ D.P≤(1/2+(W:ℝ*))*len D.P^2+(budget referenceCost:ℝ*)*D.rad^2 := by
  apply lift_le (u:=fun i => ⟪D.C i,D.P i⟫)
    (v:=fun i => (1/2+W)*‖D.P i‖^2+budget referenceCost*(D.R i).r^2)
  intro i
  have hs := (D.upperS i).trans (D.ref i).ru
  exact Micro.extra (D.live i) (b:=√(D.s i)) ⟨sqrt_nonneg _,sqrt_le_one.mpr hs⟩
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
