import Family.HingeAxes
/-! Changing local frames and subtracting their affine supporting functions. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Choice

variable (κ : Param) (D : Axes E) {i j : ℕ} {u : E × ℝ}

local notation "C" => (zig κ)
local notation "r" => (rho κ (starZ κ))
local notation "Sg" => (Pattern.chain (zig κ) D)

lemma exchange (i : ℕ) (v : E) :
    X κ D (i+1) v=Y κ D i v+κ.d*mag κ i ∧
    Y κ D (i+1) v=X κ D i v+mag κ (i+1) := by
  have he : v-(C).basePt D (i+1)=v-(C).basePt D i-((C).basePt D (i+1)-(C).basePt D i) := by abel
  simp only [X,Y,horSucc,verSucc,he,jump,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,verN,horN,hv,real_inner_comm (hor κ D i) (ver κ D i)]
  constructor <;> ring

lemma onArc (hu : u ∈ (Sg).block i) :
    ∃ t ∈ Icc (0:ℝ) ((C).time (r^i)),
      u=((C).basePt D i+(C).Z ((C).basis D i) (r^i) t,r^i-κ.a*t) := by
  let P := (C).arc ((C).basis D i) ((C).basePt D i) (pow_pos (C).rpos i)
  suffices h : u ∈ P.graph by
    obtain ⟨t,ht,h⟩ := h
    exact ⟨t,ht,h.symm⟩
  rcases hu with h|h
  · exact h
  obtain ⟨t,ht,rfl⟩ := h
  change t ∈ Icc (0:ℝ) ((0:ℝ)*r^i) at ht
  rw [zero_mul,Icc_self,mem_singleton_iff] at ht
  subst t
  rw [← ((C).seg D i).join]
  exact P.right

lemma samePlane (hu : u ∈ (Sg).block i) : gain κ D i u=0 := by
  obtain ⟨t,ht,rfl⟩ := onArc κ D hu
  change 2*(PL01.Family.score κ (supportSlope κ ((C).basePt D i) ((C).g ((C).basis D i) (r^i))) _-
    PL01.Family.score κ (supportSlope κ ((C).basePt D i) ((C).g ((C).basis D i) (r^i))) ((C).basePt D i,r^i))=0
  rw [score_diff κ.ha]
  linarith only [(C).edge ((C).basis D i) (pow_pos (C).rpos i) ht]

lemma onChart (hu : u ∈ (Sg).block i) :
    ∃ t ∈ Icc (0:ℝ) ((C).time (r^i)),
      X κ D i u.1= -υ κ ((C).basis D i) (r^i) t ∧
      Y κ D i u.1= -ξ κ ((C).basis D i) (r^i) t := by
  obtain ⟨t,ht,rfl⟩ := onArc κ D hu
  refine ⟨t,ht,?_⟩
  simp only [X,Y,add_sub_cancel_left,hor,ver,inner_neg_right,ξ,υ,Pattern.X,neg_neg,and_self]

lemma slopeChange (i : ℕ) :
    (Sg).q i-(Sg).q (i+1)=
      (k κ κ.d*mag κ i) • (hor κ D (i+1)-starZ κ • ver κ D (i+1)) := by
  have h := jump κ D i
  have h0 : (C).basePt D (i+1) = _ := eq_add_of_sub_eq h
  have h1 : κ.n*mag κ (i+1)= k κ κ.d*mag κ i*starZ κ := by
    rw [magSucc,mul_right_comm (k κ κ.d),tight_slope,mul_assoc]
  change supportSlope κ ((C).basePt D i) ((C).gradAt D i)-
    supportSlope κ ((C).basePt D (i+1)) ((C).gradAt D (i+1))=_
  rw [supportSlope,supportSlope,grad,grad,verSucc,horSucc,h0,smul_sub,smul_smul,← h1]
  unfold k Param.n
  module

lemma gainChange (i : ℕ) (u : E × ℝ) :
    gain κ D (i+1) u=gain κ D i u+2*(k κ κ.d*mag κ i)*
      (X κ D (i+1) u.1-starZ κ*Y κ D (i+1) u.1) := by
  have he : 2*⟪(Sg).q i-(Sg).q (i+1),u.1-((Sg).data (i+1)).1⟫=
      2*(k κ κ.d*mag κ i)*(X κ D (i+1) u.1-starZ κ*Y κ D (i+1) u.1) := by
    rw [slopeChange,real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_comm,
      real_inner_comm _ (ver κ D (i+1)),← mul_assoc]
    rfl
  rw [← he]
  have h := samePlane κ D ((Sg).right i)
  simp only [gain,PL01.Family.score,inner_sub_left,inner_sub_right] at h ⊢
  linarith only [h]

lemma scalePos (i : ℕ) : 0 < k κ κ.d*mag κ i := by
  have hz := (star_spec κ).1
  have hr := rho_pos κ (starZ κ)
  have hk : 0 < k κ κ.d := pos_of_mul_pos_left
    ((tight_slope κ).symm ▸ mul_pos κ.npos hr : 0 < k κ κ.d*starZ κ) hz.le
  exact mul_pos hk (magPos κ i)

lemma arcLengths (hu : u ∈ (Sg).block i) :
    X κ D i u.1 ≤ 0 ∧ Y κ D i u.1 ≤ 0 ∧ 0 ≤ Y κ D (i+1) u.1 := by
  obtain ⟨t,ht,hx,hy⟩ := onChart κ D hu
  let F := (C).basis D i
  have hw := pow_pos (C).rpos i
  have h0 := left_mem_Icc.mpr ((C).time_pos hw).le
  have h1 := right_mem_Icc.mpr ((C).time_pos hw).le
  have hf := (fromLeft κ F hw).xmono.monotoneOn h0 ht ht.1
  have hg := (fromRight κ F hw).xmono.monotoneOn h0 ht ht.1
  have hg' := (fromRight κ F hw).xmono.monotoneOn ht h1 ht.2
  dsimp only [fromLeft,fromRight] at hf hg hg'
  rw [(origin κ F hw).1] at hf
  rw [(origin κ F hw).2] at hg
  rw [(dest κ F hw).2] at hg'
  rw [(exchange κ D i u.1).2,hx,hy,magSucc]
  exact ⟨neg_nonpos.mpr hg,neg_nonpos.mpr hf,by rw [neg_add_eq_sub];exact sub_nonneg.mpr hg'⟩

lemma heightOrder {k' : ℕ} (h : i ≤ j) (h' : j ≤ k') (hu : u ∈ (Sg).block k') :
    gain κ D j u ≤ gain κ D i u := by
  have al : Aligned κ ((C).sector D) ((Sg).data j) u :=
    Aligned.trans κ.ha ((Sg).span h') ((Sg).around hu).1
  have h1 := score_swap (κ:=κ) (al.2 _ ((Sg).forward_le h))
  have h2 := (Sg).ahead_vertex h
  unfold gain
  linarith only [h1,h2]

lemma pastScore (hu : u ∈ (Sg).block i) :
    κ.seqB*(Y κ D (i+1) u.1)^2 ≤ gain κ D (i+1) u ∧
    (0 < Y κ D (i+1) u.1 → starZ κ*Y κ D (i+1) u.1 < X κ D (i+1) u.1) := by
  obtain ⟨t,ht,hx,hy⟩ := onChart κ D hu
  have hw := pow_pos (C).rpos i
  have hb : curv κ (r^i)*(Y κ D (i+1) u.1)^2 ≤ 2*(X κ D (i+1) u.1-starZ κ*Y κ D (i+1) u.1) := by
    rw [(exchange κ D i u.1).1,(exchange κ D i u.1).2,hx,hy,magSucc,mag,neg_add_eq_sub,neg_add_eq_sub]
    exact bBend κ ((C).basis D i) hw ht
  constructor
  · rw [gainChange,samePlane κ D hu,← B_alt κ hw]
    unfold mag
    have hp := mul_le_mul_of_nonneg_left hb (scalePos κ i).le
    unfold mag at hp
    linarith only [hp]
  · intro h
    linarith only [hb,mul_pos (curv_pos κ hw) (sq_pos_of_pos h)]

#print axioms pastScore
end Choice
end PL01.Family
