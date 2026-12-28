import Papers.CairnReadings
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

lemma inv_a : 1/a=2*a := (div_eq_iff ap.ne').mpr (by linarith only [aa])
lemma plus_a : 1+1/a=W := by rw [inv_a,W]

def fare (D : Deck) (γ s q r : ℝ) :=
    ⟪extra q r,D.tail γ s-edge γ s⟫-(q^2+s^2*‖extra q r‖^2)/2
def angle (D : Deck) (γ s q r : ℝ) :=
    ⟪barrier γ s q r-D.tail γ s,D.spike γ s-D.tail γ s⟫
def partialFee (D : Deck) (γ s q r : ℝ) (i : D.Id) :=
    q*D.alt i+⟪barrier γ s q r-D.tail γ s,push (D.pay i) (D.rel i)⟫
def cut (D : Deck) (γ s q r : ℝ) (i : D.Id) :=
    ⟪barrier γ s q r-D.tail γ s,D.plane γ s i-D.tail γ s⟫

lemma fare_zero (D : Deck) (γ q r : ℝ) : D.fare γ 0 q r=W*r := by
  rw [fare,D.tail_base,edge_base,inner_sub_right,extra,dot_quad,dot_quad]
  have h : 1+1/a=W := plus_a
  have he := ap
  have hx := xp
  have hy := yp
  have hw := wp
  have : (1+1/a)*bill q r-q^2/2=W*r := by
    rw [h,bill,mul_add,show W*(q^2/(2*W))=q^2/2 by field_simp];ring
  rw [←this]
  field_simp
  ring

lemma angle_zero (D : Deck) (γ q r : ℝ) : D.angle γ 0 q r=M := by
  rw [angle,zero_barrier,D.spike_base,D.tail_base,inner_sub_left,
    inner_sub_right,inner_sub_right,dot_quad,dot_quad,dot_quad,dot_quad]
  linarith only [Micro.y₂]

lemma cut_formula (D : Deck) (γ s q r : ℝ) (i : D.Id) :
    D.cut γ s q r i=(1-D.split s i)*D.angle γ s q r+s^2*D.partialFee γ s q r i := by
  rw [cut,plane,inner_sub_right,inner_add_right,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,diff,inner_sub_right,
    angle,inner_sub_right,partialFee]
  rw [inner_sub_left _ _ e₃,out_e,show ⟪D.tail γ s,e₃⟫=0 from quad_e₃ _ _ _ _]
  ring

lemma last_cut (D : Deck) (γ s q r : ℝ) : D.cut γ s q r D.last=0 := by
  rw [cut,D.last_plane,sub_self,inner_zero_right]

lemma barrier_fee (D : Deck) (γ s q r : ℝ) :
    let C := edge γ s
    let C' := barrier γ s q r
    let B := D.tail γ s
    ⟪C'-C,B-C⟫-‖C'-C‖^2/2=s^2*D.fare γ s q r := by
  dsimp only [barrier]
  rw [add_assoc,add_sub_cancel_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs,norm_e₃,real_inner_smul_left,real_inner_smul_right,
    inner_sub_right,fare]
  rw [show ⟪e₃,D.tail γ s⟫=0 from e₃_quad _ _ _ _,show ⟪e₃,edge γ s⟫=0 from e₃_quad _ _ _ _,
    show ⟪e₃,extra q r⟫=0 from e₃_quad _ _ _ _]
  ring

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
