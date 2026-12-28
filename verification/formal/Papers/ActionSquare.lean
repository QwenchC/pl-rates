import Papers.ActionValue
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

structure Rule (ℓ K l u : ℝ) (U V : State) (R : Weights) : Prop where
  bal : Local U V R
  gap : R.δ=1-ℓ
  ref : R.v=l/K
  wu : R.w=K*u
  speed : R.u=u
  di : V.I=K*l
  dj : (1-ℓ)*V.J=R.j
  dg : (1-ℓ)*V.G=R.g
  dt : (1-ℓ)*V.T=U.t*R.g
  lk : 0<l
  kp : 0<K

omit [CompleteSpace E] in
lemma gain (d g : E) (hl : 0<l) (hk : 0<K) :
    l*⟪d,g⟫ ≤ K*l*(‖g‖^2/2)+(l/K)*(‖d‖^2/2) := by
  have h := sq_nonneg ‖d-K • g‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hk] at h
  field_simp
  linarith only [h]

namespace Model
variable (B : Model E p ℓ β)
variable {P : E} {df c0 : ℝ} {U V : State} {R : Weights} {F : ℝ → State}

lemma edge_gain (L : Rule ℓ K l u U V R) (A : B.SplitEdge P df) (z : E) :
    B.valueD U V P df z+R.u*⟪U.slope z (Q B.sec z) P B.Y,z⟫+
    R.v*(‖U.slope z (Q B.sec z) P B.Y‖^2/2)≤
    K*l*p*B.F 0+R.w*load B.sec ℓ z := by
  have hh := (L.bal.reduce z (Q B.sec z) P B.Y (psi B.sec z)).symm ▸
    L.bal.square z (Q B.sec z) P B.Y
  have h1 := mul_nonneg L.bal.signs.1 (A.valid z)
  have h2 := mul_nonneg L.bal.signs.2.1 (B.inbound_nn z)
  have h3 := mul_nonneg L.bal.signs.2.2 (B.end_nn z)
  rw [debit,L.gap] at hh
  rw [outward] at h1
  rw [inbound] at h2
  rw [outward,inner_zero_right] at h3
  rw [valueD,base,L.di,load]
  linear_combination hh+h1+h2+h3 + ⟪P,B.Y⟫*L.dt - B.credit*L.dj - df*L.dg

theorem local_hamilton {W : ℝ → ℝ} (L : Rule ℓ (W t) l u (F t) V R)
    (A : B.SplitEdge P df) (h : Moves F t V) (c0 : ℝ) :
    B.Ham W (fun s => B.value (F s) P df c0) t l u := by
  intro z
  refine ⟨_,_,B.value_along h z,fun g => ?_⟩
  have h1 := B.edge_gain L A z
  rw [L.wu,L.speed,L.ref] at h1
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [h1,gain ((F t).slope z (Q B.sec z) P B.Y) g L.lk L.kp]
end Model
end PL01.Family.PG.Action
