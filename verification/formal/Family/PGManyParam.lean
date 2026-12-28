import Family.FirstBand
/-! Dimensionless coefficients for the two-minimizer PG certificate. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]


namespace Many

/-- The variables z and N come from the one-sided angular transfer.
The step k=γL is at least two. -/
structure Chart where
  k : ℝ
  ω : ℝ
  z : ℝ
  N : ℝ
  e : ℝ
  hk : 2 ≤ k
  hw : 0 < ω
  hw' : ω < k
  hz : 0 < z
  hz' : z < 1
  hn : 0 < N
  hn' : N < 1
  he : 0 < e
  he' : e < 1
  root : (1/(k-1)+z)*(1+1/(k-1)-N)=(k-ω)*(k+ω+(1-z)+z*N)

namespace Chart
variable (B : Chart)

def d := 1/(B.k-1)
def D := 1+B.d
def m := 1-B.z
def J := B.d+B.z
def τ := B.k-B.ω
def c := B.J+B.z*B.τ
def P := B.m*(B.D+B.τ)+B.N*B.c
def i := 1-B.e
def T := B.J*B.d-B.τ+B.c*B.e
def ν := B.k-(B.k^2-B.D^2)/(B.D*B.ω)
def ρ := ((B.ν-1)*B.J-B.z*B.τ)/B.m
def α := B.c/B.m

lemma kp : 0 < B.k := by linarith [B.hk]
lemma dp : 0 < B.d := one_div_pos.mpr (by linarith [B.hk])
lemma Dp : 0 < B.D := by unfold D;linarith [B.dp]
lemma mp : 0 < B.m := sub_pos.mpr B.hz'
lemma jp : 0 < B.J := add_pos B.dp B.hz
lemma tp : 0 < B.τ := sub_pos.mpr B.hw'
lemma cp : 0 < B.c := add_pos B.jp (mul_pos B.hz B.tp)
lemma pp : 0 < B.P := add_pos (mul_pos B.mp (add_pos B.Dp B.tp)) (mul_pos B.hn B.cp)
lemma ap : 0 < B.α := div_pos B.cp B.mp

lemma inv : (B.k-1)*B.d=1 := mul_one_div_cancel (by linarith [B.hk])
lemma dk : B.d*B.k=B.D := by unfold D;linarith only [B.inv]
lemma Dk : (B.k-1)*B.D=B.k := by unfold D;linarith only [B.inv]
lemma dle : B.d ≤ 1 := by
  rw [d,div_le_iff₀ (show 0 < B.k-1 by linarith [B.hk])]
  linarith [B.hk]
lemma le : B.D ≤ B.k := by unfold D;linarith [B.dle,B.hk]
lemma je : B.J+B.m=B.D := by unfold J m D;ring
lemma ge : B.z*B.D < B.J := by
  unfold D J
  nlinarith only [mul_pos B.dp (sub_pos.mpr B.hz')]
lemma equation : B.J*(B.D-B.N)=B.τ*(B.k+B.ω+B.m+B.z*B.N) := B.root

lemma w : B.ω^2=B.k^2-B.D^2+B.P := by
  have hh := B.equation
  unfold τ at hh
  unfold P c τ
  linarith only [hh,congrArg (fun t => B.D*t) B.je]

lemma bound : B.τ < B.d*B.J := by
  apply lt_of_mul_lt_mul_right _ B.kp.le
  rw [mul_right_comm B.d, B.dk]
  linarith only [B.equation,mul_pos B.jp B.hn,
    mul_pos B.tp (add_pos (add_pos B.hw B.mp) (mul_pos B.hz B.hn))]

lemma Tp : 0 < B.T := add_pos (by rw [mul_comm];exact sub_pos.mpr B.bound) (mul_pos B.cp B.he)

lemma nmain : (B.k-B.ν)*(B.D*B.ω)=B.k^2-B.D^2 := by
  rw [ν,sub_sub_cancel,div_mul_cancel₀ _ (mul_pos B.Dp B.hw).ne']

lemma nweight : B.D*(B.ν-1)=B.τ+B.P/B.ω := by
  have := B.hw
  apply mul_right_cancel₀ this.ne'
  rw [add_mul,div_mul_cancel₀ _ this.ne']
  unfold τ
  linarith only [B.nmain,B.w,congrArg (fun t => t*B.ω) B.Dk]

lemma nbig : B.τ < B.D*(B.ν-1) := by
  rw [B.nweight]
  exact lt_add_of_pos_right _ (div_pos B.pp B.hw)

lemma np : 1 < B.ν :=
  sub_pos.mp (pos_of_mul_pos_right (B.tp.trans B.nbig) B.Dp.le)

lemma ns : B.ν ≤ B.D := by
  apply le_of_mul_le_mul_right _ (mul_pos B.Dp B.hw)
  have e : B.k^2-B.D^2=(B.k-B.D)*(B.D*B.k) := by
    have eq : B.D*B.k=B.k+B.D := by linarith only [B.Dk]
    rw [eq]
    ring
  have hh := mul_le_mul_of_nonneg_left B.hw'.le
    (mul_nonneg (sub_nonneg.mpr B.le) B.Dp.le)
  linarith only [e,B.nmain,hh]

lemma rp : 0 < B.ρ := by
  refine div_pos (sub_pos.mpr ?_) B.mp
  linarith only [mul_lt_mul_of_pos_left B.nbig B.hz,
    mul_lt_mul_of_pos_right B.ge (sub_pos.mpr B.np)]

lemma norm_gap : B.k^2-2*(B.k-1)*B.D-(B.ν-B.k)^2=
    (B.k^2-B.D^2)*B.P/(B.D^2*B.ω^2) := by
  have h0 := B.Dp
  have h1 := B.hw
  rw [eq_div_iff (by positivity)]
  have e : (B.k^2-2*(B.k-1)*B.D)*B.D^2=B.k^2-B.D^2 := by
    rw [mul_assoc 2,B.Dk]
    have e1 : B.k*B.D=B.k+B.D := by linarith only [B.Dk]
    linarith only [congrArg (fun x => x^2) e1,congrArg (fun x => x*B.D) e1]
  linarith only [congrArg (fun x => x^2) B.nmain,
    congrArg (fun x => x*B.ω^2) e,congrArg (fun x => (B.k^2-B.D^2)*x) B.w]

theorem psd : 0 ≤ B.k^2-2*(B.k-1)*B.D-(B.ν-B.k)^2 := by
  rw [B.norm_gap]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr
    (pow_le_pow_left₀ B.Dp.le B.le 2)) B.pp.le) (by positivity)

lemma counit : B.ρ*B.m=(B.ν-1)*B.J-B.z*B.τ :=
  div_mul_cancel₀ _ B.mp.ne'

theorem cost : 0 < B.α*B.e+B.ν+B.ρ-B.τ-B.D := by
  apply pos_of_mul_pos_right _ B.mp.le
  have h1 : B.m*B.d < B.P/B.ω := by
    rw [lt_div_iff₀ B.hw]
    have h3 := mul_lt_mul_of_pos_left B.hw' (mul_pos B.mp B.dp)
    unfold P
    linarith only [h3,mul_pos B.mp B.tp,mul_pos B.hn B.cp,congrArg (fun x => x*B.m) B.dk]
  have hc : B.α*B.m=B.c := div_mul_cancel₀ _ B.mp.ne'
  have h4 := B.counit
  have h5 := B.nweight
  have hm : B.m+B.z=1 := by unfold m;ring
  linarith only [h1,h4,h5,congrArg (fun x => x*B.e) hc,
    congrArg (fun x => x*B.τ) hm,congrArg (fun x => x*(B.ν-1)) B.je,
    congrArg (fun x => x*B.m) (show B.D=1+B.d from rfl),mul_pos B.cp B.he]

end Chart
end Many
#print axioms Many.Chart.psd
#print axioms Many.Chart.cost
end PL01.Family.PG
