import Family.Digits
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Search
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {L μ ν : ℝ} {f : E → ℝ} {g : E → E} {I : Set ℝ} {N : ℕ}

open PL01.Numeric Check
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

lemma origin (v : ℝ) : Family.F P 0 v=
    (arctan (v/(119/100))-9/10*arctan (v/(9/10)))/(19/100) := by
  rw [Family.F,ite_eq_right (by norm_num [P] : P.m≠0),angle,P_K,target,
    show P.m= -19/100 by rfl,show P.n=119/100 by norm_num [P,Param.n]]
  norm_num
  ring

lemma origin_range : 1.98227148122014<Family.root P 0 ∧ Family.root P 0<1.98227148122015 := by
  constructor
  · apply lt_root_of_F P le_rfl
    rw [origin]
    have h₁ := atan_upper (x:=1.98227148122014/(119/100)) (t:=16657743539665042016806722689075630252100840336134453781512605042016807) (i:=8935044831506944716105043613892363865429186968652879)
      (by decide +kernel) (by norm_num [val,scale])
    have h₂ := atan_lower (x:=1.98227148122014/(9/10)) (t:=22025238680223777777777777777777777777777777777777777777777777777777777) (i:=9927827590563272697814786200345790246463239268157409)
      (by decide +kernel) (by norm_num [val,scale])
    norm_num [val,scale] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  apply root_lt_of_F P le_rfl (by norm_num)
  rw [origin]
  have h₁ := atan_lower (x:=1.98227148122015/(119/100)) (t:=16657743539665126050420168067226890756302521008403361344537815126050420) (i:=8935044831506964025064443316217920068863177859434355)
    (by decide +kernel) (by norm_num [val,scale])
  have h₂ := atan_upper (x:=1.98227148122015/(9/10)) (t:=22025238680223888888888888888888888888888888888888888888888888888888889) (i:=9927827590563289168792696637346477891679036408846658)
    (by decide +kernel) (by norm_num [val,scale])
  norm_num [val,scale] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

lemma phase_low :
    1+critical P 0∈Ioo (1.232539295:ℝ) 1.232539305 := by
  have hr := origin_range
  have hc := critK_pos P 0
  have hk := critK_sq P 0
  rw [rho,ratio_sq,den,P_b,show P.n=119/100 by norm_num [P,Param.n]] at hk
  have hu := critical_eq P 0
  rw [show P.m= -19/100 by rfl] at hu
  have h : (0.95581753205:ℝ)^2<critK P 0^2 ∧ critK P 0^2<0.95581753395^2 := by
    rw [hk];norm_num
    have hp : 0<Family.root P 0 := by linarith [hr.1]
    have hm := sq_lt_sq₀ (by norm_num : 0≤(1.98227148122014:ℝ)) hp.le |>.mpr hr.1
    have hn := sq_lt_sq₀ hp.le (by norm_num : 0≤(1.98227148122015:ℝ)) |>.mpr hr.2
    constructor <;> field_simp <;> linarith only [hm,hn]
  have hl := (sq_lt_sq₀ (by norm_num) hc.le).mp h.1
  have hh := (sq_lt_sq₀ hc.le (by norm_num)).mp h.2
  constructor <;> linarith only [hu,hl,hh]

lemma phase_high :
    1+Family.boundary P∈Ioo (1.398025665:ℝ) 1.398025675 := by
  have he := Family.boundary_eq P
  have h := Family.boundary_pos P
  rw [quadPoly,show B P=219/100 by norm_num [B,P,Param.n],
    show P.A=81/100 by norm_num [P,Param.A]] at he
  constructor <;> nlinarith only [h,he,sq_nonneg (Family.boundary P)]

end PL01.Family.Search
