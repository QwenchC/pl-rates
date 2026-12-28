import Papers.WakeTime
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : ι → E} {Z : E} {P : ℝ → E}

variable {T : ℝ} {H : Vec ι} {X : ℝ → E}
variable {N : Grid ι}

lemma Segment.mono (D : Segment M δ I A h τ) (K : Trial G N δ T H X τ)
    (hc : 0≤c) (hz : ‖Z‖^2≤2*c*(1/speed M)) :
    MonotoneOn (fun t => score G N δ T H τ X Z c (fly M δ I A t)) (Set.Icc 0 h) := by
  intro a ha b hb he
  simpa only [sub_zero] using D.progress K hc hz (F:=fun _ => 0) (g:=fun _ => 0)
    (fun x _ => hasDerivAt_const x _) (fun _ ht => D.rate_nn K ht) ha hb he

lemma Route.nonneg (R : Route M δ I A) (K : Trial G N δ T H X τ)
    (hp : ∀ i,0≤coef M Finset.univ i) (ht : A.t≤τ) :
    0≤ score G N δ T H τ X 0 0 A := by
  induction R with
  | start hr hm =>
    have hx := K.nn (A:=launch M) (one_div_pos.mpr (sqrt_pos.mpr hm)).le ht
    have he : 0≤dotV (theta (launch M)) (slack G δ T H τ (X ((launch M).t/τ)) (launch M)) :=
      sum_nonneg fun i _ => mul_nonneg (by rw [launch_theta hm];exact hp i) (hx i)
    unfold score loss
    simpa [launch,charge,total] using he
  | @step I J A h prev sub len L ih =>
    have D : Segment M δ J A h τ := ⟨⟨_,prev,sub⟩,L,len,ht⟩
    have e := D.mono K (Z:=0) (c:=0) le_rfl (by simp)
      (Set.left_mem_Icc.mpr len) (Set.right_mem_Icc.mpr len) len
    simp only [fly_zero] at e
    exact (ih ((L.forward K.scale (Set.right_mem_Icc.mpr len)).trans ht)).trans e

def invoice (N : Grid ι) (δ T : ℝ) (H : Vec ι) (A : Jet ι) :=
  δ*dotV (theta A) H+charge N A/2-(T^2/2)/A.t*total A.first

omit [DecidableEq ι] in
lemma Trial.end_score (K : Trial G N δ T H X A.t) :
    score G N δ T H A.t X 0 0 A=invoice N δ T H A := by
  have ht := K.time
  have hd := K.scale
  have e : slack G δ T H A.t 0 A=fun i => δ*H i := by
    funext i
    simp only [slack,div_self ht.ne',one_pow,sub_self,mul_zero,inner_zero_right,add_zero,sub_zero]
    field_simp
  have d : dotV (theta A) (fun i => δ*H i)=δ*dotV (theta A) H := by
    rw [dotV,dotV,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [score,div_self ht.ne',K.test.stop,loss,e,d,inner_zero_left,zero_div,add_zero,zero_mul,invoice]
  field_simp
  ring

theorem Route.weak_dual (R : Route M δ I A) (K : Trial G N δ T H X A.t)
    (hp : ∀ i,0≤coef M Finset.univ i) : 0≤ invoice N δ T H A := by
  rw [←K.end_score]
  exact R.nonneg K hp le_rfl

end PL01.Family.Coin.Fixed.Core.Saddle
