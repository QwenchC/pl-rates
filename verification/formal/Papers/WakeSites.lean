import Papers.WakeRow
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

open Interp
variable {s₀ : Site E} {D : ι → Site E}

def rowGaps (δ : ℝ) (s : Site E) (D : ι → Site E) : Vec ι :=
  fun i => (s.rest-(D i).test 0 s.y)/δ^2
def dur (s : Site E) := √(2*s.rest)

structure RowPath (δ : ℝ) (s : Site E) (D : ι → Site E) (P : ℝ → E) : Prop where
  nn : 0≤ s.rest
  tip : P 1=s.y
  lip : ∀ u∈Set.Icc (0:ℝ) 1, ∀ v∈Set.Icc (0:ℝ) 1,
    ‖P u-P v‖≤|u-v| *s.radius (δ^2)
  paid : ∀ u∈Set.Icc (0:ℝ) 1,∀ i,(D i).test 0 (P u)≤u^2*s.rest

omit [Fintype ι] [DecidableEq ι] in section

omit [InnerProductSpace ℝ E] in
lemma dur_sq (h : 0≤ s₀.rest) : dur s₀^2/2=s₀.rest := by
  rw [dur,sq_sqrt (by positivity)]
  ring

omit [InnerProductSpace ℝ E] in
lemma radius_eq (h : 0≤ s₀.rest) (hd : 0<δ) :
    s₀.radius (δ^2)=dur s₀/δ := by
  rw [Site.radius,sqrt_div (by positivity),sqrt_sq hd.le,dur]

lemma wall_eq (hd : 0<δ) (hG : ∀ i,(D i).g=(-δ) • G i) (Y : E) (i : ι) :
    (D i).test 0 Y=s₀.rest-δ^2*rowGaps δ s₀ D i-⟪G i,δ • (Y-s₀.y)⟫ := by
  rw [rowGaps,mul_div_cancel₀ _ (pow_ne_zero 2 hd.ne'),Site.test,Site.test,hG]
  simp only [real_inner_smul_left,real_inner_smul_right,inner_sub_right]
  ring

lemma RowPath.to_test (K : RowPath δ s₀ D P) (hd : 0<δ)
    (hG : ∀ i,(D i).g=(-δ) • G i) :
    Test G δ (dur s₀) (rowGaps δ s₀ D) (fun t => δ • (P t-s₀.y)) := by
  constructor
  · rw [K.tip,sub_self,smul_zero]
  · intro u hu v hv
    rw [←smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    have h := K.lip u hu v hv
    rw [radius_eq K.nn hd,←mul_div_assoc,le_div_iff₀ hd] at h
    linarith only [h]
  intro u hu i
  have h := K.paid u hu i
  rw [wall_eq (s₀:=s₀) hd hG] at h
  rw [dur_sq K.nn]
  linarith only [h]

lemma Test.to_path (K : Test G δ (dur s₀) (rowGaps δ s₀ D) X)
    (hd : 0<δ) (hG : ∀ i,(D i).g=(-δ) • G i) (hn : 0≤ s₀.rest) :
    RowPath δ s₀ D (fun t => s₀.y+δ⁻¹ • X t) := by
  constructor
  · exact hn
  · simp [K.stop]
  · intro u hu v hv
    rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),
      radius_eq hn hd,inv_mul_eq_div,←mul_div_assoc,div_le_div_iff_of_pos_right hd,mul_comm]
    exact K.lip _ hu _ hv
  intro u hu i
  rw [wall_eq (s₀:=s₀) hd hG,add_sub_cancel_left,smul_inv_smul₀ hd.ne']
  have h := K.paid u hu i
  rw [dur_sq hn] at h
  linarith only [h]
end

end PL01.Family.Coin.Fixed.Core.Saddle
