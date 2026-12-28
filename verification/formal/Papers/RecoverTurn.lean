import Papers.ArcSlopes
/-! The horizontal coordinate of the recovered graph is the sine, not the tangent. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}
namespace Rates
variable {κ : Param} {d e c b t w a z r m : ℝ} {n : ℕ}

variable {F : ℝ → ℝ}

def input (κ : Param) (d c : ℝ) := (1+κ.m*d)*√(1-c^2)/κ.K
def seen (κ : Param) (d c x : ℝ) :=
  if κ.m=0 then x/√(1-x^2)*(1-2*κ.a*d) else c

def sample (κ : Param) (F : ℝ → ℝ) (x y : ℝ) :=
  ∃ d c, Support κ F d c ∧ x=input κ d c ∧ y=seen κ d c x

lemma sin_at (κ : Param) (t : ℝ) : sin (arctan (t/κ.K))=ratio κ 0 t*t/κ.K := by
  have hp := κ.Kpos
  have hq := radius_pos κ t
  have he : radius κ 0=κ.K := by simp [radius,Param.K]
  have hd : √(1+(t/κ.K)^2)=radius κ t/κ.K := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (div_pos hq hp).le).mp
    rw [sq_sqrt (by positivity),div_pow,div_pow,radius_sq,← κ.Ksq];field_simp
  rw [sin_arctan,hd,ratio,he];field_simp

lemma point (ht : t∈Ioo 0 (root κ 0)) :
    input κ (lowD κ t) (cos (angle κ 0 t))=sin (arctan (t/κ.K)) := by
  have he := low_sin κ ht.1 ht.2.le
  rw [input,lowK_start κ ht.1,← sin_sq,Real.sqrt_sq he.le,
    lowK_eq κ ht.1,div_mul_cancel₀ _ he.ne',sin_at]

lemma flat_seen (h : κ.m=0) (ht : 0<t) (c : ℝ) :
    seen κ (lowD κ t) c (sin (arctan (t/κ.K)))=arctan (t/κ.K) := by
  have hp := κ.ha
  have he : √(1-sin (arctan t)^2)=cos (arctan t) := by
    rw [show 1-sin (arctan t)^2=cos (arctan t)^2 by linarith [sin_sq_add_cos_sq (arctan t)],
      Real.sqrt_sq (cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩).le]
  rw [seen,ite_eq_left h,(Param.zero_m h).2,div_one,he,← tan_eq_sin_div_cos,tan_arctan,
    lowD_convex h ht];field_simp;ring

def targetY (κ : Param) (x : ℝ) := if κ.m=0 then x else cos (κ.K*x)

lemma read (h : Short κ F) (ht : t∈Ioo 0 (root κ 0)) :
    sample κ F (sin (arctan (t/κ.K))) (targetY κ (arctan (t/κ.K))) := by
  refine ⟨_,_,contact h ht,(point ht).symm,?_⟩
  by_cases hm : κ.m=0
  · rw [flat_seen hm ht.1,targetY,ite_eq_left hm]
  simp [targetY,hm,seen,angle]

lemma trace (h : Short κ F) (hw : w∈Ioo 0 (π/2)) (hs : sample κ F (sin w) y) : targetY κ w=y := by
  obtain ⟨d,c,H,hx,rfl⟩ := hs
  obtain ⟨t,ht,rfl⟩ := lift_low H.1
  rw [contact_only h ht H] at hx ⊢
  rw [point ht] at hx
  have he : w=arctan (t/κ.K) := strictMonoOn_sin.injOn
    ⟨by linarith [hw.1,pi_pos],hw.2.le⟩ ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩ hx
  rw [he]
  by_cases hm : κ.m=0
  · rw [flat_seen hm ht.1,targetY,ite_eq_left hm]
  simp [targetY,hm,seen,angle]

end Rates

end PL01.Family.RealSigns
