import Papers.AcornSeven
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {P Q R : Seven ℝ} {f g h : ℝ → ℝ} {x t : ℝ}

def Along (f : ℝ → ℝ) (P : Seven ℝ) : Prop :=
  f 0=P.a0 ∧ (fun t => f t-P.eval t) =O[𝓝 (0:ℝ)] (fun t => t^7)
lemma vanish (f : ℝ → ℝ) (h : ∀ x,f x=0) : f =O[𝓝 (0:ℝ)] (fun t => t^7) := by
  apply IsBigO.of_bound 0
  exact Eventually.of_forall fun x => by rw [h,norm_zero,zero_mul]
lemma times_tail (P Q : Seven ℝ) :
    (fun t => P.eval t*Q.eval t-(P.times Q).eval t) =O[𝓝 (0:ℝ)] (fun t => t^7) := by
  let f := fun t : ℝ =>
    (P.a1*Q.a6+P.a2*Q.a5+P.a3*Q.a4+P.a4*Q.a3+P.a5*Q.a2+P.a6*Q.a1)+
    (P.a2*Q.a6+P.a3*Q.a5+P.a4*Q.a4+P.a5*Q.a3+P.a6*Q.a2)*t^1+
    (P.a3*Q.a6+P.a4*Q.a5+P.a5*Q.a4+P.a6*Q.a3)*t^2+
    (P.a4*Q.a6+P.a5*Q.a5+P.a6*Q.a4)*t^3+
    (P.a5*Q.a6+P.a6*Q.a5)*t^4+
    (P.a6*Q.a6)*t^5
  have hf : Continuous f := by unfold f;fun_prop
  have h₀ := (hf.continuousAt (x:=0)).tendsto.isBigO_one ℝ
  apply ((isBigO_refl (fun t : ℝ => t^7) (𝓝 0)).mul h₀).congr _ (fun _ => mul_one _)
  intro t
  simp only [f,Seven.eval,Seven.times,Seven.product]
  ring

namespace Along
lemma poly (P : Seven ℝ) : Along P.eval P := ⟨P.at_zero,vanish _ (by simp)⟩
lemma scalar (x : ℝ) : Along (fun _ => x) (Seven.scalar x) := ⟨rfl,vanish _ (by simp)⟩
lemma time : Along id Seven.time := ⟨rfl,vanish _ (by simp)⟩

lemma continuous (H : Along f P) : ContinuousAt f 0 := by
  have h : Tendsto (fun t : ℝ => t^7) (𝓝 0) (𝓝 0) := by
    simpa using! ((continuous_id'.pow 7).continuousAt (x:=(0:ℝ))).tendsto
  have hf := (H.2.trans_tendsto h).add (P.eval_ct.continuousAt (x:=0)).tendsto
  simpa only [Pi.add_apply,sub_add_cancel,zero_add,Seven.at_zero,← H.1] using! hf

lemma add (H : Along f P) (K : Along g Q) :
    Along (fun t => f t+g t) (P.plus Q) := by
  refine ⟨by simp only [H.1,K.1];rfl,(H.2.add K.2).congr ?_ (fun _ => rfl)⟩
  intro x
  rw [Seven.eval_plus];ring
lemma sub (H : Along f P) (K : Along g Q) :
    Along (fun t => f t-g t) (P.minus Q) := by
  refine ⟨by simp only [H.1,K.1];rfl,(H.2.sub K.2).congr ?_ (fun _ => rfl)⟩
  intro x
  rw [Seven.eval_minus];ring

lemma mul (H : Along f P) (K : Along g Q) :
    Along (fun t => f t*g t) (P.times Q) := by
  have h₁ := (H.2.mul (K.continuous.tendsto.isBigO_one ℝ)).congr
    (fun _ => rfl) (fun _ => mul_one _)
  have h₂ := (K.2.mul ((P.eval_ct.continuousAt (x:=0)).tendsto.isBigO_one ℝ)).congr
    (fun _ => rfl) (fun _ => mul_one _)
  refine ⟨by simp only [H.1,K.1];rfl,((h₁.add h₂).add (times_tail P Q)).congr ?_ (fun _ => rfl)⟩
  intro x
  ring
end Along

end PL01.Family.TwoQuery.Slate.Expansion
