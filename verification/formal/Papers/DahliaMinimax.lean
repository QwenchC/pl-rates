import Papers.DahliaReplies
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Physical
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

open Oracle Slate
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {L μ z H h b δ : ℝ} {f : E → ℝ} {g : E → E} {x₀ : E}

/-- Valid ratio guarantees at fixed positive initial gap H, with actual
    gradient and value replies available to the algorithm. -/
def guarantees (x₀ : E) (L μ z H : ℝ) (C : Alg E → Prop) : Set ℝ :=
  {r | ∃ M, C M ∧ ∀ f g, Class f g L μ z → f x₀-z=H →
    f (finalPoint f g M 2)-z≤r*H}

lemma transfer_min (hp : 0<μ) (hu : μ<L)
    {C R : Alg E → Prop} (allow : ∀ M,affine x₀ M → C M)
    (reduce : ∀ M,C M → R (translate L z x₀ M))
    (exactValue : IsLeast (Dual.risks E (μ/L) (H/L) R) (objective (μ/L))) :
    IsLeast (guarantees x₀ L μ z H C) (objective (μ/L)) := by
  have hl := hp.trans hu
  let A := method x₀ L (firstStep (μ/L)) (nextStep (μ/L)) (retained (μ/L))
  refine ⟨⟨A,allow A (admissible ..),?_⟩,?_⟩
  · intro f g hf hv
    rw [← hv]
    exact hf.upper hp hu x₀
  rintro r ⟨M,hM,hb⟩
  apply exactValue.2
  refine ⟨translate L z x₀ M,reduce M hM,?_⟩
  intro F hF h0
  have hi : value F L z x₀ x₀-z=H := by
    rw [value,add_sub_cancel_right,add_neg_cancel,h0,mul_div_cancel₀ _ hl.ne']
  have hw := hb _ _ (realize hF hl z x₀) hi
  rw [output] at hw
  apply le_of_mul_le_mul_left _ hl
  rw [mul_left_comm,mul_div_cancel₀ _ hl.ne']
  exact hw

/-- The three dimension thresholds, stated for the original oracle. -/
theorem minimax (x₀ : E) (z : ℝ) (hp : 0<μ) (hu : μ<L) (hH : 0<H) :
    (6≤Module.rank ℝ E → IsLeast (guarantees x₀ L μ z H (fun _ => True)) (objective (μ/L))) ∧
    (5≤Module.rank ℝ E → IsLeast (guarantees x₀ L μ z H (fun M => M []=x₀)) (objective (μ/L))) ∧
    (3≤Module.rank ℝ E → IsLeast (guarantees x₀ L μ z H (affine x₀)) (objective (μ/L))) := by
  have hi := param hp hu
  obtain ⟨h₆,h₅,h₃⟩ := exact_all E hi.1 hi.2 (div_pos hH (hp.trans hu))
  exact ⟨fun hd => transfer_min hp hu (fun _ _ => trivial) (fun _ _ => trivial) (h₆ hd),
    fun hd => transfer_min hp hu (fun _ h => h.1) (fun M h => by simp [translate,h]) (h₅ hd),
    fun hd => transfer_min hp hu (fun _ h => h) (fun _ h => span h) (h₃ hd)⟩

theorem fair_coin (hp : 0<μ) (hu : μ<L) :
    ∃ h₁ b₁ d₁ h₂ b₂ d₂ ε : ℝ,0<ε ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
        ∀ (f : V → ℝ) (g : V → V) (z : ℝ) (x : V), Class f g L μ z → z<f x →
          (f (execute g L x h₁ b₁ d₁)+f (execute g L x h₂ b₂ d₂))/2-z ≤
            (objective (μ/L)-ε)*(f x-z) := by
  have hl := hp.trans hu
  have hi := param hp hu
  obtain ⟨b,h₁,d₁,h₂,d₂,ε,hε,h⟩ := coin.{u} hi.1 hi.2
  refine ⟨1+h₁,b,d₁,1+h₂,b,d₂,ε,hε,?_⟩
  intro V _ _ _ f g z x hf hx
  have hv : 0<(hf.atOrigin hl x).f 0 := by
    rw [← mul_pos_iff_of_pos_left hl,← hf.initial hl]
    exact sub_pos.mpr hx
  have he := h V _ (hf.valid hl x) hv
  have eq (a b d : ℝ) : Oracle.query (hf.atOrigin hl x) (Dual.policy a b d) 2=
      Decimals.result (hf.atOrigin hl x) (1+a) b d := by
    rw [← Decimals.policy_eq,add_sub_cancel_left]
  rw [eq,eq] at he
  unfold objective
  linear_combination L*he + (hf.gap hl x (1+h₁) b d₁)/2 + (hf.gap hl x (1+h₂) b d₂)/2 -
    ((chosen (μ/L)).Q-ε)*(hf.initial hl x)

end PL01.Family.TwoQuery.Physical
