import Papers.DuneAll
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}
open Growth Fixed
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {F : Smooth E}
variable {D : Ref E}

def floors (F : Smooth E) (h ε : ℝ) (A : E) (t : ℝ) (g : E) :=
  ‖g‖≤ε*‖negGrad F (t • A)‖ ∧
    ∀ y∈Submodule.span ℝ ({A,negGrad F (t • A)+g}:Set E), h≤F.f y

lemma scale_read {v : E} (hd : 0<δ) (x : E)
    (h : ‖v-negGrad F (δ • x)‖≤ε*‖negGrad F (δ • x)‖) :
    ‖δ⁻¹ • v-negGrad (scaled F hd) x‖≤ε*‖negGrad (scaled F hd) x‖ := by
  rw [scaled_g,←smul_sub,norm_smul,norm_smul,mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma scale_desk (hd : 0<δ) (A : Desk p ε) (hh : ∀ q,h≤A.loss q) :
    let G := scaled A.space.F hd
    let X := δ⁻¹ • A.first
    ‖X-negGrad G 0‖≤ε*‖negGrad G 0‖ ∧
    ∀ t,∃ g,floors G (h/δ^2) ε X t g := by
  intro G X
  refine ⟨scale_read hd 0 (by rw [smul_zero];exact A.a),fun t => ?_⟩
  have he : δ • (t • X)=t • A.first := by
    unfold X
    rw [smul_comm δ t,smul_inv_smul₀ hd.ne']
  refine ⟨δ⁻¹ • A.next t-negGrad G (t • X),
    scale_read hd _ (by rw [he];exact A.b t),?_⟩
  rw [add_sub_cancel]
  intro y hy
  obtain ⟨r,s,rfl⟩ := Submodule.mem_span_pair.mp hy
  rw [show G=scaled A.space.F hd by rfl,scaled_f,smul_add,smul_comm δ r,smul_comm δ s,
    smul_inv_smul₀ hd.ne',smul_inv_smul₀ hd.ne']
  exact div_le_div_of_nonneg_right (hh (t,r,s)) (sq_nonneg _)

end PL01.Family.Coin.Noise.OracleGame
