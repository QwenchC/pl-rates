import Papers.JuncoLocate
import Family.Quad
open Set Filter Real Asymptotics
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}

/-- The two outer one-dimensional quadratic examples. -/
def outerPair (p ℓ β : ℝ) := max (((1-β)/β)^2) (((β-ℓ)/(β-ℓ+p))^2)
def crossing (p ℓ : ℝ) :=
  let b := 2*ℓ+1-p
  (b+√(b^2+8*(p-ℓ)))/4
def benchmark (p ℓ : ℝ) := ((1-crossing p ℓ)/crossing p ℓ)^2

lemma identify {β : ℝ} (H : Crossing p ℓ β) : β=crossing p ℓ := by
  let b := 2*ℓ+1-p
  have ht : 0<4*β-b := by unfold b;linarith only [H.hp,H.hlb,H.hb]
  have he : (4*β-b)^2=b^2+8*(p-ℓ) := by
    unfold b
    linear_combination (norm:=ring) -8*H.he
  change β=(b+√(b^2+8*(p-ℓ)))/4
  rw [← he,Real.sqrt_sq ht.le]
  ring

lemma cross (D : Domain p ℓ) : Crossing p ℓ (crossing p ℓ) := by
  obtain ⟨β,h⟩ := crossing_exists D.hp D.hu D.hl D.gap
  exact identify h ▸ h

theorem quadratic_opt (D : Domain p ℓ) :
    0<crossing p ℓ ∧ outerPair p ℓ (crossing p ℓ)=benchmark p ℓ ∧
    ∀ β : ℝ,0<β → β≠crossing p ℓ → benchmark p ℓ<outerPair p ℓ β := by
  have H := cross D
  have h := H.hlb
  have ht : 0<crossing p ℓ := by linarith [H.hb]
  have hx : 0<(1-crossing p ℓ)/crossing p ℓ := div_pos (sub_pos.mpr H.hb') ht
  refine ⟨ht,by rw [outerPair,H.ratio,max_self];rfl,?_⟩
  intro β hβ hne
  rcases lt_or_gt_of_ne hne with hl|hl
  · apply lt_max_of_lt_left
    apply pow_lt_pow_left₀ _ hx.le (by decide : 2≠0)
    rw [div_lt_div_iff₀ ht hβ];linarith
  apply lt_max_of_lt_right
  apply pow_lt_pow_left₀ _ hx.le (by decide : 2≠0)
  rw [← H.ratio,div_lt_div_iff₀ (add_pos (sub_pos.mpr h) D.hp)
    (add_pos (sub_pos.mpr (h.trans hl)) D.hp)]
  linarith only [mul_lt_mul_of_pos_right hl D.hp]

theorem quadratic_bound (D : Domain p ℓ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A P : E →ₗ[ℝ] E} (H : Quad A P p ℓ (crossing p ℓ)) (x y : E)
    (he : P (x-y)=A x) : ⟪A y,y⟫ ≤ benchmark p ℓ*⟪A x,x⟫ :=
  (cross D).quadratic H x y he

theorem conventional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A P : E →ₗ[ℝ] E} (H : Quad A P (2/3) 0 (2/3)) (x y : E)
    (he : P (x-y)=A x) : ⟪A y,y⟫ ≤ 1/4*⟪A x,x⟫ := by
  have hc : Crossing (2/3) 0 (2/3) := by constructor <;> norm_num
  convert! hc.quadratic H x y he using 1
  norm_num

end PL01.Family.PG.Transfer.Columns
