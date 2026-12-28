import Papers.DunePair
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}

open Fixed
variable {ι : Type}

set_option maxHeartbeats 800000 in
lemma blend (ha : 0<a₁) (hb : 0<b) (hs : a₁+b=1) (he : 0≤ε)
    (hd : 0<δ) (A B : Desk (δ/(1+δ)) ε) :
    ∃ T : Desk (δ/(1+δ)) ε,∀ q,T.loss q=a₁*A.loss q+b*B.loss q := by
  have hp : 0<δ/(1+δ) := by positivity
  have ua := sqrt_pos.mpr ha
  have ub := sqrt_pos.mpr hb
  obtain ⟨G,hG,h⟩ := Fixed.direct hd
    (transformed (A.admissible hp) (inv_pos.mpr ua)) (transformed (B.admissible hp) (inv_pos.mpr ub))
  have hf (x : A.space.V) (y : B.space.V) :
      G.f (glue a₁ b x y)=a₁*A.space.F.f x+b*B.space.F.f y := by
    rw [glue,(h _ _).1,scaled_f,scaled_f,inv_smul_smul₀ ua.ne',inv_smul_smul₀ ub.ne',
      inv_pow,inv_pow,sq_sqrt ha.le,sq_sqrt hb.le,div_inv_eq_mul,div_inv_eq_mul]
    ring
  have hg (x : A.space.V) (y : B.space.V) :
      negGrad G (glue a₁ b x y)=glue a₁ b (negGrad A.space.F x) (negGrad B.space.F y) := by
    rw [glue,(h _ _).2,scaled_g,scaled_g,inv_smul_smul₀ ua.ne',inv_smul_smul₀ ub.ne',inv_inv,inv_inv,glue]
  have h₀ := hf 0 0
  rw [glue_zero,A.space.start,B.space.start,mul_one,mul_one,hs] at h₀
  have h₁ := hg 0 0
  rw [glue_zero] at h₁
  let T : Desk (δ/(1+δ)) ε := {
    space := packed G hG h₀
    first := glue a₁ b A.first B.first
    next := fun t => glue a₁ b (A.next t) (B.next t)
    a := by
      change ‖glue a₁ b A.first B.first-negGrad G 0‖≤ε*‖negGrad G 0‖
      rw [h₁]
      exact glue_read ha.le hb.le he A.a B.a
    b := by
      intro t
      change ‖glue a₁ b (A.next t) (B.next t)-negGrad G (t • glue a₁ b A.first B.first)‖≤
        ε*‖negGrad G (t • glue a₁ b A.first B.first)‖
      rw [glue_smul,hg]
      exact glue_read ha.le hb.le he (A.b t) (B.b t) }
  refine ⟨T,fun q => ?_⟩
  change G.f (q.2.1 • glue a₁ b A.first B.first+q.2.2 • glue a₁ b (A.next q.1) (B.next q.1))=_
  rw [glue_smul,glue_smul,glue_add,hf]
  rfl

lemma convex (hd : 0<δ) (he : 0≤ε) (T : ι → Trial) :
    Convex ℝ (results (δ/(1+δ)) ε T) := by
  rintro x ⟨A,rfl⟩ y ⟨B,rfl⟩ a b ha hb hs
  rcases ha.eq_or_lt with h|ha
  · rw [←h,zero_add] at hs
    simp only [←h,hs,zero_smul,zero_add,one_smul]
    exact ⟨B,rfl⟩
  rcases hb.eq_or_lt with h|hb
  · rw [←h,add_zero] at hs
    simp only [←h,hs,zero_smul,add_zero,one_smul]
    exact ⟨A,rfl⟩
  obtain ⟨C,hC⟩ := blend ha hb hs he hd A B
  exact ⟨C,funext fun i => hC (T i)⟩

end PL01.Family.Coin.Noise.OracleGame
