import Papers.OpalMiddle
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

open PL01.Family.TwoQuery.Dual
universe u
def PolicyBound (p Q d b δ : ℝ) : Prop :=
  0<d ∧ 1<b ∧ 0<δ ∧
  (∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
    ∀ F : Smooth V,Lift.convexPL p F → F.f (Oracle.query F (policy d b δ) 2)≤Q*F.f 0) ∧
  (∃ F : Smooth Space,Lift.convexPL p F ∧ 0<F.f 0 ∧
     F.f (Oracle.query F (policy d b δ) 2)=Q*F.f 0) ∧
  (∃ d₁ δ₁ d₂ δ₂ ε : ℝ,0<ε ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
      ∀ F : Smooth V,Lift.convexPL p F → 0<F.f 0 →
      (F.f (Oracle.query F (policy d₁ b δ₁) 2)+F.f (Oracle.query F (policy d₂ b δ₂) 2))/2 ≤
        (Q-ε)*F.f 0)

lemma Chart.Working.bound {Y : Chart} (hw : Y.Working)
    (hp : 0<x) (hp' : x<1) (ha : Y.a=x/(1-x)) :
    PolicyBound.{u} x Y.Q Y.d hw.1.fit.out hw.1.fit.adj := by
  let H := hw.1.stationary
  exact ⟨hw.1.positive,hw.1.fit.signs.2.1,hw.1.fit.signs.2.2,
    fun _ _ _ _ _ h => H.upper hp hp' ha h,H.attain hp hp' ha,H.coin hw.strict hp hp' ha⟩

lemma ratio_lt (x : ℝ) : ratio x<1 := (div_lt_one (by positivity : 0<1+x^2)).mpr (by linarith)
lemma ratio_pos (h : 0<x) : 0<ratio x := by unfold ratio;positivity
lemma ratio_inv (x : ℝ) : ratio x/(1-ratio x)=x^2 := by
  unfold ratio
  rw [show 1-x^2/(1+x^2)=1/(1+x^2) by field_simp;ring]
  field_simp

def midShape (x : ℝ) := if x≤Beta.mark then Beta.shape x else Alpha.shape x
lemma mid_works (hx : x∈Icc Gamma.mark 1) : (midShape x).Working := by
  unfold midShape
  split
  next h => exact Beta.solve ⟨hx.1,h⟩
  next h => exact Alpha.solve ⟨le_of_not_ge h,hx.2⟩
lemma mid_cost (x : ℝ) : (midShape x).a=x^2 := by unfold midShape;split <;> rfl
theorem regular_rates (hx : x∈Icc Gamma.mark 1) :
    ∃ b δ : ℝ,PolicyBound.{u} (ratio x) (midShape x).Q (midShape x).d b δ := by
  have h := ordered
  exact ⟨_,_,(mid_works hx).bound (ratio_pos ((h.1.trans h.2.1).trans_le hx.1))
    (ratio_lt _) ((mid_cost x).trans (ratio_inv x).symm)⟩

end PL01.Family.TwoQuery.Slate
