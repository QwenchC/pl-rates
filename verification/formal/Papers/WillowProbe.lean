import Papers.WillowBounds
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

variable {p q : Pin} {v : ℝ → Point A} {K : ℕ → ℕ}
lemma Pin.center_branch (H : D.Tested F) (hp : p.inner D=true)
    (hm : mapOK D D.hints inputsOnly p K A.n=true) :
    Slate.central A K (D.branch F p.val) := by
  have hi : intervalOK D p p=true := by simp [intervalOK,hp]
  exact raw_center H hi (left_mem_Icc.mpr le_rfl) (V:=D.branch F) rfl hm

theorem tie (H : D.Tested F) (G : E.Tested F) {B : Patch A}
    (T : B.Tested F) (hc : constantCheck B K=true) (hi : p.inner B=true)
    (hp : p.central D=true) (hq : q.central D=true)
    (h₀ : p.inner E=true) (h₁ : mapOK E E.hints inputsOnly p K A.n=true)
    (h₂ : mapOK D D.hints inputsOnly p K A.n=true)
    (hr : ∀ t∈Icc p.val q.val,Follows A F P v t)
    (he : v p.val=E.branch F p.val) (hx : x∈Icc p.val q.val) :
    v =ᶠ[𝓝 x] D.branch F := by
  apply H.matching hp hq hr _ hx
  rw [he]
  have hd := (Bool.and_eq_true_iff.mp hp).1
  exact same_center T hc hi hi (left_mem_Icc.mpr le_rfl)
    (Pin.center_branch G h₀ h₁) (Pin.center_branch H hd h₂)
    (G.satisfies (Pin.inside G h₀)) (H.satisfies (Pin.inside H hd))

end PL01.Family.TwoQuery.Slate
