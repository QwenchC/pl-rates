import Papers.ZephyrValue
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}

lemma fall {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ s∈Icc a b,DifferentiableAt ℝ f s ∧ Test.fact f s .falls) :
    Rising (-f) a b := by
  refine ⟨fun x hx => (h x hx).1.continuousAt.neg.continuousWithinAt,?_⟩
  intro x hx h₀
  rw [Pi.neg_apply,neg_eq_zero] at h₀
  rw [deriv.neg,neg_pos]
  exact (((show 0<f x ∨ f x<0 ∨ deriv f x<0 from (h x hx).2).resolve_left
    (not_lt.mpr h₀.le)).resolve_left (not_lt.mpr h₀.ge))

lemma Gamma.one_way : Rising (-Gamma.price) (1816/16384) (3696/16384) :=
  fall (fun _ h => Gamma.all h)
lemma Beta.one_way : Rising (-Beta.price) (3694/16384) (6390/16384) :=
  fall (fun _ h => Beta.all h)
lemma Delta.pos (h : x∈Ioc (0:ℝ) Slate.Delta.mark) : 0<Delta.price x :=
  (Delta.all (Slate.Delta.domain (Ioc_subset_Icc_self h))).2
lemma Alpha.neg (h : x∈Icc Slate.Beta.mark 1) : Alpha.price x<0 :=
  (Alpha.all (Slate.Alpha.domain h)).2

lemma earlier {f : ℝ → ℝ} {a b : ℝ} (h : Rising (-f) a b)
    (hx : x∈Icc a b) (hy : y∈Icc a b) (he : x≤y) (hu : 0<f y) : 0<f x := by
  by_contra! hp
  rcases hp.eq_or_lt with hz|hn
  · rcases he.eq_or_lt with rfl|ht
    · linarith
    have hi := (h.switch hx (by rw [Pi.neg_apply,hz,neg_zero])).right y hy ht
    simp only [Pi.neg_apply] at hi
    linarith
  have hi := h.propagate hx hy he (neg_pos.mpr hn)
  simp only [Pi.neg_apply] at hi
  linarith

end PL01.Family.TwoQuery.Slate.Profit
