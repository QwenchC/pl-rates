import Family.Anchor
/-! A three-by-three certificate for the contraction after two gradient evaluations. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E} {s d d' Q Q' j j' Γ P t T : ℝ}


structure Triple where
  G : ℝ
  U : ℝ
  D : ℝ
  B : ℝ
  A : ℝ
  C : ℝ

namespace Triple
variable (M : Triple)
def form (g h b : E) :=
  M.G*‖g‖^2+M.U*‖h‖^2+M.D*‖b‖^2-2*M.B*⟪g,h⟫+2*M.A*⟪g,b⟫-2*M.C*⟪h,b⟫
def minor := M.U*M.D-M.C^2
def off := M.B*M.D-M.A*M.C
def test := (M.G*M.D-M.A^2)*M.minor-M.off^2

structure Feasible : Prop where
  hd : 0 < M.D
  hm : 0 < M.minor
  ht : 0 ≤ M.test

omit [CompleteSpace E] in
lemma psd (H : M.Feasible) (g h b : E) : 0 ≤ M.form g h b := by
  have h1 : M.form g h b * M.D =
      ‖M.D • b+(M.A • g-M.C • h)‖^2+(M.G*M.D-M.A^2)*‖g‖^2+
        M.minor*‖h‖^2-2*M.off*⟪g,h⟫ := by
    rw [norm_add_sq_real,norm_sub_sq_real,inner_sub_right]
    simp only [form,minor,off,real_inner_smul_left,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [real_inner_comm g b,real_inner_comm h b,real_inner_comm h g]
    ring
  have h2 := sq_nonneg ‖M.minor • h-M.off • g‖
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm g h,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs] at h2
  have hh : 0 ≤ M.form g h b*M.D*M.minor := by
    rw [h1]
    have ht := mul_nonneg H.ht (sq_nonneg ‖g‖)
    unfold test at ht
    linarith only [h2,ht,mul_nonneg (sq_nonneg ‖M.D • b+(M.A • g-M.C • h)‖) H.hm.le]
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hh H.hm) H.hd
end Triple

def certMatrix (κ : Param) (s d d' Q Q' Γ t T : ℝ) : Triple where
  G := -(firstSquare κ s d Q Γ (Q'+t) T+lastSquare κ s t)
  U := (Q'+t)*κ.n+lastCost κ d' t
  D := auxSquare κ Γ (Q'+t) T
  B := lastCross κ s d' t
  A := firstCross κ s d Γ T
  C := (Q'+t)*κ.n

def pairFactor (Q Q' t T : ℝ) := Q*Q'+(T-t)*(1-Q)

omit [CompleteSpace E] in
lemma pair_assembly (κ : Param) (s d d' Q Q' Γ t T x y : ℝ) (g h b : E) :
    upperFirst κ s d Q Γ (Q'+t) T x g h b-(Q'+t)*y+upperLast κ s d' Q' t x y g h =
      pairFactor Q Q' t T*x-(certMatrix κ s d d' Q Q' Γ t T).form g h b := by
  simp only [upperFirst,upperLast,pairFactor,Triple.form,certMatrix]
  ring

structure Coeff (κ : Param) (s d d' Q Q' j j' Γ t T : ℝ) : Prop where
  hΓ : 0 ≤ Γ
  hP : 0 ≤ Q'+t
  hT : T ∈ Icc (0:ℝ) (Γ*j)
  ht : t ∈ Icc (0:ℝ) j'
  ok : (certMatrix κ s d d' Q Q' Γ t T).Feasible

theorem Coeff.certified (H : Coeff κ s d d' Q Q' j j' Γ t T)
    (h : Shares F κ x d Q j) (h' : Shares F κ (step F (1+s) x) d' Q' j') :
    F.f (farther κ s d' t F x) ≤ pairFactor Q Q' t T*F.f x := by
  let y := step F (1+s) x
  obtain ⟨M,hM⟩ := h.first s H.hΓ H.hP H.hT
  apply drop_error (k:=M/2)
  intro ε he he'
  obtain ⟨b,hb⟩ := hM ε he he'
  have h1 := h'.last H.ht
  have h2 := pair_assembly κ s d d' Q Q' Γ t T (2*F.f x) (2*F.f y) (F.g x) (F.g y) b
  have h3 := Triple.psd _ H.ok (F.g x) (F.g y) b
  unfold y at h2 h3
  linarith only [hb,h1,h2,h3]

theorem Coeff.opt (H : Coeff κ s κ.d κ.d κ.Q κ.Q κ.j κ.j Γ t T)
    (pl : PL F κ.p) (hl : Strong F κ.lower) (hn : ∀ y, 0 ≤ F.f y) (x : E) :
    F.f (farther κ s κ.d t F x) ≤ pairFactor κ.Q κ.Q t T*F.f x :=
  H.certified (κ.shares pl hl hn _) (κ.shares pl hl hn _)

#print axioms Coeff.certified
#print axioms Coeff.opt
end PL01.Family
