import Family.PairTest
import Family.Zigzag
/-! The full semidefinite certificate, including singular matrices. -/
open Real Set Filter
open scoped RealInnerProductSpace Matrix
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Triple
variable (M : Triple)

def matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![M.G,-M.B,M.A; -M.B,M.U,-M.C; M.A,-M.C,M.D]

lemma scalar_psd (hm : M.matrix.PosSemidef) (x y z : ℝ) :
    0 ≤ M.G*(x*x)+M.U*(y*y)+M.D*(z*z)-2*M.B*(x*y)+2*M.A*(x*z)-2*M.C*(y*z) := by
  have h := hm.dotProduct_mulVec_nonneg ![x,y,z]
  simp [matrix,dotProduct,Matrix.mulVec,Fin.sum_univ_succ] at h
  linarith only [h]

lemma finite_psd [FiniteDimensional ℝ E] (hm : M.matrix.PosSemidef) (g h b : E) :
    0 ≤ M.form g h b := by
  let U := stdOrthonormalBasis ℝ E
  let f (x : E) i := ⟪x,U i⟫
  have hp (x y : E) : ∑ i, f x i * f y i = ⟪x,y⟫ := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (U.sum_inner_mul_inner x y)
    exact congrArg (f x i * ·) (real_inner_comm _ _)
  have hs := Finset.sum_nonneg (s:=Finset.univ)
    (fun i _ => M.scalar_psd hm (f g i) (f h i) (f b i))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hp,
    real_inner_self_eq_norm_sq] at hs
  exact hs

lemma full_psd (hm : M.matrix.PosSemidef) (g h b : E) : 0 ≤ M.form g h b := by
  let S : Set E := {g,h,b}
  let L := Submodule.span ℝ S
  have hf : S.Finite := (finite_singleton b).insert h |>.insert g
  let _ := Module.Finite.span_of_finite ℝ hf
  exact M.finite_psd (E:=L) hm ⟨g,Submodule.subset_span (by simp [S])⟩
    ⟨h,Submodule.subset_span (by simp [S])⟩ ⟨b,Submodule.subset_span (by simp [S])⟩
end Triple

variable [CompleteSpace E] {F : Smooth E} {x : E} {s d d' Q Q' j j' Γ t T : ℝ}

theorem matrix_bound (hΓ : 0 ≤ Γ) (hP : 0 ≤ Q'+t)
    (hT : T ∈ Icc (0:ℝ) (Γ*j)) (ht : t ∈ Icc (0:ℝ) j')
    (hm : (certMatrix κ s d d' Q Q' Γ t T).matrix.PosSemidef)
    (h : Shares F κ x d Q j) (h' : Shares F κ (step F (1+s) x) d' Q' j') :
    F.f (farther κ s d' t F x) ≤ pairFactor Q Q' t T*F.f x := by
  let y := step F (1+s) x
  obtain ⟨M,hM⟩ := h.first s hΓ hP hT
  apply drop_error (k:=M/2)
  intro ε he he'
  obtain ⟨b,hb⟩ := hM ε he he'
  have h1 := h'.last ht
  have h2 := pair_assembly κ s d d' Q Q' Γ t T (2*F.f x) (2*F.f y) (F.g x) (F.g y) b
  have h3 := Triple.full_psd _ hm (F.g x) (F.g y) b
  unfold y at h2 h3
  linarith only [hb,h1,h2,h3]

theorem matrix_critical {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hΓ : 0 < Γ) (hT : T ∈ Icc (0:ℝ) (Γ*(z/root κ z))) (ht : t ∈ Icc (0:ℝ) (w/root κ w))
    (hm : (certMatrix κ s (critical κ z) (critical κ w) (rho κ z^2) (rho κ w^2)
      Γ t T).matrix.PosSemidef)
    (pl : PL F κ.p) (hl : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u) (x : E) :
    F.f (farther κ s (critical κ w) t F x) ≤ pairFactor (rho κ z^2) (rho κ w^2) t T*F.f x :=
  matrix_bound hΓ.le (add_nonneg (sq_nonneg _) ht.1) hT ht hm
    ((canonical κ hz.le).sharing hz pl hl hn _) ((canonical κ hw.le).sharing hw pl hl hn _)
end PL01.Family
