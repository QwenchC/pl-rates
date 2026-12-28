import Papers.RoofClass
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

structure Next (C : Chamber E ξ R) (D : Chamber E c R) (e : E) (κ y : ℝ) : Prop where
  perp : e ∈ C.Pᗮ
  unit : ‖e‖=1
  pos : 0<κ
  size : ‖D.Y‖ ≤ ‖C.Y‖+req κ y
  rank : finrank ℝ D.P ≤ finrank ℝ C.P+1
  iff : ∀ u : E × ℝ, u ∈ D.points ↔ u ∈ C.points ∧ (req κ y-⟪e,u.1⟫)^2 ≤ 2*κ*u.2

lemma append (C : Chamber E ξ R) (ho : e ∈ C.Pᗮ) (hn : ‖e‖=1)
    (hk : 0 < κ) (hy : 0 < y) (hfit : ‖C.Y‖+req κ y ≤ R) :
    ∃ D : Chamber E (ξ+κ) R, Next C D e κ y := by
  have ha : ∀ u ∈ C.S, ⟪e,u.1⟫=0 := fun u hu =>
    (C.P.mem_orthogonal' _).mp ho _ (C.known u hu)
  have hs : 0 ≤ req κ y := by unfold req;positivity
  have hl := norm_add_le C.Y (req κ y • e)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,hn,mul_one] at hl
  let D : Chamber E (ξ+κ) R := {
    P := extend C.P e
    S := addAxis C.S e κ (req κ y)
    Y := C.Y+req κ y • e
    cell := added C.cell hn hk _ ha
    fit := hl.trans hfit
    known := by
      rintro _ ⟨u,hu,z,_,rfl⟩
      exact (extend C.P e).add_mem (mem_sup_left (C.known _ hu))
        (mem_sup_right (Submodule.smul_mem _ z (mem_span_singleton_self _))) }
  refine ⟨D,ho,hn,hk,hl,extend_rank _ _,?_⟩
  intro u
  change (((extend C.P e).starProjection u.1,u.2) ∈ addAxis C.S e κ (req κ y) ∧
    ‖u.1‖ ≤ R) ↔ _
  rw [extended ho hn]
  constructor
  · rintro ⟨⟨w,hw,z,hz,he⟩,hb⟩
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    have h3 := congrArg (fun v => ⟪e,v⟫) h1
    simp only [inner_add_right,ha _ hw,(C.P.mem_orthogonal' _).mp ho _ (proj_mem _ _),
      real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,zero_add] at h3
    rw [h3] at h1 hz
    rw [h2] at hz
    exact ⟨⟨by rw [←add_right_cancel h1,←h2];exact hw,hb⟩,hz⟩
  rintro ⟨⟨hw,hb⟩,hz⟩
  exact ⟨⟨(C.P.starProjection u.1,u.2),hw,⟪e,u.1⟫,hz,rfl⟩,hb⟩

end PL01.Family.Oracle.Ill.Roof
