import Papers.KeelLog
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}
variable {R : Schedule N}

open Oracle Oracle.Ill.Batch
variable {C D₁ : Steps.Sheet E R.δ} {M₀ : Alg E}

lemma seed_sheet (R : Schedule N) (M₀ : Alg E)
    (hg : Models (R.mat 0) G 0) (hp : entered G 0≤W)
    (hw : finrank ℝ W≤Oracle.Ill.Batch.cap k l 0) (hx : M₀ []∈W) (he : M₀ []∈(entered G 0)ᗮ) :
    ∃ C, Prefix R C M₀ W k l 0 0 G := by
  have hn : 0<N := by have := R.hn;omega
  let C : Steps.Sheet E R.δ := {
    P := entered G 0
    H := covers R 0 G 0
    axes := by rintro _ ⟨i,hi,rfl⟩;exact old _ hi
    live := ⟨_,feasible R.blank hg hn le_rfl⟩ }
  have ho : C.opt 0=recordAt R 0 G 0 :=
    sheet_hit rfl rfl R.blank hg hn le_rfl (by simp [realPoint])
  have hf : C.fn.f 0=1 := by
    rw [C.val,ho,recordAt,zero_sub,norm_neg]
    exact side_eq hg hn.le rfl
  have hp₁ : M₀ []-realPoint R 0 G 0∈C.Pᗮ := by
    simp only [realPoint,tip_zero,sub_self,smul_zero,sub_zero];exact he
  refine ⟨C,hn,R.blank,hg,rfl,rfl,⟨hp,hw,?_,hf⟩,ho,?_,?_⟩
  · intro i hi;rw [Nat.eq_zero_of_le_zero hi];exact hx
  · intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact sheet_hit rfl rfl R.blank hg hn le_rfl hp₁
  intro i hi;rw [Nat.eq_zero_of_le_zero hi];exact hp₁

lemma initial_log (R : Schedule N) (acc : Access M₀ N k l) :
    ∃ (C : Steps.Sheet E R.δ) (W : Submodule ℝ E) (G : Ix N → E),
      Prefix R C M₀ W k l 0 0 G := by
  obtain ⟨W,hW,hx⟩ := acc.1.start
  have hL := (cap_mono (Nat.zero_le N) k l).trans acc.2
  have h : finrank ℝ W+1≤Oracle.Ill.Batch.cap k l 0 := by simp [Oracle.Ill.Batch.cap,hW]
  obtain ⟨e,he,ho⟩ := Oracle.fresh W (h.trans hL)
  let G : Ix N → E := fun _ => √(R.step 0) • e
  have hg : Models (R.mat 0) G 0 := by
    intro i hi j hj
    rw [Nat.eq_zero_of_le_zero hi,Nat.eq_zero_of_le_zero hj]
    have eq : lift (R.mat 0) 0 0=R.step 0 :=
      (lift_val (R.mat 0) 0 0).trans ((R.start_entry _).trans (cost_zero R.B).symm)
    rw [eq,real_inner_self_eq_norm_sq]
    exact (norm_axis (R.step_pos 0) he).symm
  have hp : entered G 0≤extended W e := by
    rw [entered_zero]
    exact span_le.mpr (Set.singleton_subset_iff.mpr (mem_sup_right
      (Submodule.smul_mem _ _ (mem_span_singleton_self _))))
  have hm : M₀ []∈(entered G 0)ᗮ := by
    rw [entered_zero]
    apply (mem_orthogonal' _ _).mpr
    intro y hy
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
    have hu : ⟪M₀ [],e⟫=0 := (real_inner_comm _ _).trans (ho _ (hx ()))
    simp only [G,real_inner_smul_right,hu,mul_zero]
  obtain ⟨C,hC⟩ := seed_sheet R M₀ hg hp ((Oracle.Ill.Roof.extend_rank W e).trans h)
    (mem_sup_left (hx ())) hm
  exact ⟨C,_,G,hC⟩

end PL01.Family.Coin.Fixed.Core.Star.Play
