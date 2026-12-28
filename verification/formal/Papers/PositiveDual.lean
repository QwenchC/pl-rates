import Papers.VariationRoom
/-! Positive multiplier for accumulated length, and the endpoint/obstacle dual. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open BoundedContinuousFunction

lemma from_interior {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {w : D} {A : Set D}
    (h : w ∈ interior A) (v : D) : ∃ t : ℝ, 0 < t ∧ w+t • v ∈ A := by
  have ht : Tendsto (fun r : ℝ => w+r • v) (𝓝[>] 0) (𝓝 w) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun r : ℝ => w+r • v) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0)
  exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (ht.eventually (mem_interior_iff_mem_nhds.mp h))).exists

lemma strict_interior {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {w : D} {A : Set D}
    (h : w ∈ interior A) {f : StrongDual ℝ D} (hf : f ≠ 0) (hl : ∀ x ∈ A, f x ≤ 0) :
    f w < 0 := by
  by_contra! h'
  have hh (v : D) : f v ≤ 0 := by
    obtain ⟨t,ht,hv⟩ := from_interior h v
    have he := hl _ hv
    rw [map_add,map_smul,smul_eq_mul] at he
    exact nonpos_of_mul_nonpos_right (by linarith only [h',he] : t*f v ≤ 0) ht
  apply hf
  ext v
  have he := hh (-v)
  rw [map_neg] at he
  exact le_antisymm (hh v) (neg_nonpos.mp he)

omit [Fintype ι] in
lemma Best.edge (H : Best P δ X L) : (0:Report E ι P.T) ∉ interior (changes P X L δ) := by
  intro hi
  obtain ⟨t,ht,Y,M,hY,hh,hL,hg⟩ := from_interior hi
    ((0,BoundedContinuousFunction.const _ (-1),-1) : Report E ι P.T)
  change Y P.T-P.y=(0:E)+t • (0:E) at hh
  change M P.T-L P.T ≤ 0+t*(-1) at hL
  simp at hh
  apply H.no_strict hY (sub_eq_zero.mp hh) ht (by linarith)
  intro j
  exact (hg j).trans_eq (by change (0:ℝ)+t*(-1) = -t;ring)

structure Dual (P : Arena E ι) (δ : ℝ) (X : ℝ → E) (L : ℝ → ℝ) where
  F : E × Readout ι P.T →ₗ[ℝ] ℝ
  best : Best P δ X L
  supports : ∀ Y M, Pilot P.T P.x Y M → ∀ w : Readout ι P.T, (∀ j, P.lin X δ j Y ≤ w j) →
    F (Y P.T-P.y,w) ≤ M P.T-L P.T

lemma separate (H : Best P δ X L) {Z : ℝ → E} (h : P.Route Z 0)
    (hd : 0 < δ) (hlt : ‖P.y-P.x‖ < P.T) : Nonempty (Dual P δ X L) := by
  have hi := room H h hd hlt
  obtain ⟨f,hf,hl⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_changes P X L δ) H.edge ⟨_,hi⟩
  rw [map_zero] at hl
  have hh := strict_interior hi hf hl
  have hn : f (0,0,1) < 0 := by
    have h1 : (0,0,P.T+1) = (P.T+1) • ((0,0,1) : Report E ι P.T) := by simp
    rw [h1,map_smul,smul_eq_mul] at hh
    exact neg_of_mul_neg_right hh (by linarith [P.ht])
  let G : E × Readout ι P.T →ₗ[ℝ] ℝ :=
    { toFun := fun w => f (w.1,w.2,0)
      map_add' := fun x y => by
        rw [← map_add];simp
      map_smul' := fun b x => by
        rw [RingHom.id_apply,← map_smul];simp }
  refine ⟨⟨(-f (0,0,1))⁻¹ • G,H,?_⟩⟩
  intro Y M hY W hW
  let c := M P.T-L P.T
  have he := hl (Y P.T-P.y,W,c) ⟨Y,M,hY,rfl,le_rfl,hW⟩
  rw [show (Y P.T-P.y,W,c)=(Y P.T-P.y,W,(0:ℝ))+c • ((0,0,1) : Report E ι P.T)
      by simp, map_add,map_smul,smul_eq_mul] at he
  change (-f (0,0,1))⁻¹*f (Y P.T-P.y,W,0) ≤ c
  rw [inv_mul_eq_div,div_le_iff₀ (neg_pos.mpr hn)]
  linarith

end PL01.Family.Interp.Billiard
