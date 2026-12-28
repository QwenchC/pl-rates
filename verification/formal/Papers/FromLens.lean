import Papers.ToLens
/-! Pull a feasible ball path back to both support inequalities. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}
open PairTest (sites sites_range)
open Arity (pin pin_rest)
variable {z : E} {x : Site E}

lemma backward (ha : 0 < a) (hl : 0 < l) (hla : l ≤ a)
    (hr : 0 ≤ x.rest) (hf : Fits a l (level a l x) (x.radius a) (offset l x z) x.g) :
    ∃ X, Walks a (-l) (sites x (pin z)) X := by
  obtain ⟨X,h⟩ := hf
  let Y := fun t => x.y+l⁻¹ • (X (t*x.radius a)-x.g)
  have eq (t : ℝ) : offset l x (Y t)=X (t*x.radius a) := by
    unfold Y offset
    rw [add_sub_cancel_left,smul_inv_smul₀ hl.ne',add_sub_cancel]
  have inj : Function.Injective (offset l x) := by
    intro u v he
    have hh := gap hl x u v
    rw [he,sub_self,norm_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hl.ne'))
  have l0 : Y 0=z := inj (by rw [eq,zero_mul,h.left])
  have l1 : Y 1=x.y := inj (by rw [eq,one_mul,h.right,terminal_offset])
  have hr' := x.radius_nn a
  have pt (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : u*x.radius a ∈ Icc (0:ℝ) (x.radius a) :=
    ⟨mul_nonneg hu.1 hr',mul_le_of_le_one_left hr' hu.2⟩
  have short (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      ‖Y u-Y v‖ ≤ |u-v| * x.radius a := by
    apply le_of_mul_le_mul_left _ hl
    rw [← gap hl,eq,eq]
    simpa only [← sub_mul,abs_mul,abs_of_nonneg hr'] using h.short _ (pt u hu) _ (pt v hv)
  have in1 (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : x.test (-l) (Y u) ≤ u^2*x.rest := by
    have he := h.inside _ (pt u hu)
    rw [← eq,square ha hr _ u] at he
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith only [he] :
      2*l*(x.test (-l) (Y u)-u^2*x.rest) ≤ 0) (by positivity))
  have in2 (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : (pin z).test (-l) (Y u) ≤ u^2*x.rest := by
    have hh := short u hu 0 (left_mem_Icc.mpr zero_le_one)
    rw [l0,sub_zero,abs_of_nonneg hu.1] at hh
    rw [Site.test,pin_rest,py,← Site.height ha hr]
    simp only [pin,inner_zero_left]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) hl.le,
      mul_le_mul_of_nonneg_right hla (sq_nonneg (u*x.radius a))]
  let Z : Bool → ℝ → E := fun i => if i then fun _ => z else Y
  refine ⟨Z,?_,?_,?_,?_,?_⟩
  · rintro (_|_)
    · exact hr
    rw [sites,pin_rest]
  · rintro (_|_)
    · exact l1
    exact (py z).symm
  · rintro (_|_)
    · exact short
    intro u _ v _
    simp [Z,sites,pr]
  · rintro (_|_) u hu (_|_)
    · exact in1 u hu
    · exact in2 u hu
    · have he := in1 0 (left_mem_Icc.mpr zero_le_one)
      simpa [Z,sites,pin_rest,l0] using he
    have he := in2 0 (left_mem_Icc.mpr zero_le_one)
    simpa [Z,sites,pin_rest,l0] using he
  rintro _ (_|_) (_|_) <;> simp [Z,l0]

end Interp.Anchor
end PL01.Family
