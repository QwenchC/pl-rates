import Papers.Pressure
import Papers.TwoValue
/-! Paper III. Both branches are actual two-query methods on one objective.
The added u₂ times Δh in each output cancels the missing term. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}

variable {P T : Law a} {g : Data E} {Q d β δ Δ η : ℝ}

namespace Coin
variable {Z Z' : Fin 3 → ℝ → E} {i j : Fin 3} {u : ℝ}


variable {f : Data E} {ζ : ℝ}

variable {p θ : ℝ}

def first (F : Smooth E) (d Δ : ℝ) := (0:E) - (1+d+Δ) • F.g 0
def out (F : Smooth E) (d β δ θ Δ : ℝ) :=
  first F d Δ - β • F.g (first F d Δ) - δ • F.g 0 + (Δ*θ) • F.g 0
def run (F : Smooth E) (d β δ θ Δ : ℝ) : Data E :=
  ![site F 0,site F (first F d Δ),site F (out F d β δ θ Δ)]

lemma implements (F : Smooth E) (d β δ θ Δ : ℝ) :
    out F d β δ θ Δ = Oracle.query F (policy (d+Δ) β (δ-Δ*θ)) 2 := by
  change _ = -(1+(d+Δ)+(δ-Δ*θ)) • F.g 0 + (-β) • F.g (-(1+(d+Δ)) • F.g 0)
  have he : first F d Δ = -(1+(d+Δ)) • F.g 0 := by rw [first];module
  rw [out,he]
  module

lemma probe (F : Smooth E) (d β δ Δ u w : ℝ) :
    Probes (run F d β δ (u+w) Δ) d β δ Δ (Δ*w+Δ*u) := by
  constructor
  · rfl
  · change out F d β δ (u+w) Δ = first F d Δ - β • F.g (first F d Δ) - δ • F.g 0 +
      (Δ*w+Δ*u) • F.g 0
    rw [out,mul_add,add_comm (Δ*u)]

theorem joint (hp : 0<p) (hp' : p<1) {F : Smooth E} (hF : Lift.convexPL p F)
    (d β δ θ ζ : ℝ) :
    ∃ Z Z', Coupled (p/(1-p)) d ζ (run F d β δ θ (-ζ)) (run F d β δ θ ζ) Z Z' := by
  let x := fun i : Bool × Fin 3 => if i.1 then run F d β δ θ ζ i.2 else run F d β δ θ (-ζ) i.2
  have actual (i : Bool × Fin 3) : F.f (x i).x=(x i).val ∧ F.g (x i).x=(x i).g := by
    rcases i with ⟨i,k⟩
    cases i <;> fin_cases k <;> exact ⟨rfl,rfl⟩
  have h : Realizes F p 0 (range x) :=
    ⟨hF.1,hF.2.1,hF.2.2,by rintro _ ⟨i,rfl⟩;exact actual i⟩
  obtain ⟨Y,hY⟩ := (interpolation hp hp' x).mp ⟨F,h⟩
  have hw := scaled (div_pos hp (sub_pos.mpr hp')) hY
  let X := fun i u => Y i (u*rad (p/(1-p)) (x i))
  have hw' (v : Bool) : Walks (p/(1-p)) 0 (fun i => x (v,i)) (fun i => X (v,i)) :=
    ⟨fun i => hw.nn (v,i),fun i => hw.tip (v,i),fun i => hw.travel (v,i),
      fun i t ht j => hw.test (v,i) t ht (v,j),fun h0 i j => hw.common h0 (v,i) (v,j)⟩
  exact ⟨_,_,rfl,by rw [sub_eq_add_neg (1+d) ζ];rfl,rfl,hw' false,hw' true,
    fun i t ht => hw.test (false,i) t ht (true,1),fun i t ht => hw.test (true,i) t ht (false,1)⟩

def move (β θ : ℝ) := 4+4*|β|+4*|θ|
lemma distance (hz : 0<ζ) {F : Smooth E} (hg : ‖F.g 0‖ ≤ 2)
    (d β δ θ : ℝ) (i : Fin 3) :
    ‖(run F d β δ θ (-ζ) i).g-(run F d β δ θ ζ i).g‖ ≤ move β θ * ζ := by
  let x := first F d (-ζ)
  let y := first F d ζ
  have hx : ‖x-y‖ ≤ 4*ζ := by
    rw [show x-y=(2*ζ) • F.g 0 by unfold x y first;module,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hg hz.le]
  have hn := (F.lip x y).trans hx
  have hy : 4*ζ ≤ move β θ*ζ :=
    mul_le_mul_of_nonneg_right (by unfold move;linarith [abs_nonneg β,abs_nonneg θ]) hz.le
  fin_cases i
  · change ‖F.g 0-F.g 0‖ ≤ _
    rw [sub_self,norm_zero]
    exact (by positivity : (0:ℝ) ≤ 4*ζ).trans hy
  · exact hn.trans hy
  · apply (F.lip (out F d β δ θ (-ζ)) (out F d β δ θ ζ)).trans
    have he : out F d β δ θ (-ζ)-out F d β δ θ ζ =
        (x-y) - β • (F.g x-F.g y) - (2*ζ*θ) • F.g 0 := by
      unfold x y out
      module
    rw [he]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) le_rfl).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0<2*ζ)]
    unfold move
    linarith only [hx,mul_le_mul_of_nonneg_left hn (abs_nonneg β),
      mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*ζ*|θ| by positivity)]

lemma second_size (hd : 0<d) (hz : 0<ζ) (hz' : ζ≤1) {F : Smooth E}
    (hg : ‖F.g 0‖ ≤ 2) (β δ θ : ℝ) : ‖(run F d β δ θ ζ 1).g‖ ≤ 2*(3+d) := by
  change ‖F.g (first F d ζ)‖ ≤ _
  apply (norm_le_norm_sub_add _ (F.g 0)).trans
  have h := F.lip (first F d ζ) 0
  have he : ‖first F d ζ‖ = (1+d+ζ)*‖F.g 0‖ := by
    rw [first,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [sub_zero,he] at h
  linarith only [h,hg,mul_le_mul_of_nonneg_left hg (by positivity : 0≤1+d+ζ),hz']

end Coin
end TwoQuery.Dual
end PL01.Family
