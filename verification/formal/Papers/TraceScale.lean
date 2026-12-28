import Papers.LagBound
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

structure Link (κ κ' : Param) (b : ℝ) : Prop where
  pos : 0<b
  a : κ'.a=b*κ.a
  m : κ'.m=b*κ.m

def pack (b : ℝ) (u : E × ℝ) : E × ℝ := (b • u.1,u.2)

lemma pack_cont (b : ℝ) : Continuous (pack (E:=E) b) := by unfold pack; fun_prop

namespace Link
variable (L : Link κ κ' b)
include L
lemma cones : cone κ=cone κ' := by
  have hb := L.pos
  simp only [cone,L.m,L.a,mul_pos_iff_of_pos_left hb]
  split
  · field_simp
  rfl

lemma chord {T : E} (hv : Chord κ' T u₀ u₁) : Chord κ T (pack b u₀) (pack b u₁) := by
  rw [Chord] at hv
  simp only [Chord,pack,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos L.pos,
    real_inner_smul_right,L.cones]
  rw [L.a] at hv
  constructor <;> linarith only [hv.1,hv.2]

lemma align {V : Set E} (hv : Family.Aligned κ' V u₀ u₁) :
    Family.Aligned κ V (pack b u₀) (pack b u₁) := by
  refine ⟨fun T ht => L.chord (hv.1 T ht),fun q hq => ?_⟩
  simp only [pack,← smul_sub,real_inner_smul_right]
  exact mul_nonneg L.pos.le (hv.2 q hq)

lemma score_eq (q : E) (u : E × ℝ) : score κ q (pack b u)=b*score κ' q u := by
  simp only [score,height,pack,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos L.pos,L.m,L.a]
  have hb := L.pos
  have ha := κ.ha
  field_simp

lemma cmp (q : E) : score κ q (pack b u₀) ≤ score κ q (pack b u₁) ↔
    score κ' q u₀ ≤ score κ' q u₁ := by
  rw [L.score_eq,L.score_eq,mul_le_mul_iff_right₀ L.pos]

lemma slope (x g : E) :
    supportSlope κ (b • x) g=supportSlope κ' x g := by
  rw [supportSlope,supportSlope,L.m,smul_smul,mul_comm κ.m]

def restore (L : Link κ κ' b) (S : Segments E κ' r) : Segments E κ r where
  pos := κ.ha
  ratio := S.ratio
  ratio' := S.ratio'
  V := S.V
  unit := S.unit
  data i := pack b (S.data i)
  q := S.q
  block i := pack b '' S.block i
  scale := S.scale
  compact i := (S.compact i).image (pack_cont b)
  left i := mem_image_of_mem _ (S.left i)
  right i := mem_image_of_mem _ (S.right i)
  interval := by rintro i _ ⟨u,hu,rfl⟩; exact S.interval i u hu
  align := by
    rintro i _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ h
    exact L.align (S.align i u hu v hv h)
  tangent := by
    rintro i _ ⟨u,hu,rfl⟩ hi q hm
    obtain ⟨T,hT,ht,h⟩ := S.tangent i u hu hi q (isMinOn_iff.mpr (fun v hv =>
      (L.cmp q).mp (isMinOn_iff.mp hm _ (mem_image_of_mem _ hv))))
    refine ⟨T,hT,ht,?_⟩
    simp only [pack,smul_smul,mul_comm κ.m,← L.m]
    exact h
  forward := S.forward
  start := by rintro i _ ⟨u,hu,rfl⟩; exact (L.cmp _).mpr (S.start i u hu)
  finish := by rintro i _ ⟨u,hu,rfl⟩; exact (L.cmp _).mpr (S.finish i u hu)

end Link

end Relative.ScalePath
end PL01.Family
