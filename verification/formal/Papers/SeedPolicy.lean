import Papers.SeedReserve
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Seeds
open Oracle
variable {q : Plan} {F : Smooth E} {A B P H C U V X : E}

def Plan.blend (q : Plan) (A z : E) := (1+2*q.cost)⁻¹ • (z+(2*q.cost) • A)
def policy (q : Plan) (i c b : ℝ) : Alg E
  | [] => 0
  | [(_,u)] => (1+i) • (-u)
  | (_,u) :: (_,v) :: _ => q.blend (-u) (c • (-u)+b • (-v))
def Plan.L₀ (q : Plan) : Alg E := policy q q.h q.c₀ q.b₀
def Plan.L₁ (q : Plan) : Alg E := policy q q.d q.c₁ q.bf
def Plan.L₂ (q : Plan) : Alg E := policy q q.a q.c₁ q.bf
def Plan.expect (q : Plan) (F : Smooth E) :=
  q.mean (F.f (query F q.L₀ 2)) (F.f (query F q.L₁ 2)) (F.f (query F q.L₂ 2))
def Plan.value (q : Plan) := 1-q.k*q.D/(1+2*q.cost)

lemma Good.den (g : Good q) : 0 < 1+2*q.cost := by linarith only [g.cost]

lemma interpolate (g : Good q) (m : Model q.D F) (A z : E) :
    (1+2*q.cost)*F.f (q.blend A z) ≤ F.f z+2*q.cost*F.f A := by
  let y := q.blend A z
  have h : (1+2*q.cost) • y=z+(2*q.cost) • A :=
    smul_inv_smul₀ g.den.ne' _
  have hv : ⟪F.g y,z-y⟫+2*q.cost*⟪F.g y,A-y⟫=0 := by
    rw [←real_inner_smul_right,←inner_add_right,
      show z-y+(2*q.cost) • (A-y)=z+(2*q.cost) • A-(1+2*q.cost) • y by module,
      h,sub_self, inner_zero_right]
  change _*F.f y ≤ _
  linarith only [m.1 y z,mul_le_mul_of_nonneg_left (m.1 y A) g.cost,hv]

lemma initial (g : Good q) (m : Model q.D F) (ha : negGrad F 0=A) :
    F.f A+‖A‖^2/2 ≤ F.f 0 := by
  have h := m.fees g.hp 0 A
  simp only [fee,credit,ha,zero_add,inner_sub_right,inner_add_right,
    real_inner_self_eq_norm_sq] at h
  linarith only [h,sq_nonneg ‖negGrad F A‖]

lemma upper (g : Good q) (m : Model q.D F) (f : F.f 0=1) {G : ℝ} {c : Core}
    (z : Balanced q G) (h : Retention q c) (w : Reserve q c G) : q.expect F ≤ q.value := by
  let A := negGrad F 0
  let B := negGrad F (q.siteB A)
  let P := negGrad F (q.siteT A)-B
  let H := negGrad F (q.siteR A)-B-P
  have t : negGrad F (q.siteT A)=B+P := (add_sub_cancel _ _).symm
  have r : negGrad F (q.siteR A)=B+(P+H) := by
    unfold H;rw [add_sub_cancel,add_sub_cancel]
  have run : Run q F A B P H (negGrad F (q.left A B)) (negGrad F (q.right A (B+P)))
      (negGrad F (q.right A (B+(P+H)))) := ⟨rfl,rfl,t,r,rfl,rfl,rfl⟩
  have hb := run.combine g m z h w
  have hi : (1+2*q.cost)*q.expect F ≤ raw q F A B P H+2*q.cost*F.f A := by
    have hh := g.mean_le (interpolate g m A (q.left A B)) (interpolate g m A (q.right A (B+P)))
      (interpolate g m A (q.right A (B+(P+H))))
    have he : q.expect F=outputs q A B P H (fun x => F.f (q.blend A x)) := by
      unfold outputs
      rw [←r,←t]
      rfl
    rw [he]
    simp only [raw,outputs,Plan.mean] at hh ⊢
    linarith only [hh]
  have ha := mul_le_mul_of_nonneg_left (initial g m (show negGrad F 0=A from rfl)) g.cost
  rw [f] at hb ha
  rw [Plan.value,le_sub_comm,div_le_iff₀ g.den]
  linarith only [hb,hi,ha]

end Coin.Seeds
end PL01.Family
