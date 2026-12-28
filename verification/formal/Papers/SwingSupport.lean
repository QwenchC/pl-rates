import Papers.SwingFuture
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

variable {i j : ℕ} {u : E × ℝ}

def χ (i : ℕ) (p : E) := ⟪p-O.joint D i,O.hor D i⟫
def ψ (i : ℕ) (p : E) := ⟪p-O.joint D i,O.ver D i⟫
def diff (i : ℕ) (p : E) := O.c*O.ψ D i p-O.χ D i p
def height (i : ℕ) (u : E × ℝ) :=
  2*(score κ ((O.stream D).q i) u-score κ ((O.stream D).q i) ((O.stream D).data i))
lemma nonneg (i : ℕ) (hu : u∈(O.stream D).K) : 0≤O.height D i u :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (isMinOn_iff.mp ((O.stream D).contact i) u hu))

lemma length_sq (i : ℕ) (p : E) :
    (O.χ D i p)^2+(O.ψ D i p)^2≤‖p-O.joint D i‖^2 := by
  have h := sq_nonneg ‖p-O.joint D i-((O.χ D i p) • O.hor D i+(O.ψ D i p) • O.ver D i)‖
  rw [norm_sub_sq_real,axes_sq (O.horN D i) (O.verN D i) (O.hv D i),inner_add_right,
    real_inner_smul_right,real_inner_smul_right] at h
  unfold χ ψ at *
  linarith only [h]

lemma height_eq (i : ℕ) (v : E × ℝ) :
    O.height D i (pack b v)=b*O.gain D i v := by
  change 2*(score κ ((O.C.chain D).q i) (pack b v)-
    score κ ((O.C.chain D).q i) (pack b ((O.C.chain D).data i)))=_
  rw [O.L.score_eq,O.L.score_eq,gain];ring

lemma generator [FiniteDimensional ℝ E] (hm : 0<κ.m) (i : ℕ) (hu : u∈(O.stream D).K) :
    (0<O.χ D i u.1 → κ.m*O.χ D i u.1^2<O.height D i u) ∧
    (0<O.diff D i u.1 → O.costB*O.diff D i u.1^2<(O.c-O.C.z)^2*O.height D i u) := by
  obtain ⟨v,hv,rfl⟩ := O.L.subset (O.C.chain D) hu
  have hx : O.χ D i (pack b v).1=b*O.X D i v.1 := by
    simp only [χ,joint,X,pack,← smul_sub,real_inner_smul_left]
  have hd : O.diff D i (pack b v).1=b*O.δ D i v.1 := by
    rw [diff,hx,δ,deficit]
    simp only [ψ,joint,Y,pack,← smul_sub,real_inner_smul_left]
    ring
  rw [hx,hd,O.height_eq,mul_pos_iff_of_pos_left O.L.pos,mul_pos_iff_of_pos_left O.L.pos]
  obtain ⟨h1,h2⟩ := O.generators D hm i hv
  rw [O.L.m] at h1
  rw [O.B_cost] at h2
  constructor
  · intro hp
    linarith only [mul_lt_mul_of_pos_left (h1 hp) O.L.pos]
  intro hp
  linarith only [mul_lt_mul_of_pos_left (h2 hp) O.L.pos]

def G (i : ℕ) : Form E := Form.slack (tag κ ((O.stream D).data i)) ((O.stream D).q i)
def H (i : ℕ) : Form E := testForm (O.hor D i) (O.joint D i) 0
def R (i : ℕ) : Form E := testForm (O.c • O.ver D i-O.hor D i) (O.joint D i) 0

lemma GVal (i : ℕ) (u : E × ℝ) : 2*(O.G D i).f (tag κ u)=O.height D i u := by
  simp only [G,tag,Form.slack,height,PL01.Family.score,inner_sub_right]
  ring
lemma HVal (i : ℕ) (u : E × ℝ) : (O.H D i).f u=O.χ D i u.1 := by
  simp only [H,χ,testForm,sub_zero,real_inner_comm]
lemma RVal (i : ℕ) (u : E × ℝ) : (O.R D i).f u=O.diff D i u.1 := by
  simp only [R,diff,χ,ψ,testForm,sub_zero]
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm _ (O.ver D i),real_inner_comm _ (O.hor D i)]

variable [FiniteDimensional ℝ E]

lemma envelopeSupport (hm : 0 < κ.m) (i : ℕ) (hu : u ∈ hull (O.stream D).trace.S) :
    0 ≤ 2*(O.G D i).f u ∧
    (0 < O.χ D i u.1 → κ.m*O.χ D i u.1^2 < 2*(O.G D i).f u) ∧
    (0 < O.diff D i u.1 →
      O.costB*O.diff D i u.1^2 < (O.c-O.C.z)^2*(2*(O.G D i).f u)) := by
  have hc : ∀ v ∈ (O.stream D).trace.S, 0 ≤ (O.G D i).f v := by
    rintro _ ⟨v,hv,rfl⟩
    exact nonneg_of_mul_nonneg_right (by rw [GVal];exact O.nonneg D i hv :
      0 ≤ 2*(O.G D i).f (tag κ v)) (by norm_num)
  refine ⟨mul_nonneg (by norm_num) ((O.G D i).extend hc hu),?_,?_⟩
  · rw [← HVal]
    apply Choice.hull_strict (by norm_num : (0:ℝ)<2) hm (O.stream D).trace.Kcompact (O.stream D).trace.Sne hu hc
    rintro _ ⟨v,hv,rfl⟩
    rw [GVal,HVal]
    exact (O.generator D hm i hv).1
  · rw [← RVal,← mul_assoc]
    apply Choice.hull_strict (mul_pos (sq_pos_of_pos (O.widthPos)) two_pos) O.cost_pos
      (O.stream D).trace.Kcompact (O.stream D).trace.Sne hu hc
    rintro _ ⟨v,hv,rfl⟩
    rw [mul_assoc,GVal,RVal]
    exact (O.generator D hm i hv).2


end Orbit

end Relative.ScalePath
end PL01.Family
