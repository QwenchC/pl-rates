import Family.ForwardPair
/-! Passing strict one-sided quadratic support to the compact lifted hull. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Choice

variable (κ : Param) (D : Axes E) {i j : ℕ} {u : E × ℝ}

local notation "C" => (zig κ)
local notation "r" => (rho κ (starZ κ))
local notation "Sg" => (Pattern.chain (zig κ) D)

def weighed (W L : Form E) (a b : ℝ) : Form E where
  f v := a*W.f v+b*L.f v
  cont := by have := W.cont;have := L.cont;fun_prop
  aff x y α β he := by rw [W.aff x y α β he,L.aff x y α β he];ring

lemma hull_strict {S : Set (E × ℝ)} {a b : ℝ} {P L : Form E} (ha : 0 < a)
    (hb : 0 < b) (hc : IsCompact S) (hn : S.Nonempty) (hu : u ∈ hull S)
    (hl : ∀ v ∈ S, 0 ≤ L.f v)
    (hw : ∀ v ∈ S, 0 < P.f v → b*P.f v^2 < a*L.f v)
    (hp : 0 < P.f u) : b*P.f u^2 < a*L.f u := by
  let T := weighed L P a (-2*b*P.f u)
  obtain ⟨v,hv,hm⟩ := hc.exists_isMinOn hn T.cont.continuousOn
  have hx := T.extend (isMinOn_iff.mp hm) hu
  change a*L.f v+(-2*b*P.f u)*P.f v ≤ a*L.f u+(-2*b*P.f u)*P.f u at hx
  rcases le_or_gt (P.f v) 0 with h|h
  · linarith only [hx,mul_nonneg ha.le (hl v hv),mul_pos hb (sq_pos_of_pos hp),
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hb hp).le h]
  · linarith only [hx,hw v hv h,mul_nonneg hb.le (sq_nonneg (P.f v-P.f u))]

def G (i : ℕ) : Form E := Form.slack (tag κ ((Sg).data i)) ((Sg).q i)
def H (i : ℕ) : Form E := testForm (hor κ D i) ((C).basePt D i) 0
def R (i : ℕ) : Form E := testForm (κ.seqC • ver κ D i-hor κ D i) ((C).basePt D i) 0

lemma GVal (i : ℕ) (u : E × ℝ) : 2*(G κ D i).f (tag κ u)=gain κ D i u := by
  simp only [G,tag,Form.slack,gain,PL01.Family.score,inner_sub_right]
  ring
lemma HVal (i : ℕ) (u : E × ℝ) : (H κ D i).f u=X κ D i u.1 := by
  simp only [H,X,testForm,sub_zero,real_inner_comm]
lemma RVal (i : ℕ) (u : E × ℝ) : (R κ D i).f u=δ κ D i u.1 := by
  simp only [R,δ,deficit,X,Y,testForm,sub_zero]
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm _ (ver κ D i),real_inner_comm _ (hor κ D i)]

variable [FiniteDimensional ℝ E]

lemma envelopeSupport (hm : 0 < κ.m) (i : ℕ) (hu : u ∈ hull (Sg).trace.S) :
    0 ≤ 2*(G κ D i).f u ∧
    (0 < X κ D i u.1 → κ.m*X κ D i u.1^2 < 2*(G κ D i).f u) ∧
    (0 < δ κ D i u.1 →
      κ.seqB*δ κ D i u.1^2 < (κ.seqC-starZ κ)^2*(2*(G κ D i).f u)) := by
  have hc : ∀ v ∈ (Sg).trace.S, 0 ≤ (G κ D i).f v := by
    rintro _ ⟨v,hv,rfl⟩
    exact nonneg_of_mul_nonneg_right (by rw [GVal];exact heightPos κ D i hv :
      0 ≤ 2*(G κ D i).f (tag κ v)) (by norm_num)
  refine ⟨mul_nonneg (by norm_num) ((G κ D i).extend hc hu),?_,?_⟩
  · rw [← HVal]
    apply hull_strict (by norm_num : (0:ℝ)<2) hm (Sg).trace.Kcompact (Sg).trace.Sne hu hc
    rintro _ ⟨v,hv,rfl⟩
    rw [GVal,HVal]
    exact (generators κ D i hv).1
  · rw [← RVal,← mul_assoc]
    apply hull_strict (mul_pos (sq_pos_of_pos (widthPos κ)) two_pos) κ.seqBpos
      (Sg).trace.Kcompact (Sg).trace.Sne hu hc
    rintro _ ⟨v,hv,rfl⟩
    rw [mul_assoc,GVal,RVal]
    exact (generators κ D i hv).2

#print axioms envelopeSupport
end Choice
end PL01.Family
