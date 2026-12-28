import Papers.Master
import Papers.Span
/-! Paper III. Upper and lower certificates imply the exact oracle value.
All remaining existence obligations are explicit arguments of these theorems. -/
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

open Oracle Module
variable {p H k : ℝ}

def policy (d β δ : ℝ) : Alg E
  | [] => 0
  | [(_,v)] => -(1+d) • v
  | (_,v) :: (_,w) :: _ => -(1+d+δ) • v + (-β) • w

def risks (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p H : ℝ) (C : Alg E → Prop) : Set ℝ :=
  {u | ∃ M, C M ∧ ∀ F : Smooth E, Lift.convexPL p F → F.f 0=H → F.f (query F M 2) ≤ u*H}

omit [CompleteSpace E] in
lemma span_policy (d β δ : ℝ) : SpanRule (policy (E:=E) d β δ) :=
  ⟨rfl,fun _ _ => ⟨_,rfl⟩,fun _ _ _ _ => ⟨_,_,rfl⟩⟩

def site (F : Smooth E) (x : E) : Site E := ⟨x,F.f x,F.g x⟩

lemma walks_for (hp : 0<p) (hp' : p<1) {F : Smooth E} (hF : Lift.convexPL p F)
    (x : Fin 3 → E) :
    ∃ Z, Walks (p/(1-p)) 0 (fun i => site F (x i)) Z := by
  have h : Realizes F p 0 (range fun i => site F (x i)) :=
    ⟨hF.1,hF.2.1,hF.2.2,by rintro _ ⟨i,rfl⟩;exact ⟨rfl,rfl⟩⟩
  obtain ⟨Z,hZ⟩ := (interpolation hp hp' _).mp ⟨_,h⟩
  exact ⟨_,scaled (div_pos hp (sub_pos.mpr hp')) hZ⟩

variable {P T : Law (p/(1-p))}

theorem Certificate.upper (C : Certificate P T Q d β δ) (hp : 0<p) (hp' : p<1)
    {F : Smooth E} (hF : Lift.convexPL p F) :
    F.f (query F (policy d β δ) 2) ≤ Q*F.f 0 := by
  let g := fun i : Fin 3 => site F (query F (policy d β δ) i.val)
  obtain ⟨Z,hZ⟩ := walks_for hp hp' hF (fun i => query F (policy d β δ) i.val)
  have h : Probes g d β δ 0 0 := by
    constructor
    · change -(1+d) • F.g 0 = (0:E)-(1+d+0) • F.g 0
      module
    · let x := -(1+d) • F.g 0
      change -(1+d+δ) • F.g 0 + (-β) • F.g x =
        x - β • F.g x - δ • F.g 0 + (0:ℝ) • F.g 0
      unfold x
      module
  have h' : Probes g d β δ 0 (0+0*P.U 2) := by simpa using h
  have hx := C.bound (div_pos hp (sub_pos.mpr hp')) h' hZ
  simp only [changeTerm,zero_mul,sub_zero,add_zero,sub_nonpos] at hx
  exact hx

theorem Certificate.optimal (C : Certificate P T Q d β δ) (hp : 0<p) (hp' : p<1)
    (h0 : 0<H) (permits : Alg E → Prop) (ha : permits (policy d β δ))
    (hl : ∀ M : Alg E, permits M → ∃ F : Smooth E, Lift.convexPL p F ∧
      F.f 0=H ∧ Q*H ≤ F.f (query F M 2)) :
    IsLeast (risks E p H permits) Q := by
  refine ⟨⟨_,ha,fun F hF hv => by simpa only [hv] using C.upper hp hp' hF⟩,?_⟩
  rintro u ⟨M,hM,h⟩
  obtain ⟨F,hF,hv,hq⟩ := hl M hM
  exact le_of_mul_le_mul_right (hq.trans (h F hF hv)) h0

variable [FiniteDimensional ℝ E]
theorem Certificate.six (C : Certificate P T Q d β δ) (hp : 0<p) (hp' : p<1)
    (h0 : 0<H) (D : Certificates p H k Q) (hd : 6 ≤ finrank ℝ E) :
    IsLeast (risks E p H (fun _ => True)) Q :=
  C.optimal hp hp' h0 _ trivial (fun M _ => (D.cover hp hp').six M hd)

theorem Certificate.five (C : Certificate P T Q d β δ) (hp : 0<p) (hp' : p<1)
    (h0 : 0<H) (D : Certificates p H k Q) (hd : 5 ≤ finrank ℝ E) :
    IsLeast (risks E p H (fun M => M []=0)) Q :=
  C.optimal hp hp' h0 _ rfl (fun M hM => (D.cover hp hp').five M hM hd)

theorem Certificate.three (C : Certificate P T Q d β δ) (hp : 0<p) (hp' : p<1)
    (h0 : 0<H) (D : Certificates p H k Q) (hd : 3 ≤ finrank ℝ E) :
    IsLeast (risks E p H SpanRule) Q :=
  C.optimal hp hp' h0 _ (span_policy _ _ _) (fun M hM => (D.cover hp hp').three M hM hd)

end TwoQuery.Dual
end PL01.Family
