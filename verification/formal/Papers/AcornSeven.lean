import Papers.AcornDense
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

/-- Coefficients up to and including degree six. -/
@[ext] structure Seven (R : Type) where
  a0 : R
  a1 : R
  a2 : R
  a3 : R
  a4 : R
  a5 : R
  a6 : R
namespace Seven
def map {R S : Type} (f : R → S) (P : Seven R) : Seven S :=
  ⟨f P.a0,
   f P.a1,
   f P.a2,
   f P.a3,
   f P.a4,
   f P.a5,
   f P.a6⟩
def zip {R S T : Type} (f : R → S → T) (P : Seven R) (Q : Seven S) : Seven T :=
  ⟨f P.a0 Q.a0,
   f P.a1 Q.a1,
   f P.a2 Q.a2,
   f P.a3 Q.a3,
   f P.a4 Q.a4,
   f P.a5 Q.a5,
   f P.a6 Q.a6⟩
def product {R : Type} (add mul : R → R → R) (P Q : Seven R) : Seven R :=
  ⟨(mul P.a0 Q.a0),
   (add (mul P.a0 Q.a1) (mul P.a1 Q.a0)),
   (add (add (mul P.a0 Q.a2) (mul P.a1 Q.a1)) (mul P.a2 Q.a0)),
   (add (add (add (mul P.a0 Q.a3) (mul P.a1 Q.a2)) (mul P.a2 Q.a1)) (mul P.a3 Q.a0)),
   (add (add (add (add (mul P.a0 Q.a4) (mul P.a1 Q.a3)) (mul P.a2 Q.a2)) (mul P.a3 Q.a1)) (mul P.a4 Q.a0)),
   (add (add (add (add (add (mul P.a0 Q.a5) (mul P.a1 Q.a4)) (mul P.a2 Q.a3)) (mul P.a3 Q.a2)) (mul P.a4 Q.a1)) (mul P.a5 Q.a0)),
   (add (add (add (add (add (add (mul P.a0 Q.a6) (mul P.a1 Q.a5)) (mul P.a2 Q.a4)) (mul P.a3 Q.a3)) (mul P.a4 Q.a2)) (mul P.a5 Q.a1)) (mul P.a6 Q.a0))⟩
def all (B : Seven Bool) : Bool :=
  B.a0 && B.a1 && B.a2 && B.a3 && B.a4 && B.a5 && B.a6
def same (P Q : Seven Row) := (zip Row.same P Q).all
def scalar (a : ℝ) : Seven ℝ := ⟨a,0,0,0,0,0,0⟩
def time : Seven ℝ := ⟨0,1,0,0,0,0,0⟩
def plus : Seven ℝ → Seven ℝ → Seven ℝ := zip (·+·) (R:=ℝ) (S:=ℝ)
def minus : Seven ℝ → Seven ℝ → Seven ℝ := zip (·-·) (R:=ℝ) (S:=ℝ)
def times := product (·+·) (·*·) (R:=ℝ)
def eval (P : Seven ℝ) (t : ℝ) :=
  P.a0+P.a1*t+P.a2*t^2+P.a3*t^3+P.a4*t^4+P.a5*t^5+P.a6*t^6
lemma eq_of_same {P Q : Seven Row} (h : P.same Q=true) (x : ℝ) :
    P.map (Row.read x)=Q.map (Row.read x) := by
  simp only [same,zip,all,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  apply Seven.ext
  · exact Row.equal h₀ x
  · exact Row.equal h₁ x
  · exact Row.equal h₂ x
  · exact Row.equal h₃ x
  · exact Row.equal h₄ x
  · exact Row.equal h₅ x
  · exact Row.equal h₆ x
lemma eval_ct (P : Seven ℝ) : Continuous P.eval := by unfold eval;fun_prop
@[simp] lemma at_zero (P : Seven ℝ) : P.eval 0=P.a0 := by simp [eval]
@[simp] lemma eval_scalar (a t : ℝ) : (scalar a).eval t=a := by simp [scalar,eval]
@[simp] lemma eval_time (t : ℝ) : time.eval t=t := by simp [time,eval]
lemma eval_plus (P Q : Seven ℝ) (t : ℝ) : (P.plus Q).eval t=P.eval t+Q.eval t := by
  simp only [eval,plus,zip];ring
lemma eval_minus (P Q : Seven ℝ) (t : ℝ) : (P.minus Q).eval t=P.eval t-Q.eval t := by
  simp only [eval,minus,zip];ring
end Seven

end PL01.Family.TwoQuery.Slate.Expansion
