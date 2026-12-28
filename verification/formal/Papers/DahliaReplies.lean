import Papers.DahliaRealize
import Papers.DahliaUpper
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Physical
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

open Oracle Slate
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {L μ z H h b δ : ℝ} {f : E → ℝ} {g : E → E} {x₀ : E}

/-- A deterministic history is the list of all value-gradient replies to date. -/
def logOf (f : E → ℝ) (g : E → E) (M : Alg E) : ℕ → List (ℝ × E)
  | 0 => []
  | n+1 =>
    let p := logOf f g M n
    p ++ [(f (M p),g (M p))]

def finalPoint (f : E → ℝ) (g : E → E) (M : Alg E) (n : ℕ) := M (logOf f g M n)

def reply (L z : ℝ) (r : ℝ × E) : ℝ × E := (L*r.1+z,L • r.2)

def translate (L z : ℝ) (x₀ : E) (M : Alg E) : Alg E :=
  fun s => M (s.map (reply L z))-x₀

lemma transcript (F : Smooth E) (L z : ℝ) (x₀ : E) (M : Alg E) (n : ℕ) :
    logOf (value F L z x₀) (gradient F L x₀) M n=
      (play F (translate L z x₀ M) n).map (reply L z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [logOf,play,ih]
    simp only [List.map_append,List.map_cons,List.map_nil,reply,translate,value,gradient,
      response,sub_eq_add_neg]

lemma output (F : Smooth E) (L z : ℝ) (x₀ : E) (M : Alg E) (n : ℕ) :
    value F L z x₀ (finalPoint (value F L z x₀) (gradient F L x₀) M n)-z =
      L*F.f (query F (translate L z x₀ M) n) := by
  rw [value,add_sub_cancel_right,finalPoint,transcript,← sub_eq_add_neg]
  rfl

def method (x₀ : E) (L h b δ : ℝ) : Alg E
  | [] => x₀
  | [(_,v)] => x₀-h • (L⁻¹ • v)
  | (_,v) :: (_,w) :: _ => x₀-h • (L⁻¹ • v)-b • (L⁻¹ • w)-δ • (L⁻¹ • v)

omit [CompleteSpace E] in
lemma follows (f : E → ℝ) (g : E → E) (x₀ : E) (L h b δ : ℝ) :
    finalPoint f g (method x₀ L h b δ) 2=execute g L x₀ h b δ := rfl

def affine (x₀ : E) (M : Alg E) :=
  M []=x₀ ∧ (∀ r v, ∃ s : ℝ, M [(r,v)] = x₀+s • v) ∧
  ∀ r v t w, ∃ a b : ℝ, M [(r,v),(t,w)] = x₀+a • v + b • w

omit [CompleteSpace E] in
lemma admissible (x₀ : E) (L h b δ : ℝ) : affine x₀ (method x₀ L h b δ) := by
  refine ⟨rfl,fun r v => ⟨-h*L⁻¹,?_⟩,fun r v t w => ⟨-(h+δ)*L⁻¹,-b*L⁻¹,?_⟩⟩
  · rw [method];module
  rw [method];module

omit [CompleteSpace E] in
lemma span {M : Alg E} (hm : affine x₀ M) : SpanRule (translate L z x₀ M) := by
  refine ⟨by simp [translate,hm.1],?_,?_⟩
  · intro r v
    obtain ⟨s,hs⟩ := hm.2.1 (L*r+z) (L • v)
    refine ⟨s*L,?_⟩
    simp only [translate,List.map_cons,List.map_nil,reply,hs];module
  intro r v t w
  obtain ⟨a,b,hab⟩ := hm.2.2 (L*r+z) (L • v) (L*t+z) (L • w)
  refine ⟨a*L,b*L,?_⟩
  simp only [translate,List.map_cons,List.map_nil,reply,hab];module

end PL01.Family.TwoQuery.Physical
