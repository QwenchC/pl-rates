import Papers.SlateExpr
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}
variable {L₀ : Frame A} {M N : ℂ → ℂ} {f₀ g₀ : ℝ}

def Grid.sum (A : Grid) (V : ℕ → Jet) : ℕ → Jet
  | 0 => A.nat 0
  | n+1 => A.add (A.sum V n) (V n)
lemma Link.sum {V : ℕ → Jet} {W : ℂ → ℕ → ℂ} {R : ℕ → ℝ}
    (h : ∀ i< n,Link L₀ (V i) (fun t => W t i) (R i)) :
    Link L₀ (A.sum V n) (fun t => ∑ i∈range n,W t i) (∑ i∈range n,R i) := by
  induction n with
  | zero =>
    simp only [sum_range_zero,Grid.sum]
    simpa only [Nat.cast_zero] using L₀.nat 0
  | succ n ih =>
    simp only [sum_range_succ,Grid.sum]
    exact (ih (fun _ hi => h _ (Nat.lt_succ_of_lt hi))).add (h _ (Nat.lt_succ_self n))

def extend {α : Type*} [Zero α] (v : Fin n → α) (i : ℕ) := if h : i< n then v ⟨i,h⟩ else 0
@[simp] lemma extend_fin {α : Type*} [Zero α] (v : Fin n → α) (i : Fin n) :
    Slate.extend v i.val=v i := by simp [Slate.extend]

def args {α : Type*} [Zero α] (s : α) (v : Fin n → α) : ℕ → α
  | 0 => s
  | i+1 => Slate.extend v i

lemma norm_ext (x : Fin n → ℂ) (i : ℕ) : ‖Slate.extend x i‖≤‖x‖ := by
  rw [Slate.extend]
  split
  · exact norm_le_pi_norm _ _
  simp

lemma diff_ext {V : ℂ → Fin n → ℂ} (h : DifferentiableAt ℂ V t) (i : ℕ) :
    DifferentiableAt ℂ (fun s => Slate.extend (V s) i) t := by
  by_cases hi : i< n
  · simp only [Slate.extend,hi,dite_true]
    exact differentiableAt_pi.mp h _
  simp only [Slate.extend,hi,dite_false]
  exact differentiableAt_const _

end PL01.Family.TwoQuery.Slate
