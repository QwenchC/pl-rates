import Papers.OneOmission
/-! Interpolate scalar data on consecutive unit intervals. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c T K h ε δ r d x y : ℝ} {i j k n : ℕ}

def line (A : ℕ → ℝ) (i : ℕ) (s : ℝ) := A i+(s-i)*(A (i+1)-A i)

def blend (A : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0,_ => A 0
  | n+1,s => if s≤(n:ℝ) then blend A n s else line A n s

lemma blend_tip (A : ℕ → ℝ) (n : ℕ) : blend A n n=A n := by
  cases n with
  | zero => simp [blend]
  | succ n =>
    rw [blend,ite_eq_right (by push_cast;linarith : ¬(↑(n+1:ℕ):ℝ) ≤ n),line]
    push_cast;ring

lemma blend_cont (A : ℕ → ℝ) (n : ℕ) : Continuous (blend A n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    rw [show blend A (n+1)=(fun s => if s ≤ (n:ℝ) then blend A n s else line A n s) from
      funext fun s => by rw [blend]]
    apply Continuous.if_le ih (show Continuous (line A n) by unfold line;fun_prop)
      continuous_id continuous_const
    intro r hr
    change r=(n:ℝ) at hr
    subst r;simp [line,blend_tip]

lemma blend_at (A : ℕ → ℝ) (hi : i ≤ n) : blend A n i=A i := by
  induction n,hi using Nat.le_induction with
  | base => exact blend_tip _ _
  | succ n hn ih => rw [blend,ite_eq_left (show (i:ℝ) ≤ n by exact_mod_cast hn),ih]

lemma blend_on (A : ℕ → ℝ) (hi : i<n) (ht : t ∈ Icc (i:ℝ) (i+1)) :
    blend A n t=line A i t := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blend]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · subst n
      split
      · next h =>
        have he := le_antisymm h ht.1
        rw [he,blend_tip];simp [line]
      rfl
    rw [ite_eq_left (ht.2.trans (by exact_mod_cast e : (i:ℝ)+1 ≤ n))]
    exact ih e

lemma blend_delta (A : ℕ → ℝ) (hi : i<n) (hs : s ∈ Icc (i:ℝ) (i+1))
    (ht : t ∈ Icc (i:ℝ) (i+1)) :
    blend A n t-blend A n s=(t-s)*(A (i+1)-A i) := by
  rw [blend_on A hi ht,blend_on A hi hs,line,line];ring

lemma concatenate {Q : ℝ → ℝ → Prop}
    (refl : ∀ s, Q s s) (trans : ∀ u v w, Q u v → Q v w → Q u w)
    (h : ∀ i, i<n → ∀ s t : ℝ, i ≤ s → s ≤ t → t ≤ i+1 → Q s t)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ n) : Q s t := by
  induction n generalizing s t with
  | zero =>
    rw [Nat.cast_zero] at ht
    rw [show s=t by linarith];exact refl _
  | succ n ih =>
    have hi {s t : ℝ} := ih (s:=s) (t:=t) (fun i h' => h i (by omega))
    push_cast at ht
    rcases le_total t n with he|he
    · exact hi hs hst he
    rcases le_total (n:ℝ) s with hf|hf
    · exact h n (by omega) _ _ hf hst ht
    exact trans _ _ _ (hi hs hf le_rfl) (h n (by omega) _ _ le_rfl he ht)

end PL01.Family.Interp.PlaneTest
