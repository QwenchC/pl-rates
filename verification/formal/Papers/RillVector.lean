import Papers.RillLimited
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y z w r s u v h η θ ε δ γ α μ τ : ℝ}
  {X Y Z U T R P Q J H B L : ℝ*}
variable {E : ℕ → Type} [∀ n,NormedAddCommGroup (E n)] [∀ n,InnerProductSpace ℝ (E n)]
  {f g l₁ l₂ : ∀ n,E n}

def vec (X : ℝ*) (f : ∀ n,E n) : ∀ n,E n := fun n => (ofSeq_surjective X).choose n • f n
def dot (f g : ∀ n,E n) := ofSeq fun n => ⟪f n,g n⟫
def len (f : ∀ n,E n) := ofSeq fun n => ‖f n‖

scoped infixl:72 " ⬝ " => dot
scoped infixr:73 " ◂ " => vec

lemma lift_eq {u v : ℕ → ℝ} (h : ∀ n, u n=v n) : ofSeq u=ofSeq v :=
  congrArg ofSeq (funext h)

lemma lift_le {u v : ℕ → ℝ} (h : ∀ n, u n≤v n) : ofSeq u≤ofSeq v :=
  ofSeq_le_ofSeq.mpr (Eventually.of_forall h)

lemma dot_sym (f g : ∀ n,E n) : f ⬝ g=g ⬝ f :=
  lift_eq fun _ => real_inner_comm _ _

lemma dot_add (f g l : ∀ n,E n) : (f+g) ⬝ l=f ⬝ l+g ⬝ l :=
  lift_eq (u:=fun n => ⟪f n+g n,l n⟫) (v:=fun n => ⟪f n,l n⟫+⟪g n,l n⟫)
    fun _ => inner_add_left _ _ _

lemma add_dot (f g l : ∀ n,E n) : f ⬝ (g+l)=f ⬝ g+f ⬝ l := by
  rw [dot_sym,dot_add,dot_sym g,dot_sym l]

lemma dot_sub (f g l : ∀ n,E n) : (f-g) ⬝ l=f ⬝ l-g ⬝ l :=
  lift_eq (u:=fun n => ⟪f n-g n,l n⟫) (v:=fun n => ⟪f n,l n⟫-⟪g n,l n⟫)
    fun _ => inner_sub_left _ _ _

lemma sub_dot (f g l : ∀ n,E n) : f ⬝ (g-l)=f ⬝ g-f ⬝ l := by
  rw [dot_sym,dot_sub,dot_sym g,dot_sym l]

lemma dot_vec (X : ℝ*) (f g : ∀ n,E n) : (X ◂ f) ⬝ g=X*(f ⬝ g) := by
  let a := (ofSeq_surjective X).choose
  have h := lift_eq (u:=fun n => ⟪a n • f n,g n⟫) (v:=fun n => a n*⟪f n,g n⟫)
    (fun _ => real_inner_smul_left _ _ _)
  change (X ◂ f) ⬝ g=ofSeq a*(f ⬝ g) at h
  rwa [show ofSeq a=X from (ofSeq_surjective X).choose_spec] at h

lemma vec_dot (X : ℝ*) (f g : ∀ n,E n) : f ⬝ (X ◂ g)=X*(f ⬝ g) := by
  rw [dot_sym,dot_vec,dot_sym g]

lemma dot_sq (f : ∀ n,E n) : f ⬝ f=len f^2 :=
  lift_eq (u:=fun i => ⟪f i,f i⟫) (v:=fun i => ‖f i‖^2) fun _ => real_inner_self_eq_norm_sq _

omit [∀ n,InnerProductSpace ℝ (E n)] in
lemma len_nn (f : ∀ n,E n) : 0≤len f :=
  lift_le (u:=fun _ => 0) (v:=fun n => ‖f n‖) fun _ => norm_nonneg _

lemma dot_nn (f : ∀ n,E n) : 0≤f ⬝ f := by rw [dot_sq];exact sq_nonneg _

lemma dot_le (f g : ∀ n,E n) : |f ⬝ g|≤len f*len g :=
  lift_le (u:=fun n => |⟪f n,g n⟫|) (v:=fun n => ‖f n‖*‖g n‖) fun _ =>
    abs_real_inner_le_norm _ _

lemma Lim.dot (hf : Lim (len f)) (hg : Lim (len g)) : Lim (f ⬝ g) :=
  (hf.mul hg).of_abs (dot_le _ _)

end PL01.Family.Coin.Noise.OracleGame.Micro
