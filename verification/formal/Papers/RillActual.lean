import Papers.RillVector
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

lemma Near.reval (hx : Near X x) (h : x=y) : Near X y := h ▸ hx
lemma Near.also (hx : Near X x) (h : X=Y) : Near Y x := h ▸ hx
lemma Lim.also (hx : Lim X) (h : X=Y) : Lim Y := h ▸ hx

lemma Near.plus (hx : Near X x) (hy : Near Y 0) : Near (X+Y) x := by
  simpa only [add_zero] using hx.add hy
lemma Near.minus (hx : Near X x) (hy : Near Y 0) : Near (X-Y) x := by
  simpa only [sub_zero] using hx.sub hy

lemma Near.of_sq (hx : Near (X^2) (x^2)) (h : 0≤X) (hr : 0≤x) : Near X x := by
  have h₁ := hx.lim.of_sq (le_refl (X^2))
  exact h₁.near.reval ((sq_eq_sq₀ (h₁.near.nn h) hr).mp ((h₁.near.pow 2).uniq hx))

lemma vec_seq {k : ℕ → ℝ} (f g : ∀ n,E n) :
    (fun n => k n • f n) ⬝ g=ofSeq k*(f ⬝ g) :=
  lift_eq (u:=fun n => ⟪k n • f n,g n⟫) (v:=fun n => k n*⟪f n,g n⟫)
    (fun _ => real_inner_smul_left _ _ _)

lemma dot_seq {k : ℕ → ℝ} (f g : ∀ n,E n) :
    f ⬝ (fun n => k n • g n)=ofSeq k*(f ⬝ g) := by rw [dot_sym,vec_seq,dot_sym g]

lemma smul_left (t : ℝ) (f g : ∀ n,E n) : (t • f) ⬝ g=(t:ℝ*)*(f ⬝ g) :=
  vec_seq (k:=fun _ => t) f g
lemma smul_right (t : ℝ) (f g : ∀ n,E n) : f ⬝ (t • g)=(t:ℝ*)*(f ⬝ g) :=
  dot_seq (k:=fun _ => t) f g

lemma norm_sub (f g : ∀ n,E n) :
    len (f-g)^2=len f^2+len g^2-2*(f ⬝ g) := by
  rw [←dot_sq,sub_dot,dot_sub,dot_sub,dot_sym g f,dot_sq,dot_sq]
  ring

lemma Lim.from_dot (h : Lim (f ⬝ f)) : Lim (len f) := h.of_sq (dot_sq _).ge
lemma Lim.scale_vec (h : Lim X) (k : Lim (len f)) : Lim (len (X ◂ f)) := by
  apply Lim.from_dot
  rw [dot_vec,vec_dot]
  exact h.mul (h.mul (k.dot k))
lemma Lim.plus_vec (h : Lim (len f)) (k : Lim (len g)) : Lim (len (f+g)) := by
  apply Lim.from_dot
  rw [dot_add,add_dot,add_dot]
  exact ((h.dot h).add (h.dot k)).add ((k.dot h).add (k.dot k))

lemma Lim.minus_vec (h : Lim (len f)) (k : Lim (len g)) : Lim (len (f-g)) := by
  apply Lim.from_dot
  rw [dot_sub,sub_dot,sub_dot]
  exact ((h.dot h).sub (h.dot k)).sub ((k.dot h).sub (k.dot k))

end PL01.Family.Coin.Noise.OracleGame.Micro
