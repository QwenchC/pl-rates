import Papers.TraceDrift
import Family.ALaw
/-! A bounded binary tree in absolute physical time. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open Arcs (Chain)
open scoped Classical
variable [FiniteDimensional ℝ E] {A : E × ℝ} {Λ : Finset (E × ℝ)} {H : Trace P δ}

def StepLine (X : ℝ → E) (u v : ℝ) :=
  ∃ e : E, ‖e‖=1 ∧ ∀ t ∈ Icc u v, X t-X u=(t-u) • e

def StepArc (P : Arena E ι) (X : ℝ → E) (d u v : ℝ) :=
  0 < d ∧ P.a*(P.a-P.l)*v^2 ≤ d ∧
    ∃ x y, Ortho x y ∧ Fits X (stroke P.a P.l d x y) u v

def Arena.dial (P : Arena E ι) (A : E × ℝ) (δ : ℝ) := ‖A.1‖^2-2*P.l*(A.2-δ)

def Piece (P : Arena E ι) (X : ℝ → E) (δ u v : ℝ) : Prop :=
  u=v ∨ StepLine X u v ∨ ∃ A ∈ P.faces, StepArc P X (P.dial A δ) u v

def Series (P : Arena E ι) (X : ℝ → E) (δ : ℝ) :=
  ∃ t ∈ Icc 0 P.T, (∀ u ∈ Icc (0:ℝ) t, Trace.Along P.x (X u) (X t)) ∧
    Chain (Piece P X δ) (P.count+1) t P.T

lemma Trace.Stage.single (G : H.Stage a b Λ) (hh : Λ=∅) (k : ℕ) :
    Chain (Piece P H.X δ) (k+1) (H.τ a) (H.τ b) := by
  simp only [Chain]
  rcases G.toMoving.order.eq_or_lt with he|hd
  · exact .inl he
  exact .inr ⟨H.τ a,H.τ b,le_rfl,hd.le,le_rfl,Chain.refl (Piece P H.X δ) k (H.τ a),
    .inr (.inl ⟨H.V a,G.straight hh hd⟩),Chain.refl (Piece P H.X δ) k (H.τ b)⟩

theorem Trace.Stage.series (G : H.Stage a b Λ) (hs : Λ ⊆ P.faces) (k : ℕ)
    (hk : Λ.card ≤ k) : Chain (Piece P H.X δ) (k+1) (H.τ a) (H.τ b) := by
  induction k generalizing a b Λ with
  | zero => exact G.single (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)) _
  | succ k ih =>
    rcases Λ.eq_empty_or_nonempty with he|hn
    · exact G.single he _
    obtain ⟨A,hA,u,v,_,_,_,F,B,C,D⟩ := G.split hn
    have h' := (Finset.erase_subset A Λ).trans hs
    have hc : (Λ.erase A).card ≤ k := by rw [Finset.card_erase_of_mem hA];omega
    simp only [Chain]
    refine .inr ⟨H.τ u,H.τ v,F.toMoving.order,B.order,D.toMoving.order,
      ih F h' hc,?_,ih D h' hc⟩
    rcases B.order.eq_or_lt with he|hd
    · exact .inl he
    have J : H.Slide A u v := ⟨B,C,hd⟩
    exact .inr (.inr ⟨A,hs hA,J.pos,J.bound,J.curve⟩)

theorem Trace.series (H : Trace P δ) (h : H.Balanced) : Series P H.X δ := by
  obtain ⟨u,hu,Λ,hs,G,he⟩ := H.begin_move h
  have hc := G.series hs _ ((Finset.card_le_card hs).trans P.limit)
  rw [H.τT] at hc
  exact ⟨H.τ u,H.range hu,he,hc⟩

theorem relaxed (h : P.Route X 0) (hd : 0 < δ) (hlt : ‖P.y-P.x‖ < P.T) :
    ∃ Y, P.Route Y δ ∧ Series P Y δ := by
  obtain ⟨H⟩ := Dual.trace h hd hlt
  exact ⟨H.sew.X,H.sew.route,H.sew.series H.balanced⟩

end PL01.Family.Interp.Billiard
