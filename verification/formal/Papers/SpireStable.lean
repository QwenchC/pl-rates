import Papers.SpireActual
import Papers.SpireEquations
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

lemma certified (hn : 2≤N) (hk : k<N) :
    ∀ᶠ e : State N in 𝓝 (initialPt N k),
      ∀ δ : ℝ, 0<δ → system k e=source N k δ →
      Priced (matrix e.1.2) δ (gap k (table e.1.2) (matrix e.1.2)) (arc k e e.1.2) := by
  filter_upwards [actual hk] with e h δ hd he
  obtain ⟨h₁,_,h₃⟩ := read_system he
  obtain ⟨hL,hr,_,_,hp⟩ := h
  have hs := matrix_symm e.1.2.1 e.1.2.2.1
  change symm (matrix e.1.2) at hs
  rw [h₁] at hL
  refine ⟨hd,hs,⟨_,hL⟩,?_,?_,?_⟩
  · funext i
    by_cases hi : i∈free N k
    · exact h₃ _ hi
    have c := congrFun (gap_pin k (table e.1.2) (matrix e.1.2)) i
    rw [pin,ite_eq_right hi] at c
    exact (hL.keep hs (Finset.mem_sdiff.mpr ⟨mem_univ _,hi⟩)).trans c
  · intro h
    obtain ⟨i,hi⟩ := exists_free hn k
    exact (hp i hi).ne' (congrFun h i)
  rw [hr.eq]
  exact hr.pos

set_option maxHeartbeats 1200000
lemma local_arc (hn : 2≤N) (hk : k<N) (w : Word (free N k)) :
    Varies (fun e : State N => pieceArc k w e e.1.2) (initialPt N k) :=
  arc_cda (x₀:=initialPt N k) (X:=fun e => e.1.1) (P:=fun e => e.1.2) (Y:=fun e => e.2)
    k (by omega) hk (by fun_prop) rfl (by fun_prop) rfl (by fun_prop) rfl w

lemma point_near (hn : 2≤N) (hk : k<N) (w : Word (free N k)) :
    ∀ᶠ e : State N in 𝓝 (initialPt N k), ∀ δ : ℝ, 0<δ → Decr e.2 w.val →
      system k e=source N k δ → Point k δ e.1.2 (pieceArc k w e e.1.2) := by
  have H := branch_origin hn hk w
  have hs := startT_cda k (x₀:=initialPt N k) (P:=fun e => e.1.2) (X:=fun e => e.1.1)
    (by fun_prop) (by fun_prop) (local_arc hn hk w) H rfl
  have ht : 0< startT k (initialPt N k).1.1 (initialPt N k).1.2
      (pieceArc k w (initialPt N k) (initialPt N k).1.2) := by
    simp [initialPt,startT]
  filter_upwards [certified hn hk,actual hk,hs.continuousAt.eventually (lt_mem_nhds ht)] with
    e h h₁ h₂ δ hd d he
  have eq : pieceArc k w e e.1.2=arc k e e.1.2 :=
    branch_eq (share_pos (by omega)) d h₁.2.2.2.1 _ _
  obtain ⟨h₃,h₄,_⟩ := read_system he
  refine ⟨h₁.2.1,h₁.2.2.1,?_,?_,?_⟩
  · rw [←h₃];exact h₂
  · rw [eq,←h₃];exact h₄
  · rw [eq];exact h δ hd he

end PL01.Family.Coin.Fixed.Core.Star
