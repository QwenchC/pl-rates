import Papers.SpireAnalytic
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

lemma branch_origin (hn : 2≤N) (hk : k<N) (w : Word (free N k)) :
    Stage (initial N) (pieceArc k w (initialPt N k) (initial N)) :=
  (init_local (N:=N) (by omega)).start hn w (proper hk).bright

lemma local_start (hn : 2≤N) (hk : k<N) (w : Word (free N k)) :
    localNext k w (initialPt N k)=initial N := (branch_origin hn hk w).update0 (by omega) k

lemma zero_step (hn : 2≤N) (hr : Local B) (hy : ∀ i∈free N k,0<Y i) :
    stepSlot k ((0,B),Y)=initial N := by
  exact (hr.start hn (sorted (free N k) Y) hy).update0 (by omega) k

lemma zero_sys (hn : 2≤N) (hr : Local B) (hy : ∀ i∈free N k,0<Y i) (hk : k<N) :
    system k ((0,B),Y)=((0,B),Y) := by
  have e := zero_step hn hr hy
  unfold system
  dsimp only
  rw [e]
  have hg : Saddle.bind (free N k) (arc k ((0,B),Y) (initial N)).gap Y=Y := by
    unfold arc
    simp only [matrix_initial]
    have he := (proper hk).fixed Y hy
    exact congrArg Prod.snd he
  rw [hg,table_initial,matrix_initial,origin]
  simp

lemma agree (e : State N) (h : ∀ i∈free N k,0<e.2 i) (d : Decr e.2 w₀.val) (hn : 0<N) :
    system k e=localSys k w₀ e := by
  have he (b : Slot N) : pieceArc k w₀ e b=arc k e b := branch_eq (share_pos hn) d h _ _
  have h₁ : localNext k w₀ e=stepSlot k e := by rw [localNext,he];rfl
  simp only [localSys,system,h₁,he]

lemma chosen (hk : k<N) :
    Selection sector (system k) (localSys k) (initialPt N k) := by
  unfold initialPt
  apply sectors
  have ht : ContinuousAt (fun e : State N => e.2) (initialPt N k) := continuousAt_snd
  filter_upwards [ht.eventually (bright_near (proper hk).bright)] with e h j d
  exact agree e h d (by omega)

lemma fixed (hn : 2≤N) (hk : k<N) : system k (initialPt N k)=initialPt N k :=
  zero_sys hn (init_local (by omega)) (proper hk).bright hk

end PL01.Family.Coin.Fixed.Core.Star
