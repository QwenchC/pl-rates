import Papers.ShoalPanel
import Papers.SpireSolution
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

def panel (k : ℕ) (D M : Mat N) : Panel N := (M,gap k D M)
def issue (k : ℕ) (B : Slot N) : Panel N := panel k (table B) (matrix B)
def raw (e : State N) : Inp N := ((matrix e.1.2,e.1.1),e.2)

lemma raised (he : system k e=source N k δ) :
    supply (share N) (free N k) (raw e)=arrange (δ,issue k e.1.2) := by
  obtain ⟨hd,hb,_⟩ := read_system he
  have h := congrArg Prod.snd he
  simp only [system,source,←hb,add_eq_right,sub_eq_zero] at h
  refine Prod.ext ?_ ?_
  · change (matrix e.1.2,e.1.1)=(matrix e.1.2,δ)
    rw [hd]
  exact h

lemma same_row (R : Device N k) (hk : k<N) (w : Word (free N k)) :
    ∀ᶠ e : State N in 𝓝 (initialPt N k), ∀ δ, Decr e.2 w.val → system k e=source N k δ →
      R.row (arrange (δ,issue k e.1.2))=pieceArc k w e e.1.2 := by
  have ht : ContDiffAt ℝ ω (fun e : State N => e.1.2) (initialPt N k) := by fun_prop
  have hm := matrix_cda ht (init_local (N:=N) (by omega)).pos
  have hc : ContinuousAt raw (initialPt N k) := by
    have hv := hm.continuousAt
    unfold raw
    fun_prop
  have hb : raw (initialPt N k)=refPt (share N) (origin N k) := by
    simp [raw,initialPt,refPt,matrix_initial,seed]
  have hL := hc.tendsto
  rw [hb] at hL
  filter_upwards [hL.eventually R.proof.left,actual hk] with e he h δ d eq
  rw [Solver.row,←raised eq,he]
  exact (branch_eq (share_pos (by omega)) d h.2.2.2.1 _ _).symm

structure Couple (N k : ℕ) extends Germ N k where
  test : Device N k
  fits : ∀ᶠ δ in 𝓝[>] (0:ℝ), test.row (arrange (δ,issue k (block δ)))=row δ

theorem couple (hn : 2≤N) (hk : k<N) : Nonempty (Couple N k) := by
  obtain ⟨R⟩ := init_device hk
  obtain ⟨w,e,_,he,hc,h⟩ := analytic_system hn hk
  let v := fun t => pieceArc k w (e t) (e t).1.2
  have ht : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 (initialPt N k)) := by
    rw [←he];exact hc.continuousAt.continuousWithinAt.tendsto
  have hv : Varies v 0 := by
    have ha := local_arc hn hk w
    rw [←he] at ha
    exact ⟨ha.t.comp (f:=e) 0 hc,fun i => (ha.v i).comp (f:=e) 0 hc,
      fun i => (ha.d i).comp (f:=e) 0 hc,ha.L.comp (f:=e) 0 hc,ha.len.comp (f:=e) 0 hc,
      fun i => (ha.path i).comp (f:=e) 0 hc,fun i => (ha.gap i).comp (f:=e) 0 hc,
      fun i => (ha.first i).comp (f:=e) 0 hc,fun i j => (ha.second i j).comp (f:=e) 0 hc⟩
  refine ⟨⟨⟨fun t => (e t).1.2,v,hn,hk,hc.fst.snd,hv,by rw [he];rfl,
    by unfold v;rw [he];exact branch_origin hn hk w,?_⟩,R,?_⟩⟩
  · filter_upwards [ht.eventually (point_near hn hk w),h,self_mem_nhdsWithin] with x a b c
    exact a _ (mem_Ioi.mp c) b.1 b.2
  filter_upwards [ht.eventually (same_row R hk w),h] with x a b
  exact a _ b.1 b.2

end PL01.Family.Coin.Fixed.Core.Star
