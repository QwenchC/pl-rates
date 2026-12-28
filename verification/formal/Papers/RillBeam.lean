import Papers.RillStart
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

def fade := ofSeq (fun i => (D.Wd i).ref.δ*√(D.s i))/D.S^2
def energy (r : ℝ) := D.step^2*D.height (D.site (bend r))
def rayTax (v : ℝ) := (W:ℝ*)*(D.fade/v)
def mark (r v : ℝ) := (M:ℝ*)*D.energy r-(W:ℝ*)*D.energy r*(D.fade*v*D.S^2)
lemma faded : Near D.fade D.g := D.speed
lemma taxLimit (hv : 0<v) :
    Near (D.rayTax v) (W*(D.g/v)) := (const W).mul (D.faded.div (const v) hv.ne')

structure Beam (r v : ℝ) where
  pos : 0<v
  ray : D.Vector
  speed : len ray^2 ≤ (K:ℝ*)*D.energy r
  wall : ∀ Y : D.Vector,D.mark r v ≤
    D.rayTax v*D.S*D.feeAt (D.site (bend r)) Y+ray ⬝ D.slope Y
  output : ∀ Y : D.Vector,D.hold Y → D.mark r v ≤
    D.rayTax v*D.S*D.gapAt (D.site (bend r)) Y+ray ⬝ Y

lemma beam (r : ℝ) (hv : 0<v) : Nonempty (D.Beam r v) := by
  let B := fun n => √(D.s n)*v
  have bp (n : ℕ) : 0<B n := mul_pos (sqrt_pos.mpr (D.sp n)) hv
  have pe : D.fade*v*D.S^2=ofSeq (fun i => (D.R i).δ*B i) := by
    have he : ofSeq (fun i => (D.R i).δ*B i)=D.step*ofSeq (fun i => √(D.s i))*v :=
      lift_eq (u:=fun i => (D.R i).δ*B i) (v:=fun i => (D.R i).δ*√(D.s i)*v) fun _ => (mul_assoc _ _ _).symm
    rw [he]
    change D.step*ofSeq (fun i => √(D.s i))/D.S^2*v*D.S^2=_
    have := D.Spos
    field_simp
  have qe : D.rayTax v*D.S=ofSeq (fun i => W*((D.R i).δ/B i)) := by
    apply lift_eq (u:=fun i => W*((D.R i).δ*√(D.s i)/D.s i^2/v)*D.s i)
    intro i
    have := D.sp i
    dsimp [B]
    field_simp
    rw [sq_sqrt this.le]
  have h : ∀ᶠ i in net, (D.R i).δ*B i≤1 := by
    have he := (D.faded.lim.mul (const v).lim).small' ((D.Sn.pow 2).reval (by norm_num))
    rw [pe] at he
    exact ofSeq_le_ofSeq.mp (he.lt one zero_lt_one).le
  let cond := fun i Z => Window (D.R i) (D.site (bend r) i) Z ((D.R i).δ*B i) ((D.R i).δ/B i)
  have ex (i : ℕ) : ∃ Z, (D.R i).δ*B i≤1 → cond i Z := by
    by_cases e : (D.R i).δ*B i≤1
    · obtain ⟨Z,hZ⟩ := window (D.ref i) (D.site (bend r) i) (bp i) e
      exact ⟨Z,fun _ => hZ⟩
    exact ⟨0,fun he => (e he).elim⟩
  choose Z hZ using ex
  refine ⟨hv,Z,?_,?_,?_⟩
  · exact ofSeq_le_ofSeq.mpr (h.mono fun i hi => (hZ i hi).speed)
  · intro Y
    rw [mark,pe,qe]
    exact ofSeq_le_ofSeq.mpr (h.mono fun i hi => (hZ i hi).wall (Y i))
  intro Y hY
  rw [mark,pe,qe]
  exact ofSeq_le_ofSeq.mpr (h.mono fun i hi => (hZ i hi).output (Y i) (hY i))
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
