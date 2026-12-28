import Papers.FlowCompare
import Papers.FlowTime
import Family.ALimit
/-! Stack all implicit discretizations of one datum on a single filter. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Flow
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a m t s u v r b x y : ℝ} {F : Smooth E} {S : Set (Site E)}
variable {P Q : ℕ → E × ℝ} {i j n : ℕ}
variable {K : Set (E × ℝ)} {z : Site E}

def mesh := Ultrafilter.of (atTop : Filter ℕ)
abbrev grid := (mesh : Filter ℕ)
abbrev square := grid ×ˢ grid
lemma zero : Tendsto time grid (𝓝 0) := time_lim.mono_left (Ultrafilter.of_le _)

structure Stack (a m : ℝ) (z : Site E) (K : Set (E × ℝ)) where
  path : ℕ → ℕ → E × ℝ
  step : ∀ n, Process a m (time n) K (path n)
  start : ∀ n, path n 0=z.lift m

namespace Stack
variable (D : Stack a m z K)
omit [CompleteSpace E]

def tick (u : ℝ) (n : ℕ) := (D.step n).toDescent.cut u
def elapsed (u : ℝ) (n : ℕ) : ℝ := D.tick u n * time n
def entry (u : ℝ) (n : ℕ) := D.path n (D.tick u n)
def atLevel (u : ℝ) (n : ℕ) := (D.entry u n).1

lemma age (hu : 0 < u) : ∃ t, Tendsto (D.elapsed u) grid (𝓝 t) := by
  refine ⟨_,Arcs.ultralimit (F:=mesh) (f:=D.elapsed u)
    (isCompact_Icc (a:=0) (b:=1/(u^2*rate a)+1)) (Eventually.of_forall fun n => ?_)⟩
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (time_pos n).le,(D.step n).toDescent.clock hu⟩

lemma error (u : ℝ) (i j : ℕ) :
    ‖D.atLevel u i-D.atLevel u j‖^4 ≤
      exp (4*(D.elapsed u i+D.elapsed u j))*(4*z.rest^2)*
        ((D.elapsed u i-D.elapsed u j)^2+D.elapsed u i*time i+D.elapsed u j*time j) := by
  have he := (D.step i).estimate (D.step j) ((D.start i).trans (D.start j).symm)
    (D.tick u i) (D.tick u j)
  rw [D.start i,Site.energy_lift] at he
  exact he

lemma cauchy_pos (hu : 0 < u) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ij : ℕ × ℕ in square, ‖D.atLevel u ij.1-D.atLevel u ij.2‖ < r := by
  obtain ⟨t,ht⟩ := D.age hu
  have hx : Tendsto (fun p : ℕ × ℕ => D.elapsed u p.1) square (𝓝 t) := ht.comp tendsto_fst
  have hy : Tendsto (fun p : ℕ × ℕ => D.elapsed u p.2) square (𝓝 t) := ht.comp tendsto_snd
  have ht' : Tendsto (fun p : ℕ × ℕ => time p.1) square (𝓝 0) := zero.comp tendsto_fst
  have hs' : Tendsto (fun p : ℕ × ℕ => time p.2) square (𝓝 0) := zero.comp tendsto_snd
  have he := ((((hx.add hy).const_mul 4).rexp).mul_const (4*z.rest^2)).mul
    ((((hx.sub hy).pow 2).add (hx.mul ht')).add (hy.mul hs'))
  simp only [sub_self,zero_pow (by decide : 2≠0),mul_zero,add_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (pow_pos hr 4))] with p hp
  exact lt_of_pow_lt_pow_left₀ 4 hr.le ((D.error u p.1 p.2).trans_lt hp)

lemma reach (hu : 0 ≤ u) (hv : u ≤ v) (n : ℕ) :
    ‖D.atLevel u n-D.atLevel v n‖ ≤ stretch a (time n) u v * z.radius a := by
  have he := (D.step n).toDescent.cut_travel hu hv
  rw [D.start n,rad,Site.energy_lift] at he
  exact he

end Stack

end PL01.Family.Interp.Flow
