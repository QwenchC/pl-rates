import Papers.FlintBounds
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

namespace Tail
variable (D₀ : Tail K)

def atStep (δ x : ℝ) := fly (K.mat δ) δ (group N k) (D₀.start δ) x
def head (δ : ℝ) := freq (K.mat δ) (group N k) (D₀.start δ).t
def alt (δ : ℝ) := bend (K.mat δ) (group N k) (D₀.start δ).t
def slope (δ : ℝ) := aimed (K.mat δ) (group N k) (D₀.start δ)
def left (δ x : ℝ) := cc (δ*D₀.head δ) x+δ*D₀.alt δ*cs (δ*D₀.head δ) x
def right (δ x : ℝ) := cs (δ*D₀.head δ) x+D₀.alt δ*ss δ (D₀.head δ) x
def one (δ x : ℝ) := D₀.left δ (D₀.span δ)-D₀.left δ x
def two (δ x : ℝ) := D₀.right δ (D₀.span δ)-D₀.right δ x
def det (δ x y : ℝ) := D₀.one δ x*D₀.two δ y-D₀.two δ x*D₀.one δ y
def leg (δ x : ℝ) := (K.row δ).path-(D₀.atStep δ x).path

lemma coeff_eq (δ x : ℝ) (i : Ix N) :
    (D₀.atStep δ x).path i=(D₀.start δ).path i+
      (D₀.start δ).v i*D₀.left δ x+δ*(D₀.slope δ i)*D₀.right δ x := by
  simp only [atStep,fly,moment,left,right,head,alt,slope]
  ring

lemma leg_eq (he : K.row δ=D₀.atStep δ (D₀.span δ)) (x : ℝ) (i : Ix N) :
    D₀.leg δ x i = D₀.one δ x*(D₀.start δ).v i+δ*D₀.two δ x*(D₀.slope δ i) := by
  rw [leg,Pi.sub_apply,he,coeff_eq,coeff_eq,one,two]
  ring

lemma base_det (a b : ℝ) :
    D₀.det 0 (D₀.span 0*a) (D₀.span 0*b)=
      D₀.span 0^3*(1-a)*(1-b)*(b-a)/2 := by
  simp only [det,one,two,left,right,zero_mul,cc_flat,cs_flat,ss_flat,mul_zero]
  ring

lemma axis0 : Axis (K.mat 0) (group N k) (D₀.start 0).t := by
  have hn := K.hn
  have hk := K.hk
  rw [K.matrix0,D₀.speed]
  apply diag_axis (share_pos K.npos)
  · let q : Ix N := ⟨k,by omega⟩
    exact ⟨q,Finset.mem_sdiff.mpr ⟨mem_univ _,fun h => (free_mem.mp h).1 rfl⟩⟩
  obtain ⟨j,hj⟩ := exists_free hn k
  intro he
  exact (Finset.mem_sdiff.mp (he.symm ▸ mem_univ j : j∈group N k)).2 hj

lemma head_cda : ContDiffAt ℝ ω D₀.head 0 := freq_cda K.mat_cda D₀.smooth.t D₀.axis0
lemma alt_cda : ContDiffAt ℝ ω D₀.alt 0 :=
  (D₀.head_cda.pow 2).neg.mul D₀.smooth.t
lemma slope_cda (j : Ix N) : ContDiffAt ℝ ω (fun t => D₀.slope t j) 0 :=
  aimed_cda K.mat_cda D₀.smooth D₀.axis0 j
end Tail

end PL01.Family.Coin.Fixed.Core.Star.Fair
