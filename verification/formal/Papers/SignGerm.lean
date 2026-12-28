import Papers.ArcZero
/-! One-variable signs. Only the ring order and eventual equalities enter the decision test. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}

def tint (x : ℝ) := if x=0 then (0:ℝ) else if 0<x then 1 else -1

@[simp] lemma tint_zero : tint 0=0 := by simp [tint]
lemma tint_pos (h : 0<x) : tint x=1 := by simp [tint,h,h.ne']
lemma tint_neg (h : x<0) : tint x= -1 := by simp [tint,h.ne,h.not_gt]
@[simp] lemma tint_eq : tint x=0 ↔ x=0 := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [tint_neg h,h.ne]
  · simp [h]
  simp [tint_pos h,h.ne']

lemma tint_cases (x : ℝ) : tint x=0 ∨ tint x=1 ∨ tint x= -1 := by
  unfold tint;split_ifs <;> simp

lemma tint_mul (x y : ℝ) : tint (x*y)=tint x*tint y := by
  rcases lt_trichotomy x 0 with h|h|h <;> rcases lt_trichotomy y 0 with k|k|k
  all_goals first | rw [h];simp | rw [k];simp | skip
  · rw [tint_neg h,tint_neg k,tint_pos (mul_pos_of_neg_of_neg h k)];ring
  · rw [tint_neg h,tint_pos k,tint_neg (mul_neg_of_neg_of_pos h k)];ring
  · rw [tint_pos h,tint_neg k,tint_neg (mul_neg_of_pos_of_neg h k)];ring
  rw [tint_pos h,tint_pos k,tint_pos (mul_pos h k)];ring

lemma tint_pow (x : ℝ) (n : ℕ) : tint (x^n)=tint x^n := by
  induction n with
  | zero => simp [tint_pos (by norm_num : (0:ℝ)<1)]
  | succ n ih => rw [pow_succ,tint_mul,ih,pow_succ]

def hue (p : ℝ[X]) (t : ℝ) := tint (eval t p)
def edge (p : ℝ[X]) (L : Filter ℝ) := limUnder L (hue p)

lemma steady (h : eval x p ≠ 0) : ∀ᶠ t in 𝓝 x, hue p t=hue p x := by
  have he : Tendsto (fun t => eval t p) (𝓝 x) (𝓝 (eval x p)) := p.continuous.tendsto x
  rcases h.lt_or_gt with u|u
  · exact (he.eventually (gt_mem_nhds u)).mono fun _ z => (tint_neg z).trans (tint_neg u).symm
  exact (he.eventually (lt_mem_nhds u)).mono fun _ z => (tint_pos z).trans (tint_pos u).symm

lemma edge_eq [L.NeBot] (h : ∀ᶠ t in L, hue p t=a) : edge p L=a :=
  (tendsto_const_nhds.congr' (EventuallyEq.symm h)).limUnder_eq

lemma edge_mp (h : ∀ᶠ t in L, hue p t=hue q t) : edge p L=edge q L :=
  by unfold edge limUnder;rw [map_congr h]

lemma side [L.NeBot] (hl : L ≤ 𝓝 x) (hs : ∀ᶠ t in L, tint (t-x)=a) (p : ℝ[X]) :
    ∀ᶠ t in L, hue p t=edge p L := by
  by_cases hp : p=0
  · subst p
    have he : ∀ᶠ t in L, hue 0 t=0 := by simp [hue]
    rwa [edge_eq he]
  obtain ⟨q,hq,hne⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp x
  have hi : eval x q≠0 := fun e => hne (dvd_iff_isRoot.mpr e)
  have he : ∀ᶠ t in L, hue p t=a^(rootMultiplicity x p)*hue q x := by
    filter_upwards [hs,(steady hi).filter_mono hl] with t ht hu
    conv_lhs => rw [hue,hq,eval_mul,eval_pow,eval_sub,eval_X,eval_C,tint_mul,tint_pow,ht]
    exact congrArg (_*·) hu
  rwa [edge_eq he]

lemma after (p : ℝ[X]) (x : ℝ) : ∀ᶠ t in 𝓝[>] x, hue p t=edge p (𝓝[>] x) :=
  side (L:=𝓝[>] x) nhdsWithin_le_nhds (a:=1) (Eventually.mono self_mem_nhdsWithin fun _ h =>
    tint_pos (sub_pos.mpr h)) p

lemma before (p : ℝ[X]) (x : ℝ) : ∀ᶠ t in 𝓝[<] x, hue p t=edge p (𝓝[<] x) :=
  side (L:=𝓝[<] x) nhdsWithin_le_nhds (a:= -1) (Eventually.mono self_mem_nhdsWithin fun _ h =>
    tint_neg (sub_neg.mpr h)) p

end PL01.Family.RealSigns
