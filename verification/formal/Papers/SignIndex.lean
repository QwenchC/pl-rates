import Papers.JumpLog
import Papers.SignFar
import Papers.SignSum
/-! Sturm--Tarski comparison using coefficients only. No real-root isolation is assumed. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}

def rootsOf (p : ℝ[X]) := p.roots.toFinset
def index (p q : ℝ[X]) := ∑ x ∈ rootsOf p, jump p q x
def votes (p q : ℝ[X]) := ∑ x ∈ rootsOf p, hue q x

lemma index_log (p q : ℝ[X]) : index p (derivative p*q)=2*votes p q := by
  by_cases hp : p=0
  · simp [hp,votes,index,rootsOf]
  rw [index,votes,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => logarithm _ _ _ hp ?_
  exact (mem_roots hp).mp (Multiset.mem_toFinset.mp hx)

lemma index_move (hc : 0<a) (p q r : ℝ[X]) : index p (C a*q+r*p)=index p q :=
  Finset.sum_congr rfl fun _ _ => jump_move hc _ _ _ _

lemma elsewhere (h : x ∉ rootsOf p) (hp : p≠0) : eval x p≠0 :=
  fun e => h (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr e))

lemma index_extend (q : ℝ[X]) {S : Finset ℝ} (h : rootsOf p ⊆ S) (hp : p≠0) :
    index p q=∑ x ∈ S, jump p q x :=
  Finset.sum_subset h fun _ _ hz => jump_zero (elsewhere hz hp) q

lemma total (hp : p≠0) (S : Finset ℝ) (h : ∀ x, x ∉ S → swing p x=0) :
    ∑ x ∈ S, swing p x=tint p.leadingCoeff*(1-(-1)^p.natDegree) := by
  have he : ∀ᶠ t in atTop, ∀ z∈S, z ≤ t :=
    (eventually_all_finset _).mpr fun _ _ => eventually_ge_atTop _
  have hf : ∀ᶠ t in atBot, ∀ z∈S, t < z :=
    (eventually_all_finset _).mpr fun _ _ => eventually_lt_atBot _
  obtain ⟨x,hx,hu⟩ := (he.and (large p)).exists
  obtain ⟨y,hy,hv⟩ := (hf.and (small p)).exists
  have hn : tint p.leadingCoeff ≠ 0 := mt tint_eq.mp (mt leadingCoeff_eq_zero.mp hp)
  have e (t : ℝ) (ht : hue p t ≠ 0) : edge p (𝓝[>] t)=hue p t :=
    edge_eq ((steady (mt tint_eq.mpr ht)).filter_mono nhdsWithin_le_nhds)
  have h1 : (∑ z∈S, if z≤x then swing p z else 0)=∑ z∈S, swing p z :=
    Finset.sum_congr rfl fun z hz => ite_eq_left (hx z hz)
  have h2 : (∑ z∈S, if z≤y then swing p z else 0)=0 :=
    Finset.sum_eq_zero fun z hz => ite_eq_right (hy z hz).not_ge
  have hl := (fixed _ S h).apply_eq_of_preconnectedSpace x y
  rw [offset,offset,h1,h2,e x (by rwa [hu]),
    e y (by rw [hv];exact mul_ne_zero hn (pow_ne_zero _ (by norm_num))),hu,hv] at hl
  linarith

lemma index_pair (hp : p≠0) (hq : q≠0) :
    index p q+index q p=tint p.leadingCoeff*tint q.leadingCoeff*
      (1-(-1)^(p.natDegree+q.natDegree)) := by
  let S := rootsOf p ∪ rootsOf q
  rw [index_extend q (S:=S) Finset.subset_union_left hp,
    index_extend p (S:=S) Finset.subset_union_right hq,← Finset.sum_add_distrib,
    ← tint_mul,← leadingCoeff_mul,← natDegree_mul hp hq,← total (mul_ne_zero hp hq) S]
  · exact Finset.sum_congr rfl fun _ _ => jump_pair hp hq _
  intro x hx
  simp only [S,Finset.mem_union,not_or] at hx
  apply swing_zero
  rw [eval_mul]
  exact mul_ne_zero (elsewhere hx.1 hp) (elsewhere hx.2 hq)

end PL01.Family.RealSigns
