import Family.IPLength
/-! Sampling by the first crossing of each prescribed level with an error allowance. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}
variable {ι : Type*} {d : ι → Site E} {X : ι → ℝ → E}
variable {t : ℝ}
namespace Descent
variable {P : ℕ → E × ℝ} (H : Descent a m t P)
omit [InnerProductSpace ℝ E] [CompleteSpace E]

def cut (u : ℝ) := Nat.find (H.hit (max u 0) (le_max_right u 0))

lemma cut_spec {u : ℝ} (hu : 0 ≤ u) :
    rad a m (P (H.cut u)) ≤ u*rad a m (P 0)+t := by
  have h := Nat.find_spec (H.hit (max u 0) (le_max_right u 0))
  change rad a m (P (H.cut u)) ≤ max u 0*rad a m (P 0)+t at h
  rwa [max_eq_left hu] at h

lemma minimal {u : ℝ} (hu : 0 ≤ u) {j : ℕ}
    (hj : rad a m (P j) ≤ u*rad a m (P 0)+t) :
    H.cut u ≤ j := by
  apply Nat.find_min'
  rwa [max_eq_left hu]

lemma cut_one : H.cut 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply H.minimal zero_le_one
  rw [one_mul]
  exact le_add_of_nonneg_right H.ht.le

lemma cut_anti {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : H.cut v ≤ H.cut u :=
  H.minimal (hu.trans hv) ((H.cut_spec hu).trans
    (add_le_add (mul_le_mul_of_nonneg_right hv (rad_nn _ _ _)) le_rfl))

lemma cut_travel {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    ‖(P (H.cut u)).1-(P (H.cut v)).1‖ ≤
       slackLength a t u v * rad a m (P 0) := by
  have ht := H.ht
  have ha := H.ha
  have hn := rad_nn a m (P 0)
  have h0 := sub_nonneg.mpr hv
  rcases (H.cut_anti hu hv).eq_or_lt with e | e
  · rw [e,sub_self,norm_zero]
    unfold slackLength
    positivity
  generalize hj : H.cut u = j at e ⊢
  cases j with
  | zero => omega
  | succ k =>
    have h1 := H.length (show H.cut v ≤ k by omega)
    have h2 : u*rad a m (P 0)+t ≤ rad a m (P k) := by
      by_contra! h
      have h3 := H.minimal hu h.le
      omega
    have h3 := H.cut_spec (hu.trans hv)
    have h4 : rad a m (P k) ≤ rad a m (P 0) := by
      clear h1 h2 hj e
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (H.piece k).1.trans ih
    have h5 := (H.piece k).2.2.trans (mul_le_mul_of_nonneg_left h4 (sqrt_nonneg _))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P k).1 _).trans ?_
    unfold slackLength
    linarith only [h1,h5,mul_nonneg ht.le hn,
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1+a*t by positivity),
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1+a*t by positivity)]
end Descent

omit [CompleteSpace E] in
lemma Rules.chain (H : Rules a m S K) (ha : 0 < a) (hm : m ≤ 0)
    (s : Site E) (hs : s ∈ S) (n : ℕ) :
    ∃ P, Descent a m (time n) P ∧ (∀ j, P j ∈ K) ∧ P 0=s.lift m := by
  have h (u : K) : ∃ v : K, Next a m (time n) u.val v.val := by
    obtain ⟨v,hv,he⟩ := H.step u.val u.property n
    exact ⟨⟨v,hv⟩,he⟩
  choose f hf using h
  let r : ℕ → K := Nat.rec ⟨s.lift m,H.first s hs⟩ (fun _ u => f u)
  exact ⟨fun k => (r k).val,⟨ha,hm,time_pos n,time_lt n,fun k => H.nn _ (r k).property,
    fun k => hf (r k)⟩,fun k => (r k).property,rfl⟩

omit [CompleteSpace E] in
lemma Rules.rough (H : Rules a m (range d) K) (ha : 0 < a) (hm : m ≤ 0) (n : ℕ) :
    ∃ X, Rough a m (time n) d X := by
  choose P hP hK h0 using fun i => H.chain ha hm (d i) (mem_range_self i) n
  let y (i : ι) (u : ℝ) := P i ((hP i).cut u)
  have hR (i : ι) : rad a m (P i 0) = (d i).radius a := by
    rw [h0,rad,Site.energy_lift,Site.radius]
  have hB (i : ι) {u : ℝ} (hu : 0 ≤ u) :
      energy m (y i u) ≤ a*(u*(d i).radius a+time n)^2/2 := by
    have h := (hP i).cut_spec hu
    rw [hR] at h
    rw [rad_energy ha (H.nn (y i u) (hK i _))]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rad_nn _ _ _) h 2) ha.le) (by norm_num)
  refine ⟨fun i u => (y i u).1,?_,?_,?_,?_,?_⟩
  · intro i
    rw [← Site.energy_lift (d i) m]
    exact H.nn _ (H.first _ (mem_range_self i))
  · intro i
    simp [y,Descent.cut_one,h0,Site.lift]
  · intro i u v hu hv _
    rw [← hR i]
    exact (hP i).cut_travel hu hv
  · intro i u hu j
    have h := (H.contact _ (mem_range_self j)).weak (show y i u ∈ K from hK i _)
    rw [Site.energy_lift] at h
    exact h.trans (hB i hu.1)
  · intro i j
    have h1 := hB i (u:=0) le_rfl
    have h2 := hB j (u:=0) le_rfl
    rw [zero_mul,zero_add] at h1 h2
    have h3 := H.nn _ (H.midpoint (y j 0) (hK j _) (y i 0) (hK i _))
    rw [energy_half] at h3
    linarith only [h1,h2,h3]

theorem walks_iff [Nonempty ι] (ha : 0 < a) (hm : m ≤ 0) (hs : 0 ≤ a+m) (d : ι → Site E) :
    (∃ F : Smooth E, Realizes F (a/(1+a)) (-m/(1-m)) (range d)) ↔
      ∃ X, Walks a m d X := by
  refine ⟨?_,fun ⟨_,h⟩ => h.sufficient ha hm hs⟩
  rw [interpolation ha (by linarith) (range_nonempty d)]
  rintro ⟨K,h⟩
  choose Y hY using h.rough ha hm
  exact rough_limit ha hm Y hY
