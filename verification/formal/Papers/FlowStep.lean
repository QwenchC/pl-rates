import Papers.SignedLength
/-! Implicit steps on the canonical lifted graph retain their dual supporting vector. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Flow
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a m t s u v r b x y : ℝ} {F : Smooth E} {S : Set (Site E)}
variable {P Q : ℕ → E × ℝ} {i j n : ℕ}

structure Link (m t : ℝ) (K : Set (E × ℝ)) (u v : E × ℝ) : Prop where
  at_v : v ∈ K
  witness : ∃ g, u.1-v.1=t • g ∧ Support K m v g

variable {K : Set (E × ℝ)}
structure Process (a m t : ℝ) (K : Set (E × ℝ)) (P : ℕ → E × ℝ) : Prop
    extends Descent a m t P where
  initial : P 0 ∈ K
  link : ∀ i, Link m t K (P i) (P (i+1))

lemma advance (ha : 0 < a) (hm : m ≤ 1/2)
    (hl : Strong F (-m/(1-m))) (hp : PL F (a/(1+a)))
    {u : E × ℝ} (hu : u ∈ above F m) (n : ℕ) :
    ∃ v ∈ above F m, Next a m (time n) u v ∧ Link m (time n) (above F m) u v := by
  let t := time n
  have ht : 0 < t := time_pos n
  have ht' : t < 1 := time_lt n
  obtain ⟨J⟩ := Inverse.exists_inv F (sub_pos.mpr ht') (sub_lt_self 1 ht)
  let x := J.P u.1
  have he : u.1-(x-F.g x) = t • F.g x := by
    have h : x-u.1=(1-t) • F.g x := J.center _
    rw [sub_smul,one_smul] at h
    rw [show u.1-(x-F.g x)=F.g x-(x-u.1) by abel,h]
    abel
  refine ⟨_,seed F m x,?_,seed F m x,F.g x,he,tangent hm hl x⟩
  let v := (sample F x).lift m
  have e : u.1-v.1=t • F.g x := he
  have h := (tangent hm hl x).weak hu
  change energy m v + ⟪F.g x,u.1-v.1⟫ - m/2*‖u.1-v.1‖^2 ≤ _ at h
  rw [e,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    abs_of_pos ht,mul_pow] at h
  change energy m v + ‖v.1-u.1‖^2/(2*t) ≤ factor a m t * energy m u
  rw [norm_sub_rev,e,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    show (t*‖F.g x‖)^2/(2*t)=t*‖F.g x‖^2/2 by field_simp]
  refine descent_calc ha hm ht ht' ?_ ?_
  · linarith only [h]
  · have hpl := hp x
    field_simp at hpl
    rw [show v=(sample F x).lift m from rfl,Site.energy_lift]
    simp only [Site.rest,sample]
    linarith only [hpl]


lemma construct (ha : 0 < a) (hm : m ≤ 1/2)
    (h : Realizes F (a/(1+a)) (-m/(1-m)) S) {z : Site E} (hz : z ∈ S) (n : ℕ) :
    ∃ P, Process a m (time n) (above F m) P ∧ P 0=z.lift m := by
  have H := necessary ha hm h
  let K := above F m
  have hs (u : K) : ∃ v : K, Next a m (time n) u.val v.val ∧ Link m (time n) K u.val v.val := by
    obtain ⟨v,hv,he,hf⟩ := advance ha hm h.1 h.2.1 u.property n
    exact ⟨⟨v,hv⟩,he,hf⟩
  choose f hf using hs
  let r : ℕ → K := Nat.rec ⟨z.lift m,H.first z hz⟩ (fun _ u => f u)
  exact ⟨fun k => (r k).val,⟨⟨ha,hm,time_pos n,time_lt n,fun k => H.nn _ (r k).property,
    fun k => (hf (r k)).1⟩,(r 0).property,fun i => (hf (r i)).2⟩,rfl⟩

omit [CompleteSpace E] in
lemma Process.mem (H : Process a m t K P) (i : ℕ) : P i ∈ K := by
  cases i with
  | zero => exact H.initial
  | succ j => exact (H.link j).at_v

end PL01.Family.Interp.Flow
