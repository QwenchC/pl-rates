import Family.Schedule
/-! Finite sets of unit tangents for a prescribed sequence of acute turns. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Schedule
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {U V : Set E} {x y b e : E} {α c w d r h : ℝ} {l : List ℝ}

def level (κ : Param) := max 0 (cone κ)
lemma level_nn (κ : Param) : 0 ≤ level κ := le_max_left ..
lemma level_cone (κ : Param) : cone κ ≤ level κ := le_max_right ..
lemma level_lt (κ : Param) : level κ < 1 := by
  rw [level,cone,max_lt_iff]
  refine ⟨zero_lt_one,?_⟩
  split_ifs with hm
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [hm,κ.ha]
  exact zero_lt_one

structure Patch (α : ℝ) (V : Set E) (b : E) : Prop where
  north : b ∈ V
  unit : ∀ y ∈ V, ‖y‖=1
  tilt : ∀ y ∈ V, √α ≤ ⟪b,y⟫
  pair : ∀ x ∈ V, ∀ y ∈ V, α ≤ ⟪x,y⟫

def Ready (V : Set E) (C : ℝ → ℝ) (x : E) : List ℝ → Prop
  | [] => x ∈ V
  | h::t => x ∈ V ∧ ∃ y : E, ⟪x,y⟫=C h ∧ Forward V (x-C h • y) ∧ Ready V C y t

namespace Ready
variable {C : ℝ → ℝ}
lemma mem (H : Ready V C x l) : x ∈ V := by
  cases l with
  | nil => exact H
  | cons => exact H.1

lemma expand (H : Ready V C x l) (hb : b ∈ V) (he : ∀ y ∈ V, ⟪e,y⟫=0)
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Ready (insert (p • x+q • b+r • e) V) C x l := by
  let a := p • x+q • b+r • e
  suffices hn : ∀ t : List ℝ, ∀ v : E, Ready V C v t → Ready (insert a V) C v t from hn l x H
  intro t
  induction t with
  | nil => exact fun _ hv => Set.mem_insert_of_mem _ hv
  | cons h t ih =>
    intro v hv
    obtain ⟨h0,u,heq,hh,hu⟩ := hv
    refine ⟨Set.mem_insert_of_mem _ h0,u,heq,?_,ih u hu⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|hy
    · have hn : ⟪v-C h • u,e⟫=0 := by
        rw [real_inner_comm,inner_sub_right,real_inner_smul_right,he _ h0,he _ hu.mem];ring
      unfold a
      rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
        real_inner_smul_right,hn,mul_zero,add_zero]
      exact add_nonneg (mul_nonneg hp (hh _ H.mem)) (mul_nonneg hq (hh _ hb))
    exact hh y hy

end Ready

namespace Patch

lemma insert_of (P : Patch α V b) (hn : ‖x‖=1) (ht : ⟪b,x⟫=√α)
    (ha : α < 1) (hp : ∀ y ∈ V, α ≤ ⟪x,y⟫) : Patch α (insert x V) b where
  north := Set.mem_insert_of_mem _ P.north
  unit y hy := (Set.mem_insert_iff.mp hy).elim (fun he => he.symm ▸ hn) (P.unit y)
  tilt y hy := (Set.mem_insert_iff.mp hy).elim (fun he => he.symm ▸ ht.ge) (P.tilt y)
  pair u hu v hv := by
    rcases Set.mem_insert_iff.mp hu with e|hu
    · subst u
      rcases Set.mem_insert_iff.mp hv with e|hv
      · rw [e,real_inner_self_eq_norm_sq,hn,one_pow];exact ha.le
      exact hp _ hv
    rcases Set.mem_insert_iff.mp hv with e|hv
    · rw [e,real_inner_comm];exact hp _ hu
    exact P.pair _ hu _ hv

lemma extend (P : Patch α V b) (hx : x ∈ V) (hbx : ⟪b,x⟫=√α) (he : ∀ y ∈ V, ⟪e,y⟫=0)
    (hen : ‖e‖=1) (ha : 0 ≤ α) (ha' : α < 1) (hc : c ∈ Icc α 1) :
    ∃ p : ℝ, 0 ≤ p ∧ ∃ q : ℝ, 0 ≤ q ∧ ∃ r : ℝ, let y := p • x+q • b+r • e
      Patch α (insert y V) b ∧ ⟪b,y⟫=√α ∧ ⟪y,x⟫=c ∧ Forward (insert y V) (y-c • x) := by
  let p := (c-α)/(1-α)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr ha'.le)
  have hp' : p ≤ 1 := by
    unfold p
    rw [div_le_iff₀ (sub_pos.mpr ha')]
    linarith only [hc.2]
  have h1 := sub_nonneg.mpr hp'
  have h2 := Real.sqrt_nonneg α
  have h3 := Real.sq_sqrt ha
  have ep : p*(1-α)=c-α := div_mul_cancel₀ _ (sub_pos.mpr ha').ne'
  let q := (1-p)*√α
  let r := √((1-α)*(1-p^2))
  have er : r^2=(1-α)*(1-p^2) := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr ha'.le) (by nlinarith))
  have hq : 0 ≤ q := mul_nonneg h1 h2
  refine ⟨p,hp,q,hq,r,?_⟩
  intro y
  have hy (v : E) (hv : v ∈ V) : ⟪y,v⟫=p*⟪x,v⟫+q*⟪b,v⟫ := by
    unfold y
    rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
      he _ hv,mul_zero,add_zero]
  have ey : ⟪b,y⟫=√α := by
    rw [real_inner_comm,hy _ P.north,real_inner_comm b x,hbx,real_inner_self_eq_norm_sq,P.unit _ P.north]
    unfold q;ring
  have eyx : ⟪y,x⟫=c := by
    rw [hy _ hx,hbx,real_inner_self_eq_norm_sq,P.unit _ hx]
    unfold q
    linear_combination ep + (1-p)*h3
  have en : ‖y‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq]
    have hy' : ⟪e,y⟫=r := by
      unfold y
      rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
        real_inner_smul_right,he _ hx,he _ P.north,real_inner_self_eq_norm_sq,hen]
      ring
    calc
      _ = p*⟪y,x⟫+q*⟪b,y⟫+r*⟪e,y⟫ := by
        conv_lhs => arg 2; unfold y
        rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
          real_inner_smul_right,real_inner_comm b y,real_inner_comm e y]
      _ = _ := by
        rw [eyx,ey,hy']
        unfold q
        linear_combination er + (1-p)*h3 - p*ep
  have hi (v : E) (hv : v ∈ V) : p*⟪x,v⟫+(1-p)*α ≤ ⟪y,v⟫ := by
    rw [hy v hv]
    refine add_le_add le_rfl ?_
    unfold q
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [h3,mul_le_mul_of_nonneg_left (P.tilt v hv) h2]) h1
  refine ⟨P.insert_of en ey ha' (fun v hv => ?_),ey,eyx,?_⟩
  · linarith only [hi v hv,mul_le_mul_of_nonneg_left (P.pair _ hx _ hv) hp]
  intro v hv
  rw [inner_sub_left,real_inner_smul_left]
  rcases Set.mem_insert_iff.mp hv with eq|hv
  · rw [eq,real_inner_self_eq_norm_sq,en,real_inner_comm,eyx]
    nlinarith only [hc.2,hc.1,ha]
  have hj := real_inner_le_norm x v
  rw [P.unit _ hx,P.unit _ hv,one_mul] at hj
  have hm := mul_nonneg (mul_nonneg h1 ha) (sub_nonneg.mpr hj)
  linarith only [hi _ hv,hm,congrArg (fun a => a*⟪x,v⟫) ep]

end Patch

#print axioms Patch.extend
end PL01.Family.Schedule
