import Family.Latitude
/-! Building the directions backwards using one spare coordinate per prescribed step. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Schedule
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {U V : Set E} {x y b e : E} {α c w d r h : ℝ} {l : List ℝ}

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n+2))

variable {n : ℕ}

def ax (i : Fin (n+2)) : Space n := EuclideanSpace.single i 1

lemma ax_unit (i : Fin (n+2)) : ‖ax i‖=1 := by rw [ax,EuclideanSpace.single,PiLp.norm_single,norm_one]
lemma ax_dot (i j : Fin (n+2)) (h : i ≠ j) : ⟪ax i,ax j⟫=0 := by
  rw [ax,ax,EuclideanSpace.inner_single_left,EuclideanSpace.single,PiLp.single_apply,ite_eq_right h,mul_zero]

lemma initial (ha : 0 ≤ α) (ha' : α < 1) (hb : ‖b‖=1) (he : ‖e‖=1) (hbe : ⟪b,e⟫=0) :
    let v := √α • b + √(1-α) • e
    Patch α {v,b} b ∧ ⟪b,v⟫=√α := by
  intro v
  have ht := Real.sqrt_le_one.mpr ha'.le
  have hh : ⟪b,v⟫=√α := by
    unfold v
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hb,real_inner_smul_right,hbe]
    ring
  have hn : ‖v‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    unfold v
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hbe,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,
      Real.sq_sqrt ha,Real.sq_sqrt (sub_nonneg.mpr ha'.le),hb,he]
    ring
  have h0 : Patch α {b} b := by
    constructor
    · simp
    · simpa using hb
    · simpa [real_inner_self_eq_norm_sq,hb] using ht
    · simpa [real_inner_self_eq_norm_sq,hb] using ha'.le
  refine ⟨h0.insert_of hn hh ha' ?_,hh⟩
  intro u hu
  rw [Set.mem_singleton_iff.mp hu,real_inner_comm,hh]
  nlinarith only [Real.sq_sqrt ha,Real.sqrt_nonneg α,ht]

def spare (t : ℕ) (V : Set (Space n)) :=
  ∀ i : Fin (n+2), t+2 ≤ i.val → ∀ v ∈ V, ⟪ax i,v⟫=0

lemma directions (ha : 0 ≤ α) (ha' : α < 1) {C : ℝ → ℝ}
    (hc : ∀ a ∈ l, C a ∈ Icc α 1) (hl : l.length ≤ n) :
    ∃ (V : Set (Space n)) (v : Space n),
      Patch α V (ax 0) ∧ ⟪ax 0,v⟫=√α ∧ Ready V C v l ∧ spare l.length V := by
  induction l with
  | nil =>
    let i : Fin (n+2) := ⟨1,by omega⟩
    have hi : (0:Fin (n+2)) ≠ i := by intro h;have hh := congrArg Fin.val h;norm_num [i] at hh
    let b : Space n := ax 0
    let e := ax i
    let v := √α • b+√(1-α) • e
    obtain ⟨P,ht⟩ := initial ha ha' (ax_unit 0) (ax_unit i) (ax_dot _ _ hi)
    refine ⟨{v,b},v,P,ht,Set.mem_insert _ _,?_⟩
    intro j hj u hu
    have h0 : j ≠ 0 := by intro he;subst j;norm_num at hj
    have h1 : j ≠ i := by intro he;subst j;norm_num [i] at hj
    rcases Set.mem_insert_iff.mp hu with he|he
    · rw [he]
      unfold v b e
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,ax_dot _ _ h0,ax_dot _ _ h1]
      ring
    rw [Set.mem_singleton_iff.mp he];exact ax_dot _ _ h0
  | cons h t ih =>
    rw [List.length_cons] at hl
    obtain ⟨V,x,P,hx,H,hV⟩ := ih (fun a h => hc _ (List.mem_cons_of_mem _ h)) (by omega)
    let i : Fin (n+2) := ⟨t.length+2,by omega⟩
    obtain ⟨p,hp,q,hq,r,P',hy,hc',hf⟩ :=
      P.extend H.mem hx (hV i le_rfl) (ax_unit i) ha ha' (hc h List.mem_cons_self)
    let y := p • x+q • ax 0+r • ax i
    refine ⟨insert y V,y,P',hy,⟨Set.mem_insert _ _,x,hc',hf,
      H.expand P.north (hV i le_rfl) hp hq⟩,?_⟩
    intro j hj u hu
    rw [List.length_cons] at hj
    have hji : j ≠ i := by
      intro h
      subst j
      change t.length+1+2 ≤ t.length+2 at hj
      omega
    have hs := hV j (by omega)
    rcases Set.mem_insert_iff.mp hu with he|he
    · rw [he]
      unfold y
      rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
        real_inner_smul_right,hs _ H.mem,hs _ P.north,ax_dot _ _ hji]
      ring
    exact hs u he

#print axioms directions
end PL01.Family.Schedule
