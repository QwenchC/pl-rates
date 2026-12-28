import Family.Advance
/-! A single objective realizes every step in a prescribed finite short schedule. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Schedule
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {U V : Set E} {x y b e : E} {α c w d r h : ℝ} {l : List ℝ}

variable {a z : Knot E} {K : Set (E × ℝ)}

def follows [CompleteSpace E] (κ : Param) (U : Set E) (a : Knot E) (K : Set (E × ℝ))
    (F : Smooth E) : Prop :=
  ∀ v : Knot E, v.contact κ K → Forward U (v.slope κ-a.slope κ) →
    F.g v.pt=v.grad ∧ F.f v.pt=v.value κ

lemma go_forward {p q r : E} (h : Forward U (p-q)) (h' : Forward U (q-r)) :
    Forward U (p-r) := by
  intro v hv
  rw [show p-r=(p-q)+(q-r) by abel,inner_add_left]
  exact add_nonneg (h _ hv) (h' _ hv)

lemma own {p : E} (V : Set E) : Forward V (p-p) :=
  fun _ _ => by rw [sub_self,inner_zero_left]

variable [CompleteSpace E]

lemma assemble (P : Patch (level κ) V b) (H : ∀ h ∈ l, Short κ h)
    (hv : Ready V (cosine κ) a.t l) (hw : 0 < a.w) :
    ∃ (z : Knot E) (K : Set (E × ℝ)), Segment κ (fan V) a z K ∧ z.w=0 ∧
      ∀ F : Smooth E, follows κ (fan V) a K F →
        F.f (run F a.pt l)=product κ l*a.value κ := by
  induction l generalizing a with
  | nil =>
    obtain ⟨K,hK⟩ := Knot.straight P.sector (P.mem_fan hv.mem) hw zero_le_one
    refine ⟨_,K,hK,zero_mul _,?_⟩
    intro F hF
    rw [run,empty_product,one_mul]
    exact (hF a hK.left (own _)).2
  | cons h t ih =>
    obtain ⟨ha,y,he,hf,hy⟩ := hv
    obtain ⟨u,L,htu,hu,s,hs,heq⟩ := advance P (H _ List.mem_cons_self) ha hy.mem hw he hf
    obtain ⟨z,K,m,hz,hm⟩ := ih (fun v hh => H _ (List.mem_cons_of_mem _ hh))
      (a:=u) (htu.symm ▸ hy) hu
    refine ⟨z,L ∪ K,s.join m,hz,?_⟩
    intro F hF
    have ht : follows κ (fan V) u K F :=
      fun v hv hfw => hF v (s.right_contact m hv hfw) (go_forward hfw s.forward)
    have hg := (hF a (s.join m).left (own _)).1
    rw [run,step,hg,hs,hm F ht,heq,cons_product]
    ring

lemma objective_follows (P : Sector κ U) (s : Segment κ U a z K) (hz : z.w=0) :
    follows κ U a K (s.trace P hz).objective := by
  intro v hv _
  exact (s.trace P hz).at_score_min (k:=v.data) (g:=v.grad) hv.1 hv.2

lemma construct (P : Patch (level κ) V b) (H : ∀ h ∈ l, Short κ h)
    (hv : Ready V (cosine κ) x l) :
    ∃ (F : Smooth E) (y : E), PL F κ.p ∧ Strong F κ.lower ∧ (∀ v, 0 ≤ F.f v) ∧
      (∃ v, F.f v=0) ∧ 0 < F.f y ∧ F.f (run F y l)=product κ l*F.f y := by
  let a : Knot E := ⟨0,1,x⟩
  obtain ⟨z,K,s,hz,he⟩ := assemble P H (a:=a) hv zero_lt_one
  let T := s.trace P.sector hz
  have ht := objective_follows P.sector s hz
  have h0 := (ht a s.left (own _)).2
  refine ⟨T.objective,a.pt,T.objective_pl,T.objective_lower,T.objective_nn,
    ⟨_,T.zero_at_end (k:=z.data) s.right.1 hz⟩,?_,?_⟩
  · change 0 < (s.trace P.sector hz).objective.f a.pt
    rw [h0,Knot.value_eq a κ (P.unit _ hv.mem)]
    change 0 < (1:ℝ)^2*(1/(2*κ.a)+1/2)
    have hu := κ.ha
    positivity
  · exact (he T.objective ht).trans (congrArg (fun r => product κ l*r) h0.symm)

theorem short_sharp (H : ∀ h ∈ l, Short κ h) :
    ∃ (F : Smooth (Space l.length)) (y : Space l.length),
      PL F κ.p ∧ Strong F κ.lower ∧ (∀ v, 0 ≤ F.f v) ∧
      (∃ v, F.f v=0) ∧ 0 < F.f y ∧ F.f (run F y l)=product κ l*F.f y := by
  obtain ⟨V,x,P,_,hx,_⟩ := directions (level_nn κ) (level_lt κ) (l:=l)
    (C:=cosine κ) (fun h hh => cos_range (H h hh)) le_rfl
  exact construct P H hx

#print axioms short_sharp
end PL01.Family.Schedule
