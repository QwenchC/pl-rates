import Family.Assemble
/-! Complete criterion for exact multiplication of sharp factors for arbitrary real schedules. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Schedule
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {U V : Set E} {x y b e : E} {α c w d r h : ℝ} {l : List ℝ}

lemma gain_zero (κ : Param) : gain κ 0=1 := by norm_num [gain]

lemma short_case (H : ∀ h ∈ l, Short κ h) : product κ l ∈ scores.{0} κ l := by
  obtain ⟨F,x,hp,hl,hn,_,hx,he⟩ := short_sharp H
  exact ⟨Space l.length,inferInstance,inferInstance,inferInstance,F,x,hp,hl,hn,hx,
    (eq_div_iff hx.ne').mpr he.symm⟩

lemma large_case (H : ∀ h ∈ l, h ≠ 0 → Large κ h) : product κ l ∈ scores.{0} κ l := by
  let F := quad Plane (le_of_lt zero_lt_one : (0:ℝ) ≤ 1) le_rfl
  have hx : 0 < F.f axes.e := by
    change 0 < (1:ℝ)/2*‖axes.e‖^2
    rw [axes.en];norm_num
  refine ⟨Plane,inferInstance,inferInstance,inferInstance,F,axes.e,
    quad_pl _ _ κ.pl_lt.le,strong_quad _ _ (κ.lower_le.le.trans κ.pl_lt.le),?_,hx,?_⟩
  · intro u
    change 0 ≤ (1:ℝ)/2*‖u‖^2
    positivity
  apply (eq_div_iff hx.ne').mpr
  suffices hh : ∀ x : Plane, F.f (run F x l) = product κ l*F.f x from (hh _).symm
  induction l with
  | nil => intro x;rw [run,empty_product,one_mul]
  | cons a t ih =>
    intro x
    have he : gain κ a=(1-a*1)^2 := by
      by_cases ha : a=0
      · rw [ha,gain_zero];ring
      rw [(H a List.mem_cons_self ha).gain_eq,mul_one]
    rw [run,ih (fun s hs => H s (List.mem_cons_of_mem _ hs)),cons_product,he,
      show F.f (step F a x)=(1-a*1)^2*F.f x from quad_step _ _ _ _]
    ring

lemma repeated_case (hh : 0 < h) (H : ∀ t ∈ l, t ≠ 0 → h=t) :
    product κ l ∈ scores.{0} κ l := by
  obtain ⟨F,x,hp,hl,hn,_,hx,he⟩ := (normalized_rate.{0} κ hh).sharp
  refine ⟨Plane,inferInstance,inferInstance,inferInstance,F,x,hp,hl,hn,hx,?_⟩
  apply (eq_div_iff hx.ne').mpr
  suffices hf : ∀ n : ℕ, F.f (run F ((step F h)^[n] x) l) = product κ l*(gain κ h^n*F.f x) by
    simpa only [pow_zero,one_mul,Function.iterate_zero_apply] using (hf 0).symm
  induction l with
  | nil =>
    intro n
    rw [run,empty_product,one_mul,gain,ite_eq_right hh.not_ge,he]
  | cons a t ih =>
    intro n
    have ht := ih (fun s hs => H s (List.mem_cons_of_mem _ hs))
    rw [run,cons_product]
    by_cases ha : a=0
    · rw [ha,gain_zero,one_mul,show step F 0= id by funext v;simp [step],id_eq,ht]
    rw [← H a List.mem_cons_self ha,← Function.iterate_succ_apply' (step F h),ht,pow_succ]
    ring

lemma sufficient (h : Compatible κ l) : product κ l ∈ scores.{0} κ l := by
  by_cases H : ∀ h ∈ l, Short κ h
  · exact short_case H
  push Not at H
  obtain ⟨t,ht,hh⟩ := H
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hh ⟨le_rfl,by linarith only [critical_zero_pos κ]⟩
  have h1 (s : ℝ) (hs : s ∈ l) (hs' : s ≠ 0) : Large κ t ∧ Large κ s ∨ t=s := by
    rcases (equal_iff κ ht0 hs').mp (h t ht ht0 s hs hs') with e|e
    · exact (hh ⟨e.1.1.le,e.1.2⟩).elim
    exact e
  by_cases hl : Large κ t
  · apply large_case
    intro s hs hs'
    exact (h1 s hs hs').elim (fun H => H.2) (fun e => e ▸ hl)
  have hp : 0 < t := lt_of_le_of_ne (le_of_not_gt (fun he => hl (.inl he))) (Ne.symm ht0)
  exact repeated_case hp (fun s hs hs' => (h1 s hs hs').resolve_left (fun e => hl e.1))

theorem classification (κ : Param) (l : List ℝ) :
    worst κ l=product κ l ↔ Compatible κ l := by
  refine ⟨necessary,fun H => le_antisymm (worst_le κ l) ?_⟩
  exact (greatest κ l).2 (sufficient H)

theorem product_iff (κ : Param) (l : List ℝ) :
    worst κ l=product κ l ↔
    ∀ h ∈ l, h ≠ 0 → ∀ s ∈ l, s ≠ 0 →
      (Small κ h ∧ Small κ s) ∨ (Large κ h ∧ Large κ s) ∨ h=s := by
  rw [classification]
  exact ⟨fun H h hh ht s hs st => (equal_iff κ ht st).mp (H h hh ht s hs st),
    fun H h hh ht s hs st => (equal_iff κ ht st).mpr (H h hh ht s hs st)⟩

#print axioms classification
#print axioms product_iff
end PL01.Family.Schedule
