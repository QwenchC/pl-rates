import Family.Zoom
/-! Lagged gradients on every maximizing trajectory. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Ultra
universe u
open UniformSpace

variable {p ℓ : ℝ}

variable {κ : Param} {N j : ℕ}

def opt (κ : Param) : ℕ → Point
  | 0 => .start
  | n+1 => let v := opt κ n
           v.shift v.grad (-(1+κ.d))

lemma opt_run (κ : Param) (D : Model.{u} p ℓ) (n : ℕ) :
    (opt κ n).run D = (step D.F (1+κ.d))^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [opt,Point.shift,Point.run,ih,Function.iterate_succ_apply',step,neg_smul,sub_eq_add_neg]

lemma opt_offset {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (κ : Param) (F : Smooth E) (x : E) (n : ℕ) :
    x+(opt κ n).offset F x=(step F (1+κ.d))^[n] x := by
  induction n with
  | zero => simp only [opt,Point.offset,add_zero,Function.iterate_zero_apply]
  | succ n ih =>
    simp only [opt,Point.shift,Point.offset,← add_assoc,ih,Function.iterate_succ_apply',step,
      neg_smul,sub_eq_add_neg]

lemma opt_sharp (κ : Param) :
    ∃ D : Model.{0} κ.p κ.lower, ∀ n, (opt κ n).val D=κ.Q^n := by
  obtain ⟨F,x,hp,hl,hn,_,hx,hh⟩ := (zig κ).sharp
  refine ⟨reduce hp hl hn (Real.sqrt_pos.mpr hx) (Real.sq_sqrt hx.le).symm,?_⟩
  intro n
  rw [Point.reduce_val,opt_offset]
  exact (div_eq_iff hx.ne').mpr (hh n)

lemma inhabited (κ : Param) : Nonempty (Model.{0} κ.p κ.lower) :=
  (opt_sharp κ).nonempty

lemma opt_bound (κ : Param) (D : Model.{u} κ.p κ.lower) (n : ℕ) :
    (opt κ n).val D ≤ κ.Q^n := by
  have h : D.F.f ((step D.F (1+κ.d))^[n] 0) ≤ κ.Q^n*D.F.f 0 :=
    (zig κ).exact_rate.upper D.F D.pl D.lower D.nn 0 n
  rw [Point.val,opt_run]
  rwa [D.start,mul_one] at h

theorem opt_worst (κ : Param) (n : ℕ) : Point.worst.{0} κ.p κ.lower (opt κ n)=κ.Q^n := by
  obtain ⟨D,hd⟩ := opt_sharp κ
  obtain ⟨E,he⟩ := ((opt κ n).attain (inhabited κ)).1
  exact le_antisymm (he.symm.le.trans (opt_bound κ E n)) ((hd n).symm.le.trans ((opt κ n).bounded D))

def X (κ : Param) (D : Model.{u} κ.p κ.lower) (n : ℕ) := (opt κ n).run D
def Hit (κ : Param) (D : Model.{u} κ.p κ.lower) (n : ℕ) := D.F.f (X κ D n)=κ.Q^n

variable {D : Model.{u} κ.p κ.lower}

lemma X_succ (κ : Param) (D : Model.{u} κ.p κ.lower) (n : ℕ) :
    X κ D (n+1)=step D.F (1+κ.d) (X κ D n) := by
  rw [X,X,opt_run,opt_run,Function.iterate_succ_apply']

lemma Hit.previous (h : Hit κ D (N+1)) : Hit κ D N := by
  apply le_antisymm (opt_bound κ D N)
  apply le_of_mul_le_mul_left _ κ.Qpos
  rw [← pow_succ',← show D.F.f (X κ D (N+1))=κ.Q^(N+1) from h,X_succ]
  exact κ.star_bound D.pl D.lower D.nn _

lemma Hit.back (h : Hit κ D N) (hj : j ≤ N) : Hit κ D j := by
  induction N,hj using Nat.le_induction with
  | base => exact h
  | succ N _ ih => exact ih h.previous

lemma Hit.tie (h : Hit κ D N) (hj : j < N) : Tight κ D.F (X κ D j) (X κ D (j+1)) := by
  have a : D.F.f (X κ D j) = κ.Q^j := h.back hj.le
  have b : D.F.f (X κ D (j+1)) = κ.Q^(j+1) := h.back hj
  exact ⟨D.pl,D.lower,D.nn,a.symm ▸ pow_pos κ.Qpos j,X_succ κ D j,by rw [a,b,pow_succ']⟩

lemma Hit.period (h : Hit κ D N) (hj : j+2 ≤ N) :
    D.F.g (X κ D (j+2))=κ.Q • D.F.g (X κ D j) :=
  (h.tie (show j < N by omega)).rigidity (h.tie hj)

lemma Hit.even (h : Hit κ D N) (s : ℕ) (hj : j+2*s ≤ N) :
    D.F.g (X κ D (j+2*s))=κ.Q^s • D.F.g (X κ D j) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at hj ⊢
    rw [h.period hj,ih (by omega),smul_smul,pow_succ']

lemma Hit.lag_even (h : Hit κ D N) {s : ℕ} (hs : 0 < s) (hj : j+2*s=N) :
    ⟪D.F.g (X κ D N),D.F.g (X κ D j)⟫=2*κ.energy*κ.Q^(j+s) := by
  subst N
  have h1 := h.tie (show j < j+2*s by omega)
  rw [h.even s le_rfl,real_inner_smul_left,real_inner_self_eq_norm_sq,h1.gradient_energy,
    show D.F.f (X κ D j) = κ.Q^j from h.back (by omega),pow_add]
  ring

lemma Hit.lag_odd (h : Hit κ D N) {s : ℕ} (hj : j+1+2*s=N) :
    ⟪D.F.g (X κ D N),D.F.g (X κ D j)⟫=0 := by
  subst N
  have h1 := h.tie (show j < j+1+2*s by omega)
  rw [h.even s le_rfl,real_inner_smul_left,real_inner_comm,h1.orthogonal,mul_zero]

def overlap (κ : Param) (N j : ℕ) : ℝ :=
  if (N-j)%2=0 then 2*κ.energy*κ.Q^((N+j)/2) else 0

theorem Hit.overlap_eq (h : Hit κ D N) (hj : j < N) :
    ⟪D.F.g (X κ D N),D.F.g (X κ D j)⟫=overlap κ N j := by
  rw [overlap]
  split_ifs with hs
  · have he : (N+j)/2=j+(N-j)/2 := by omega
    rw [he]
    exact h.lag_even (by omega) (by omega)
  exact h.lag_odd (s:=(N-j)/2) (by omega)

def correction (κ : Param) (c : ℕ → ℝ) : ℕ → Point
  | 0 => .start
  | n+1 => (correction κ c n).add ((opt κ n).grad.smul (-(c n)))

lemma Hit.combination (h : Hit κ D N) (c : ℕ → ℝ) (hj : j ≤ N) :
    (opt κ N).slope (correction κ c j) D =
      -∑ i ∈ Finset.range j, c i*overlap κ N i := by
  change ⟪D.F.g (X κ D N), (correction κ c j).run D⟫ = _
  induction j with
  | zero => simp [correction,Point.run]
  | succ j ih =>
    rw [correction,Point.run,inner_add_right,Point.run,real_inner_smul_right,ih (by omega),
      Finset.sum_range_succ]
    change _ + (-c j)*⟪D.F.g (X κ D N),D.F.g (X κ D j)⟫=_
    rw [h.overlap_eq hj]
    ring

def terminal (κ : Param) (N : ℕ) (c : ℕ → ℝ) (t : ℝ) :=
  (opt κ N).shift (correction κ c N) t

def performance (κ : Param) (N : ℕ) (c : ℕ → ℝ) (t : ℝ) :=
  Point.worst.{0} κ.p κ.lower (terminal κ N c t)

theorem max_terminal (κ : Param) (N : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    IsGreatest (ratios.{0} κ.p κ.lower (terminal κ N c t)) (performance κ N c t) := by
  rw [ratios_eq]
  exact Point.attain _ (inhabited κ)

theorem start_rate (κ : Param) (N : ℕ) (c : ℕ → ℝ) : performance κ N c 0=κ.Q^N := by
  rw [performance,terminal,Point.worst_zero,opt_worst]

/-- Exact first variation of the worst ratio for any final linear correction. -/
theorem sensitivity (κ : Param) (N : ℕ) (c : ℕ → ℝ) :
    HasDerivAt (performance κ N c) (-∑ i ∈ Finset.range N, c i*overlap κ N i) 0 := by
  apply Point.common_derivative (v:=opt κ N) (w:=correction κ c N) _ (inhabited κ)
  intro D h
  rw [opt_worst] at h
  exact Hit.combination (show Hit κ D N from h) c le_rfl

#print axioms sensitivity
end PL01.Family.Ultra
