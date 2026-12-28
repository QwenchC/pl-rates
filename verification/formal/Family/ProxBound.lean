import Family.MinPoint
/-! A two-point proof of the PL envelope inequality by interval bisection. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Split
variable {A : Split E} {p ℓ β r : ℝ} {x y z : E}

lemma remove_square {u : ℝ → ℝ} {C : ℝ}
    (h : ∀ s t, r ≤ s → s ≤ t → u s-u t ≤ C*(t-s)^2) :
    ∀ s t, r ≤ s → s ≤ t → u s ≤ u t := by
  have go (n : ℕ) : ∀ s t, r ≤ s → s ≤ t →
      u s-u t ≤ C*(1/2)^n*(t-s)^2 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro s t hs ht
      have a := ih s ((s+t)/2) hs (by linarith)
      have b := ih ((s+t)/2) t (by linarith) (by linarith)
      rw [pow_succ]
      linarith only [a,b]
  intro s t hs ht
  apply sub_nonpos.mp
  have htend := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul C).mul_const ((t-s)^2)
  simpa using ge_of_tendsto htend (Eventually.of_forall (fun n => go n s t hs ht))

lemma Data.env_top (H : A.Data p ℓ) (hr : 0 ≤ r) (hx : x ∈ A.D) :
    A.env x r ≤ A.F x := by
  simpa [aux,sqdist] using H.env_le hr x hx

lemma scaled_pair {s t Z Y U V X : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hs : r ≤ s) (ht : s ≤ t) (hz : p*Y ≤ t^2*Z)
    (hv : V=Y+t*Z) (hu : U ≤ Y+s*Z) (hx : V ≤ X) (hn : 0 ≤ X) :
    (1+p/s)*U-(1+p/t)*V ≤ (p*X/r^3)*(t-s)^2 := by
  have h1 := hr.trans_le hs
  have h2 := h1.trans_le ht
  calc
    _ ≤ p*V/(s*t*(t+p))*(t-s)^2 := by
      have hu' : U ≤ V-(t-s)*Z := by linarith
      refine (sub_le_sub (mul_le_mul_of_nonneg_left hu' (show 0 ≤ 1+p/s by positivity)) le_rfl).trans ?_
      rw [hv]
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hz
        (mul_nonneg (show 0 ≤ s+p by positivity) (sub_nonneg.mpr ht))]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx hp.le) (by positivity)
      · rw [show r^3=r*r*r by ring]
        exact mul_le_mul (mul_le_mul hs (hs.trans ht) hr.le h1.le)
          (by linarith) hr.le (by positivity)

theorem Data.env_bound (H : A.Data p ℓ) (hr : 0 < r) (h : 0 < ℓ+r) (hx : x ∈ A.D) :
    (1+p/r) * A.env x r ≤ A.F x := by
  have hmono : ∀ s t, r ≤ s → s ≤ t → (1+p/s)*A.env x s ≤ (1+p/t)*A.env x t := by
    apply remove_square (u:=fun s => (1+p/s)*A.env x s) (C:=p*A.F x/r^3)
    intro s t hs ht
    have ts := (hr.trans_le hs).trans_le ht
    obtain ⟨z,hz,he⟩ := H.minimizer ts.le (by linarith) hx
    have pl := H.pl z hz _ (H.sub_min hz ts.le he)
    rw [add_sub_cancel, norm_smul,Real.norm_eq_abs,abs_of_pos ts,norm_sub_rev x z] at pl
    exact scaled_pair H.hp hr hs ht (Z:=sqdist x z) (Y:=A.F z)
      (by unfold sqdist;linarith only [pl]) he.symm
      (H.env_le (hr.trans_le hs).le x hz) (H.env_top ts.le hx) (H.nn _ hx)
  have hl : Tendsto (fun t : ℝ => (1+p/t)*A.F x) atTop (𝓝 (A.F x)) := by
    simpa using (((tendsto_const_nhds (x:=p)).div_atTop
      (tendsto_id (x:=atTop (α:=ℝ)))).const_add 1).mul_const (A.F x)
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop r] with t ht
  have ht' := hr.trans_le ht
  have hp := H.hp
  exact (hmono r t le_rfl ht).trans
    (mul_le_mul_of_nonneg_left (H.env_top ht'.le hx) (by positivity))

/-- A pointwise lower bound on the regularized problem is enough. -/
lemma Data.envelope (H : A.Data p ℓ) (hr : 0 < r) (h : 0 < ℓ+r) (hx : x ∈ A.D) :
    ∃ z ∈ A.D, (r+p)*(A.F z + r*sqdist x z) ≤ r*A.F x := by
  obtain ⟨z,hz,he⟩ := H.minimizer hr.le h hx
  have he' := H.env_bound hr h hx
  rw [← he] at he'
  unfold aux at he'
  field_simp at he'
  exact ⟨z,hz,by linarith only [he']⟩

end Split
#print axioms Split.Data.envelope
end PL01.Family.PG
