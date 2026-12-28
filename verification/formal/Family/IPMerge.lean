import Family.IPFinite
/-! Compactness across all dimensions for the interpolation constraints. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}
variable {ι : Type*} {d : ι → Site E} {z : Req ι → E × ℝ} {N : ℕ}

open Ultra UniformSpace

omit [CompleteSpace E] in
lemma Window.trimmed (H : Window a m d z N) : Window a m d (trim z N) N where
  root i := by simp [trim,level,H.root]
  nn u hu := by simpa [trim,hu] using H.nn u hu
  obs i u hu := by simpa [trim,hu] using H.obs i u hu
  combine u v h := by
    have he := H.combine u v h
    have hj := h
    simp only [level,Nat.succ_le_iff] at hj
    obtain ⟨hu,hv⟩ := max_le_iff.mp hj.le
    simpa [trim,h,hu,hv] using he
  descend u k h := by
    have he := H.descend u k h
    have hj := h
    simp only [level,Nat.succ_le_iff] at hj
    have hu := (max_le_iff.mp hj.le).1
    simpa [trim,h,hu] using he

/-- Windows may use unrelated Hilbert spaces. The only data they
have to share are the samples, via linear isometries. -/
structure Tower (a m : ℝ) (d : ι → Site E) where
  A : ℕ → Host E
  y : ∀ n, Req ι → (A n).V × ℝ
  window : ∀ n, Window a m ((A n).post ∘ d) (y n) n

namespace Tower
variable (L : Tower a m d)

abbrev ambient := Host.U L.A
abbrev liftspace := Host.joint L.A
def w (n : ℕ) := trim (L.y n) n
omit [CompleteSpace E] in
lemma valid (n : ℕ) : Window a m ((L.A n).post ∘ d) (L.w n) n := (L.window n).trimmed

def radius (m : ℝ) (d : ι → Site E) (i : ι) := ‖(d i).lift m‖

omit [CompleteSpace E] in
lemma norm_bound (u : Req ι) (n : ℕ) :
    ‖L.w n u‖ ≤ bound a m (radius m d) u :=
  (L.window n).trim_bound (fun i => ((L.A n).norm_lift (d i) m).le) u

def base (u : Req ι) : Vec L.ambient :=
  ⟨fun n => (L.w n u).1,bound a m (radius m d) u,fun n =>
    (norm_fst_le _).trans (L.norm_bound u n)⟩

def height (u : Req ι) : ℝ := value (fun n => (L.w n u).2)

omit [CompleteSpace E] in
lemma height_lim (u : Req ι) : Tendsto (fun n => (L.w n u).2) along (𝓝 (L.height u)) := by
  apply tends (C:=bound a m (radius m d) u)
  intro n
  rw [← Real.norm_eq_abs]
  exact (norm_snd_le _).trans (L.norm_bound u n)

def point (u : Req ι) : L.liftspace.V × ℝ :=
  ((L.base u : Space L.ambient),L.height u)

omit [CompleteSpace E] in
lemma energy_lim (u : Req ι) :
    Tendsto (fun n => energy m (L.w n u)) along (𝓝 (energy m (L.point u))) := by
  change Tendsto _ _ (𝓝 (L.height u - m/2*‖(L.base u : Space L.ambient)‖^2))
  rw [Completion.norm_coe]
  exact (L.height_lim u).sub (((tnorm (L.base u)).pow 2).const_mul (m/2))

omit [CompleteSpace E] in
lemma same {x y : Vec L.ambient} (h : ∀ᶠ i in along, x i=y i) :
    (x : Space L.ambient)=(y : Space L.ambient) := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← Completion.coe_sub,Completion.norm_coe]
  apply tendsto_nhds_unique (tnorm (x-y))
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i hi
  change 0=‖x i-y i‖
  rw [hi,sub_self,norm_zero]

omit [CompleteSpace E] in
lemma initial (i : ι) : L.point (.start i) = (L.liftspace.post (d i)).lift m := by
  apply Prod.ext
  · change (L.base (.start i) : Space L.ambient) = (L.liftspace.post (d i)).y
    rw [Host.base]
    change _ = (Host.seq L.A (d i).y : Space L.ambient)
    apply L.same
    filter_upwards with n
    change (L.w n (.start i)).1 = (L.A n).send (d i).y
    rw [(L.valid n).root]
    exact (L.A n).base (d i)
  · change L.height (.start i) = _
    rw [Host.shift]
    apply tendsto_nhds_unique (L.height_lim (.start i))
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [(L.valid n).root]
    exact ((L.A n).shift (d i) m).symm

omit [CompleteSpace E] in
lemma combine (u v : Req ι) :
    L.point (.combine u v) = half (L.point u) (L.point v) := by
  have hh : ∀ᶠ n in along, L.w n (.combine u v) = half (L.w n u) (L.w n v) := by
    filter_upwards [along_le (eventually_ge_atTop (level (.combine u v)))] with n hn
    exact (L.valid n).combine _ _ hn
  apply Prod.ext
  · change (L.base (.combine u v) : Space L.ambient) =
      (1/2:ℝ) • (L.base u : Space L.ambient)+(1/2:ℝ) • (L.base v : Space L.ambient)
    rw [← Completion.coe_smul,← Completion.coe_smul,← Completion.coe_add]
    apply L.same
    filter_upwards [hh] with n hn
    exact congrArg Prod.fst hn
  · change L.height (.combine u v) = (1/2:ℝ)*L.height u+(1/2:ℝ)*L.height v
    apply tendsto_nhds_unique (L.height_lim _)
    apply (((L.height_lim u).const_mul (1/2)).add ((L.height_lim v).const_mul (1/2))).congr'
    filter_upwards [hh] with n hn
    exact congrArg Prod.snd hn.symm

omit [CompleteSpace E] in
lemma descend (u : Req ι) (j : ℕ) :
    Next a m (time j) (L.point u) (L.point (.refine u j)) := by
  let v := u.refine j
  change energy m (L.point v)+
    ‖(L.base v : Space L.ambient) - (L.base u : Space L.ambient)‖^2/(2*time j)
    ≤ factor a m (time j) * energy m (L.point u)
  rw [← Completion.coe_sub,Completion.norm_coe]
  apply le_of_tendsto_of_tendsto
    ((L.energy_lim v).add (((tnorm (L.base v-L.base u)).pow 2).div_const (2*time j)))
    ((L.energy_lim u).const_mul (factor a m (time j)))
  filter_upwards [along_le (eventually_ge_atTop (level v))] with n hn
  exact (L.valid n).descend u j hn

omit [CompleteSpace E] in
lemma contact (i : ι) (u : Req ι) :
    ((L.liftspace.post (d i)).lift m).2 +
      ⟪(L.liftspace.post (d i)).g + m • (L.liftspace.post (d i)).y,
        (L.point u).1-(L.liftspace.post (d i)).y⟫ ≤ (L.point u).2 := by
  rw [Host.shift,Host.base]
  let g := Host.seq L.A (d i).g
  let y := Host.seq L.A (d i).y
  change ((d i).lift m).2+⟪(g : Space L.ambient)+m • (y : Space L.ambient),
    (L.base u : Space L.ambient)-(y : Space L.ambient)⟫ ≤ L.height u
  rw [← Completion.coe_smul,← Completion.coe_add,← Completion.coe_sub,Completion.inner_coe]
  apply le_of_tendsto_of_tendsto
    ((tinner (g+m • y) (L.base u-y)).const_add _) (L.height_lim u)
  filter_upwards [along_le (eventually_ge_atTop (level u))] with n hn
  have h := (L.valid n).obs i u hn
  simp only [Function.comp_apply,Host.shift,Host.base] at h
  exact h

omit [CompleteSpace E] in
lemma all_windows (N : ℕ) :
    Window a m (L.liftspace.post ∘ d) L.point N where
  root := L.initial
  nn u _ := by
    apply ge_of_tendsto (L.energy_lim u)
    filter_upwards [along_le (eventually_ge_atTop (level u))] with n hn
    exact (L.valid n).nn _ hn
  obs i u _ := L.contact i u
  combine u v _ := L.combine u v
  descend u n _ := L.descend u n

end Tower

omit [CompleteSpace E] in
/-- A data set admits a global PL interpolant in some larger space iff
each finite depth admits a certificate, even allowing different spaces. -/
theorem arbitrary_dimension [Nonempty ι] (ha : 0 < a) (hm : m ≤ 1/2) (d : ι → Site E) :
    (∃ (H : Host E) (F : Smooth H.V),
      Realizes F (a/(1+a)) (-m/(1-m)) (range (H.post ∘ d))) ↔
    ∀ n, ∃ (H : Host E) (y : Req ι → H.V × ℝ), Window a m (H.post ∘ d) y n := by
  constructor
  · rintro ⟨H,F,h⟩
    obtain ⟨y,hy⟩ := (tree_equiv ha hm _).mp ⟨F,h⟩
    exact fun n => ⟨H,y,hy n⟩
  · intro h
    choose A y hy using h
    let L : Tower a m d := ⟨A,y,hy⟩
    exact ⟨L.liftspace,(tree_equiv ha hm _).mpr ⟨L.point,L.all_windows⟩⟩
