import Papers.FleetBand
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {K : Couple N (N/2)}

lemma speed_ub {M : Mat N} (h : 1/2≤Saddle.mass M) : Saddle.speed M≤√2 := by
  have hm : 0<Saddle.mass M := lt_of_lt_of_le (by norm_num) h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by norm_num)]
  apply le_of_mul_le_mul_right _ hm
  rw [speed_square hm]
  linarith only [h]

lemma small_mass (h : Point (N/2) δ (K.block δ) (K.row δ))
    (hr : ‖Z‖=r)
    (hu : Usable K.test δ (spec K η δ Z).2)
    (ht : cap K.test (spec K η δ Z)<cutoff N)
    (hl : ‖Z‖^2*ε≤earn (K.block δ)*(height K.test (spec K η δ Z)-(K.row δ).t^2/2))
    (hb : earn (K.block δ)*((√2+δ*cutoff N)^2/2-(K.row δ).t^2/2)<r^2*ε) :
    Saddle.mass (build (K.block δ) η Z)≤1/2 := by
  by_contra! he
  have h₁ : timeCap K.test (spec K η δ Z)≤√2+δ*cutoff N :=
    add_le_add (speed_ub he.le) (mul_le_mul_of_nonneg_left ht.le h.price.pos.le)
  have h₂ : 0< timeCap K.test (spec K η δ Z) := by
    exact hu.1.tp.trans_eq hu.1.arc.choose_spec.time
  have h₃ := pow_le_pow_left₀ h₂.le h₁ 2
  rw [time_cap _ _ hu,hr] at hl
  linarith only [hl,hb,mul_le_mul_of_nonneg_left h₃ h.earn_pos.le]

lemma dominant_near (K : Couple N (N/2)) (η : ℝ) :
    ∀ᶠ x : ℝ × Mat N in 𝓝 (0,0),Positive (build (K.block x.1) η x.2) ∧
      ∀ i j,build (K.block x.1) η x.2 i j ≤ build (K.block x.1) η x.2 i i := by
  have hs : ∀ᶠ M in 𝓝 (seed N),∀ i j, M i j≤M i i := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases he : i=j
    · subst j;exact Eventually.of_forall fun _ => le_rfl
    have h : seed N i j< seed N i i := by
      simp [seed,Saddle.diag,he,inv_pos.mpr (share_pos K.npos _)]
    have c (i j : Ix N) : ContinuousAt (fun M : Mat N => M i j) (seed N) := ((continuous_apply j).comp (continuous_apply i)).continuousAt
    exact ((c i j).eventually_lt (c i i) h).mono fun _ e => e.le
  filter_upwards [(build_near K η).eventually (local_dominance K.npos),
    (build_near K η).eventually hs] with _ h d
  exact ⟨h.positive (answer_symm _ _ _ _),d⟩

lemma local_radius {P : ℝ → Mat N → Prop}
    (h : ∀ᶠ x : ℝ × Mat N in 𝓝 (0,0), P x.1 x.2) :
    ∃ r>0,∀ᶠ δ in 𝓝 (0:ℝ),∀ Z,‖Z‖≤r → P δ Z := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with δ hδ Z hz
  apply he (a:=(δ,Z))
  change dist (δ,Z) 0<r
  rw [dist_zero_right,Prod.norm_def]
  exact max_lt (by simpa using hδ) (by linarith only [hr,hz])

end PL01.Family.Coin.Fixed.Core.Star
