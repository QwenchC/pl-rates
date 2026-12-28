import Family.Error
/-! Local gradient bounds pass to the whole Hilbert space, also for a disjoint union of local modifications. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Remote
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace E] [CompleteSpace V]
variable {K p ℓ t s δ : ℝ} {x y : E} {A : Motion E V} {F : Smooth V}
open ContinuousLinearMap

variable {f : E → ℝ} {g : E → E} {a : ℝ}

namespace Local
variable (H : Local p ℓ a f g)
include H

lemma global_pair (ha : 0 < a) (x y : E) :
    a*‖g x-g y‖ ≤ ‖x-y‖ ∧ ℓ*‖x-y‖^2 ≤ a*⟪g x-g y,x-y⟫ := by
  obtain ⟨N,h⟩ := exists_nat_gt ‖x-y‖
  have hxy : ‖x-y‖ ≤ N+1 := by linarith
  clear h
  induction N generalizing x y with
  | zero =>
    norm_num at hxy
    exact ⟨H.lip _ _ hxy,H.mono _ _ hxy⟩
  | succ N ih =>
    let z := (1/2:ℝ) • (x+y)
    have hx : x-z=(1/2:ℝ) • (x-y) := by unfold z;module
    have hy : z-y=(1/2:ℝ) • (x-y) := by unfold z;module
    have hn : ‖(1/2:ℝ) • (x-y)‖ ≤ N+1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      push_cast at hxy
      linarith [Nat.cast_nonneg (α:=ℝ) N]
    obtain ⟨hu,hu'⟩ := ih x z (by rwa [hx])
    obtain ⟨hv,hv'⟩ := ih z y (by rwa [hy])
    rw [hx,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hu hu'
    rw [hy,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hv hv'
    rw [real_inner_smul_right,inner_sub_left] at hu' hv'
    constructor
    · linarith only [hu,hv,mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (g x)
        (g z) (g y)) ha.le]
    rw [inner_sub_left]
    linarith only [hu',hv']

def normalized (ha : 0 < a) : Smooth E where
  f x := a*f x
  g x := a • g x
  grad x := grad_scale (H.grad x) _
  lip x y := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (H.global_pair ha x y).1

lemma normalized_pl (ha : 0 < a) : PL (H.normalized ha) p := by
  intro x
  change 2*p*(a*f x) ≤ ‖a • g x‖^2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  linarith only [mul_le_mul_of_nonneg_left (H.pl x) ha.le]

lemma normalized_lower (ha : 0 < a) : Strong (H.normalized ha) ℓ := by
  let F := H.normalized ha
  intro x y
  let v := y-x
  let u (t : ℝ) := x+t • v
  let q (t : ℝ) := F.f x+t*⟪F.g x,v⟫+ℓ/2*t^2*‖v‖^2
  let d (t : ℝ) := ⟪F.g x,v⟫+ℓ*t*‖v‖^2
  have hq (t : ℝ) (_ : t ∈ unitTime) : HasDerivWithinAt q (d t) unitTime t := by
    apply HasDerivAt.hasDerivWithinAt
    have ht2 : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
      simpa [Pi.pow_def] using (hasDerivAt_id' t).pow 2
    have hh := (((hasDerivAt_id' t).mul_const ⟪F.g x,v⟫).const_add (F.f x)).add
      ((ht2.const_mul (ℓ/2)).mul_const (‖v‖^2))
    convert! hh using 1
    norm_num
    ring
  have hu (t : ℝ) (_ : t ∈ unitTime) :
      HasDerivWithinAt (fun t => F.f (u t)) ⟪F.g (u t),v⟫ unitTime t := by
    apply apply_chain (F.grad _)
    apply HasDerivAt.hasDerivWithinAt
    simpa [u] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hmono (t : ℝ) (ht : t ∈ unitTime) : d t ≤ ⟪F.g (u t),v⟫ := by
    obtain h|h := ht.1.eq_or_lt
    · subst t
      simp [d,u]
    have hv : ℓ*‖u t-x‖^2 ≤ ⟪F.g (u t)-F.g x,u t-x⟫ := by
      change ℓ*‖u t-x‖^2 ≤ ⟪a • g (u t)-a • g x,u t-x⟫
      rw [← smul_sub,real_inner_smul_left]
      exact (H.global_pair ha _ _).2
    rw [show u t-x=t • v by unfold u;abel,norm_smul,Real.norm_eq_abs,abs_of_pos h,
      real_inner_smul_right,inner_sub_left] at hv
    unfold d
    apply le_of_mul_le_mul_left _ h
    linarith only [hv]
  have hh := compare_Icc (by simp [q,u]) hq hu hmono 1 (by constructor <;>norm_num)
  simpa [q,u,v] using hh
end Local

lemma local_cover (h : ∀ x : E, ∃ f' : E → ℝ, ∃ g' : E → E, Local p ℓ a f' g' ∧
    ∀ y, ‖x-y‖ ≤ 1 → f y=f' y ∧ g y=g' y) : Local p ℓ a f g := by
  have self (x : E) : ‖x-x‖ ≤ 1 := by simp
  constructor
  · intro x
    obtain ⟨f',g',H,he⟩ := h x
    rw [(he x (self x)).1]
    exact H.nn x
  · intro x
    obtain ⟨f',g',H,he⟩ := h x
    rw [(he x (self x)).1,(he x (self x)).2]
    exact H.pl x
  · intro x
    obtain ⟨f',g',H,he⟩ := h x
    rw [(he x (self x)).2]
    refine hasGradientAt_iff_hasFDerivAt.mpr ((H.grad x).hasFDerivAt.congr_of_eventuallyEq ?_)
    filter_upwards [ball_mem_nhds x zero_lt_one] with y hy
    exact (he y (by rw [norm_sub_rev,← dist_eq_norm];exact (mem_ball.mp hy).le)).1
  · intro x y hxy
    obtain ⟨f',g',H,he⟩ := h x
    rw [(he x (self x)).2,(he _ hxy).2]
    exact H.lip x y hxy
  intro x y hxy
  obtain ⟨f',g',H,he⟩ := h x
  rw [(he x (self x)).2,(he _ hxy).2]
  exact H.mono x y hxy

lemma Local.translate (H : Local p ℓ a f g) (u : E) :
    Local p ℓ a (fun x => f (x-u)) (fun x => g (x-u)) := by
  refine ⟨fun _ => H.nn _,fun _ => H.pl _,?_,?_,?_⟩
  · intro x
    apply hasGradientAt_iff_hasFDerivAt.mpr
    have hh := (H.grad (x-u)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const u)
    simpa [Function.comp_def] using hh
  · intro x y hxy
    simpa only [sub_sub_sub_cancel_right] using H.lip (x-u) (y-u) (by rwa [sub_sub_sub_cancel_right])
  intro x y hxy
  simpa only [sub_sub_sub_cancel_right] using H.mono (x-u) (y-u) (by rwa [sub_sub_sub_cancel_right])

/-- Every piece agrees with a common outside value off its ball. -/
structure Layout (E : Type*) [NormedAddCommGroup E] where
  center : ℕ → E
  radius : ℕ → ℝ
  pos : ∀ i, 0 < radius i
  sep : ∀ i j, i ≠ j → radius i+radius j+2 ≤ ‖center i-center j‖

namespace Layout
variable (D : Layout E)

def near (x : E) (i : ℕ) := ‖x-D.center i‖ < D.radius i+1

section
omit [InnerProductSpace ℝ E] [CompleteSpace E]
lemma unique {i j : ℕ} (hi : D.near x i) (hj : D.near x j) : i=j := by
  by_contra h
  have hh := norm_sub_le_norm_sub_add_norm_sub (D.center i) x (D.center j)
  rw [norm_sub_rev (D.center i) x] at hh
  unfold near at hi hj
  linarith only [hi,hj,D.sep i j h,hh]

open scoped Classical in
def index (x : E) := if h : ∃ i, D.near x i then h.choose else 0

lemma index_eq {i : ℕ} (hi : D.near x i) : D.index x=i := by
  have h : ∃ j, D.near x j := ⟨i,hi⟩
  rw [index,dite_eq_left h]
  exact D.unique h.choose_spec hi

lemma far (h : ‖x-y‖ ≤ 1) {i : ℕ} (hi : i ≠ D.index x) :
    D.radius i ≤ ‖y-D.center i‖ := by
  by_contra! he
  exact hi (D.index_eq (by
    unfold near
    linarith only [he,h,norm_sub_le_norm_sub_add_norm_sub x y (D.center i)])).symm

def patch {Y : Type*} (w : ℕ → E → Y) (x : E) := w (D.index x) x

lemma chosen {Y : Type*} {w : ℕ → E → Y} {z : E → Y}
    (hc : ∀ i y, D.radius i ≤ ‖y-D.center i‖ → w i y=z y)
    (h : ‖x-y‖ ≤ 1) : D.patch w y=w (D.index x) y := by
  unfold patch
  by_cases hi : D.index y=D.index x
  · rw [hi]
  rw [hc _ _ (D.far h hi),hc _ _ (D.far (by simp : ‖y-y‖ ≤ 1) (Ne.symm hi))]

lemma outside {Y : Type*} {w : ℕ → E → Y} {z : E → Y}
    (hc : ∀ i y, D.radius i ≤ ‖y-D.center i‖ → w i y=z y)
    (h : ∀ i, D.radius i ≤ ‖x-D.center i‖) : D.patch w x=z x := hc _ _ (h _)

end

lemma pasted {u : ℕ → E → ℝ} {v : ℕ → E → E} (hh : ∀ i, Local p ℓ a (u i) (v i))
    (hu : ∀ i y, D.radius i ≤ ‖y-D.center i‖ → u i y=f y)
    (hv : ∀ i y, D.radius i ≤ ‖y-D.center i‖ → v i y=g y) :
    Local p ℓ a (D.patch u) (D.patch v) := by
  apply local_cover
  intro x
  exact ⟨_,_,hh (D.index x),fun _ hy => ⟨D.chosen hu hy,D.chosen hv hy⟩⟩

end Layout
#print axioms Layout.pasted
end PL01.Family.Remote
