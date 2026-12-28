import Family.Stair
/-! A sequence of well-separated models with prescribed heights along the path. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Remote
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace E] [CompleteSpace V]
variable {K p ℓ t s δ : ℝ} {x y : E} {A : Motion E V} {F : Smooth V}
open ContinuousLinearMap

variable {a q : ℝ}

structure Seed (p ℓ q : ℝ) where
  fun0 : Smooth Plane
  e : Plane
  r : ℝ
  unit : ‖e‖=1
  pos : 0 < r
  start : 0 < fun0.f 0
  vec : fun0.g 0=(-r) • e
  good : Admissible fun0 p ℓ
  line : ∀ t : ℝ, q*fun0.f 0 ≤ fun0.f (t • e)
  range : q ∈ Ioo (0:ℝ) 1

def height (q : ℝ) (i : ℕ) := -log (q^i/4)/2

lemma ht_pos (hq : q ∈ Ioo (0:ℝ) 1) (i : ℕ) : 0 < height q i := by
  have hp := hq.1
  have h1 := pow_le_one₀ hp.le hq.2.le (n:=i)
  exact half_pos (neg_pos.mpr (log_neg (by positivity) (by linarith)))

lemma ht_weight (hq : q ∈ Ioo (0:ℝ) 1) (i : ℕ) : exp (-height q i)^2=q^i/4 := by
  have hp := hq.1
  rw [pow_two,← exp_add,show -height q i + -height q i=log (q^i/4) by unfold height;ring,
    exp_log (by positivity)]

variable {p' : ℝ}

def Seed.localMotion (D : Seed p' ℓ q) (i : ℕ) := (rotate i D.unit).motion (height q i)

structure Corridor (p ℓ p' q a : ℝ) where
  seed : Seed p' ℓ q
  speed : ℕ → ℝ
  pos : ∀ i, 0 < speed i
  good : ∀ i, Local p ℓ a ((seed.localMotion i).fn seed.fun0 (speed i))
    ((seed.localMotion i).gr seed.fun0 (speed i))

lemma Seed.build (D : Seed p' ℓ q) (hp' : 0 < p') (hl : ℓ < 0)
    (ha : a ∈ Ioo (0:ℝ) 1) (hp : p < a*p') : Nonempty (Corridor p ℓ p' q a) := by
  choose speed h1 h2 using fun i => (D.localMotion i).local_model D.good hp' hl ha hp
  exact ⟨D,speed,h1,h2⟩

namespace Corridor
variable (C : Corridor p ℓ p' q a)

def radii (i : ℕ) := radius (C.speed i)
lemma positive (i : ℕ) : 0 < C.radii i := exp_pos _
def grid := stairs C.radii C.positive
def site (i : ℕ) := walk C.radii i
def u (i : ℕ) (x : Four) := (C.seed.localMotion i).fn C.seed.fun0 (C.speed i) (x-C.site i)
def v (i : ℕ) (x : Four) := (C.seed.localMotion i).gr C.seed.fun0 (C.speed i) (x-C.site i)
def f := C.grid.patch C.u
def g := C.grid.patch C.v

lemma outside (i : ℕ) (x : Four) (h : C.grid.radius i ≤ ‖x-C.grid.center i‖) :
    C.u i x=C.seed.fun0.f (proj x) ∧ C.v i x=adjoint proj (C.seed.fun0.g (proj x)) := by
  have hh := (rotate i C.seed.unit).base C.seed.fun0 (height q i)
    (C.pos i) (x:=x-C.site i) h
  change C.u i x=C.seed.fun0.f (proj (x-walk C.radii i)) ∧
    C.v i x=adjoint proj (C.seed.fun0.g (proj (x-walk C.radii i))) at hh
  rwa [map_sub,proj_walk,sub_zero] at hh

lemma local_ok : Local p ℓ a C.f C.g :=
  C.grid.pasted (fun i => (C.good i).translate (C.site i))
    (f:=fun x => C.seed.fun0.f (proj x))
    (g:=fun x => adjoint proj (C.seed.fun0.g (proj x)))
    (fun i x h => (C.outside i x h).1) (fun i x h => (C.outside i x h).2)

def mag (i : ℕ) := exp (-height q i)*C.seed.r
lemma mag_pos (i : ℕ) : 0 < C.mag i := mul_pos (exp_pos _) C.seed.pos

lemma center (i : ℕ) :
    C.f (C.site i)=q^i/4*C.seed.fun0.f 0 ∧ C.g (C.site i)=(-C.mag i) • axis i := by
  have he : C.grid.index (C.site i) = i := by
    apply Layout.index_eq
    change ‖C.site i-C.site i‖ < C.radii i+1
    rw [sub_self,norm_zero]
    linarith only [C.positive i]
  simp only [f,g,Layout.patch,he,u,v,sub_self]
  have h := (rotate i C.seed.unit).center C.seed.fun0 (height q i) (C.speed i) C.seed.vec
  rw [ht_weight C.seed.range] at h
  exact h

lemma next_value (i : ℕ) : C.f (C.site (i+1))=q*C.f (C.site i) := by
  rw [(C.center (i+1)).1,(C.center i).1,pow_succ]
  ring

lemma strict (i : ℕ) (y : Four)
    (hp : proj y=0) (he : ⟪axis (i+1),y⟫=⟪axis (i+1),C.site i⟫)
    (hy : y ≠ C.site (i+1)) : C.f (C.site (i+1)) < C.f y := by
  by_cases h0 : C.grid.index y=i
  · rw [C.next_value,(C.center i).1,← ht_weight C.seed.range]
    change _ < C.u (C.grid.index y) y
    rw [h0]
    have hP : (rotate i C.seed.unit).P (y-C.site i)=0 := by
      change proj (y-walk C.radii i)=0
      rw [map_sub,proj_walk,hp,sub_zero]
    exact (rotate i C.seed.unit).outgoing _ (ht_pos C.seed.range _) (C.pos i) C.seed.start
      C.seed.range C.seed.line hP
  rw [(C.center (i+1)).1,← ht_weight C.seed.range]
  change _ < C.u (C.grid.index y) y
  by_cases h1 : C.grid.index y=i+1
  · rw [h1]
    have hP : (rotate (i+1) C.seed.unit).P (y-C.site (i+1))=0 := by
      change proj (y-walk C.radii (i+1))=0
      rw [map_sub,proj_walk,hp,sub_zero]
    have hQ : ⟪(rotate (i+1) C.seed.unit).u,y-C.site (i+1)⟫=0 := by
      change ⟪axis (i+1),y-walk C.radii (i+1)⟫=0
      rw [inner_sub_right,he,walk,inner_add_right,real_inner_smul_right,ortho]
      simp [site]
    exact (rotate (i+1) C.seed.unit).incoming _ (ht_pos C.seed.range _) (C.pos (i+1)) C.seed.start
      (sub_ne_zero.mpr hy) hP hQ
  have ho := avoid C.positive he h0 h1
  rw [(C.outside _ _ ho).1,hp,ht_weight C.seed.range]
  exact mul_lt_of_lt_one_left C.seed.start
    (by linarith only [pow_le_one₀ C.seed.range.1.le C.seed.range.2.le (n:=i+1)])

lemma moves (ha : 0 < a) (i : ℕ) :
    (∃ t : ℝ, t > 0 ∧ C.site (i+1) = C.site i-t • (a • C.g (C.site i))) ∧
    ∀ t : ℝ, C.site i-t • (a • C.g (C.site i)) ≠ C.site (i+1) →
     C.f (C.site (i+1)) < C.f (C.site i-t • (a • C.g (C.site i))) := by
  have hm := C.mag_pos i
  rw [(C.center i).2]
  constructor
  · refine ⟨stride C.radii i/(a*C.mag i),div_pos (stride_pos C.positive i) (mul_pos ha hm),?_⟩
    rw [site,site,walk,smul_smul,smul_smul,mul_neg,mul_assoc,div_mul_cancel₀ _ (mul_pos ha hm).ne',
      neg_smul,sub_neg_eq_add]
  intro t hy
  apply C.strict _ _ _ _ hy
  · simp only [site,map_sub,map_smul,proj_walk,proj_axis,smul_zero,sub_zero]
  simp only [inner_sub_right,real_inner_smul_right,ortho,mul_zero,sub_zero]

end Corridor

def Realizes (p ℓ q : ℝ) : Prop :=
  ∃ (F : Smooth Four) (x : ℕ → Four), Admissible F p ℓ ∧ 0 < F.f (x 0) ∧ ∀ i : ℕ,
    F.f (x i)=q^i*F.f (x 0) ∧ (∃ t > 0, x (i+1) = step F t (x i)) ∧
    ∀ t : ℝ, step F t (x i) ≠ x (i+1) → F.f (x (i+1)) < F.f (step F t (x i))

theorem seed_to_orbit (D : Seed p' ℓ q) (hp : 0 < p) (h1 : p < 1) (h2 : p < p') (hl : ℓ < 0) :
    Realizes p ℓ q := by
  have hp' := hp.trans h2
  obtain ⟨a,ha,ha'⟩ := exists_between ((div_lt_one hp').mpr h2)
  have hA := (div_pos hp hp').trans ha
  obtain ⟨C⟩ := D.build hp' hl ⟨hA,ha'⟩ ((div_lt_iff₀ hp').mp ha)
  let F := C.local_ok.normalized hA
  have hpl : PL F p := C.local_ok.normalized_pl hA
  have hn (x : Four) : 0 ≤ F.f x := mul_nonneg hA.le (C.local_ok.nn _)
  obtain ⟨o,_,ho,_⟩ := orbit_limit hp h1 zero_lt_one (by norm_num) hpl hn 0
  refine ⟨F,C.site,⟨hpl,C.local_ok.normalized_lower hA,hn,⟨o,ho⟩⟩,?_,?_⟩
  · change 0 < a*C.f (C.site 0)
    rw [(C.center 0).1,pow_zero]
    exact mul_pos hA (mul_pos (by norm_num) C.seed.start)
  intro i
  obtain ⟨hh,hu⟩ := C.moves hA i
  refine ⟨?_,hh,fun t ht => mul_lt_mul_of_pos_left (hu t ht) hA⟩
  change a*C.f (C.site i)=q^i*(a*C.f (C.site 0))
  rw [(C.center i).1,(C.center 0).1,pow_zero]
  ring

#print axioms seed_to_orbit
end PL01.Family.Remote
