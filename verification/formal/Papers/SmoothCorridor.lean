import Papers.RotatedRamp
/-! Smooth gluing of countably many sites on a four-dimensional trajectory. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Remote
open ContinuousLinearMap
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [CompleteSpace E] [CompleteSpace V]
variable {q p p' ℓ t s δ a b r : ℝ} {x y : E}

def Seed.gentle (D : Seed p' ℓ q) (i : ℕ) := (rotate i D.unit).adapted 2 (height q i)

structure SmoothCorridor (p ℓ p' q a : ℝ) where
  seed : Seed p' ℓ q
  regular : ContDiff ℝ ∞ seed.fun0.f
  speed : ℕ → ℝ
  pos : ∀ i, 0 < speed i
  good : ∀ i, Local p ℓ a ((seed.gentle i).fn seed.fun0 (speed i))
    ((seed.gentle i).gr seed.fun0 (speed i))

lemma Seed.buildSmooth (D : Seed p' ℓ q) (hf : ContDiff ℝ ∞ D.fun0.f) (hp' : 0 < p') (hl : ℓ < 0)
    (ha : a ∈ Ioo (0:ℝ) 1) (hp : p < a*p') : Nonempty (SmoothCorridor p ℓ p' q a) := by
  choose speed h1 h2 using fun i => (D.gentle i).local_model D.good hp' hl ha hp
  exact ⟨D,hf,speed,h1,h2⟩

namespace SmoothCorridor
variable (C : SmoothCorridor p ℓ p' q a)

def radii (i : ℕ) := radius (C.speed i)
lemma positive (i : ℕ) : 0 < C.radii i := exp_pos _
def grid := stairs C.radii C.positive
def site (i : ℕ) := walk C.radii i
def u (i : ℕ) (x : Four) := (C.seed.gentle i).fn C.seed.fun0 (C.speed i) (x-C.site i)
def v (i : ℕ) (x : Four) := (C.seed.gentle i).gr C.seed.fun0 (C.speed i) (x-C.site i)
def f := C.grid.patch C.u
def g := C.grid.patch C.v

lemma outside (i : ℕ) (x : Four) (h : C.grid.radius i ≤ ‖x-C.grid.center i‖) :
    C.u i x=C.seed.fun0.f (proj x) ∧ C.v i x=adjoint proj (C.seed.fun0.g (proj x)) := by
  have hh := (rotate i C.seed.unit).base2 C.seed.fun0 (height q i)
    (C.pos i) (x:=x-C.site i) h
  change C.u i x=C.seed.fun0.f (proj (x-walk C.radii i)) ∧
    C.v i x=adjoint proj (C.seed.fun0.g (proj (x-walk C.radii i))) at hh
  rwa [map_sub,proj_walk,sub_zero] at hh

lemma smooth_f : ContDiff ℝ ∞ C.f := by
  have hu (i : ℕ) : ContDiff ℝ ∞ (C.u i) :=
    ((rotate i C.seed.unit).adapted_smooth C.regular 2 (height q i) (C.speed i)).comp
      (contDiff_id.sub contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro x
  apply (hu (C.grid.index x)).contDiffAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x zero_lt_one] with y hy
  exact C.grid.chosen (fun i z h => (C.outside i z h).1)
    (by rw [← dist_eq_norm,dist_comm];exact (mem_ball.mp hy).le)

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
  have h := (rotate i C.seed.unit).center2 C.seed.fun0 (height q i) (C.speed i) C.seed.vec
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
    exact (rotate i C.seed.unit).outgoing2 _ (ht_pos C.seed.range _) (C.pos i) C.seed.start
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
    exact (rotate (i+1) C.seed.unit).incoming2 _ (ht_pos C.seed.range _) (C.pos (i+1)) C.seed.start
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

end SmoothCorridor

def SmoothOrbit (p ℓ q : ℝ) : Prop :=
  ∃ (F : Smooth Four) (x : ℕ → Four), Admissible F p ℓ ∧ ContDiff ℝ ∞ F.f ∧ 0 < F.f (x 0) ∧ ∀ i : ℕ,
    F.f (x i)=q^i*F.f (x 0) ∧ (∃ t > 0, x (i+1) = step F t (x i)) ∧
    ∀ t : ℝ, step F t (x i) ≠ x (i+1) → F.f (x (i+1)) < F.f (step F t (x i))

theorem seed_to_smooth (D : Seed p' ℓ q) (hf : ContDiff ℝ ∞ D.fun0.f) (hp : 0 < p) (h1 : p < 1) (h2 : p < p') (hl : ℓ < 0) :
    SmoothOrbit p ℓ q := by
  have hp' := hp.trans h2
  obtain ⟨a,ha,ha'⟩ := exists_between ((div_lt_one hp').mpr h2)
  have hA := (div_pos hp hp').trans ha
  obtain ⟨C⟩ := D.buildSmooth hf hp' hl ⟨hA,ha'⟩ ((div_lt_iff₀ hp').mp ha)
  let F := C.local_ok.normalized hA
  have hpl : PL F p := C.local_ok.normalized_pl hA
  have hn (x : Four) : 0 ≤ F.f x := mul_nonneg hA.le (C.local_ok.nn _)
  obtain ⟨o,_,ho,_⟩ := orbit_limit hp h1 zero_lt_one (by norm_num) hpl hn 0
  refine ⟨F,C.site,⟨hpl,C.local_ok.normalized_lower hA,hn,⟨o,ho⟩⟩,contDiff_const.mul C.smooth_f,?_,?_⟩
  · change 0 < a*C.f (C.site 0)
    rw [(C.center 0).1,pow_zero]
    exact mul_pos hA (mul_pos (by norm_num) C.seed.start)
  intro i
  obtain ⟨hh,hu⟩ := C.moves hA i
  refine ⟨?_,hh,fun t ht => mul_lt_mul_of_pos_left (hu t ht) hA⟩
  change a*C.f (C.site i)=q^i*(a*C.f (C.site 0))
  rw [(C.center i).1,(C.center 0).1,pow_zero]
  ring


end PL01.Family.Remote
