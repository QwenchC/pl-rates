import Family.Observations
/-! Normalization by translation and joint scaling of function and argument. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Ultra
universe u
open UniformSpace

variable {p ℓ : ℝ}

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {x : E} {s : ℝ}

def loc (x : E) (s : ℝ) (z : E) := x+s • z
def R (F : Smooth E) (x : E) (s : ℝ) (z : E) := F.f (loc x s z)/s^2
def G (F : Smooth E) (x : E) (s : ℝ) (z : E) := s⁻¹ • F.g (loc x s z)

omit [CompleteSpace E] in
lemma loc_sub (x : E) (s : ℝ) (u v : E) : loc x s u-loc x s v=s • (u-v) := by
  unfold loc;module

lemma G_lip (F : Smooth E) (x : E) (hs : 0 < s) (u v : E) :
    ‖G F x s u-G F x s v‖ ≤ ‖u-v‖ := by
  rw [G,G,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs]
  exact (F.lip _ _).trans_eq (by rw [loc_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hs])

lemma R_lower (hl : Strong F ℓ) (x : E) (hs : 0 < s) (u v : E) :
    R F x s u+⟪G F x s u,v-u⟫+ℓ/2*‖v-u‖^2 ≤ R F x s v := by
  have h := hl (loc x s u) (loc x s v)
  rw [loc_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hs,real_inner_smul_right] at h
  rw [R,G,R,real_inner_smul_left]
  field_simp
  linarith only [h]

def reduce (hp : PL F p) (hl : Strong F ℓ) (hn : ∀ v, 0 ≤ F.f v)
    (hs : 0 < s) (hx : F.f x=s^2) : Model.{u} p ℓ where
  V := E
  F := {
    f := R F x s
    g := G F x s
    lip := G_lip F x hs
    grad := by
      apply grad_of_lower (c:=|ℓ|/2) (by positivity) zero_lt_one (by simpa using G_lip F x hs)
      intro u h
      have hh := R_lower hl x hs u (u+h)
      rw [add_sub_cancel_left] at hh
      linarith only [hh,mul_le_mul_of_nonneg_right (neg_le_abs ℓ) (sq_nonneg ‖h‖)] }
  start := by
    change R F x s 0=1
    simp only [R,loc,smul_zero,add_zero,hx,div_self (pow_ne_zero 2 hs.ne')]
  nn v := div_nonneg (hn _) (sq_nonneg _)
  lower := R_lower hl x hs
  pl := by
    intro v
    change 2*p*R F x s v ≤ ‖G F x s v‖^2
    rw [R,G,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    field_simp
    exact hp _

def Point.offset (F : Smooth E) (x : E) : Point → E
  | .start => 0
  | .add v w => offset F x v + offset F x w
  | .smul a v => a • offset F x v
  | .grad v => F.g (x+offset F x v)

lemma Point.transform (hp : PL F p) (hl : Strong F ℓ) (hn : ∀ v, 0 ≤ F.f v)
    (hs : 0 < s) (hx : F.f x=s^2) (v : Point) :
    s • (v.run (reduce hp hl hn hs hx) : E) = v.offset F x := by
  induction v with
  | start => exact smul_zero s
  | add v w hv hw =>
    change s • ((v.run (reduce hp hl hn hs hx) : E) + (w.run (reduce hp hl hn hs hx) : E)) = _
    rw [smul_add,hv,hw,offset]
    rfl
  | smul a v hv =>
    change s • a • (v.run (reduce hp hl hn hs hx) : E) = _
    rw [smul_comm,hv,offset]
    rfl
  | grad v hv =>
    let y : E := v.run (reduce hp hl hn hs hx)
    change s • y = _ at hv
    change s • s⁻¹ • F.g (x+s • y) = _
    rw [smul_inv_smul₀ hs.ne',hv,offset]

lemma Point.reduce_val (hp : PL F p) (hl : Strong F ℓ) (hn : ∀ v, 0 ≤ F.f v)
    (hs : 0 < s) (hx : F.f x=s^2) (v : Point) :
    v.val (reduce hp hl hn hs hx) = F.f (x+v.offset F x)/F.f x := by
  let y : E := v.run (reduce hp hl hn hs hx)
  have he : s • y = v.offset F x := v.transform hp hl hn hs hx
  change F.f (x+s • y)/s^2 = _
  rw [he,hx]

def ratios (p ℓ : ℝ) (v : Point) : Set ℝ :=
  {r | ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
    (F : Smooth E) (x : E), PL F p ∧ Strong F ℓ ∧ (∀ u,0 ≤ F.f u) ∧ 0 < F.f x ∧
    r=F.f (x+v.offset F x)/F.f x}

lemma Point.offset_zero (D : Model.{u} p ℓ) (v : Point) : v.offset D.F 0=v.run D := by
  induction v with
  | start => rfl
  | add v w hv hw => rw [offset,hv,hw,run]
  | smul a v hv => rw [offset,hv,run]
  | grad v hv => rw [offset,zero_add,hv,run]

theorem ratios_eq (p ℓ : ℝ) (v : Point) :
    ratios.{u} p ℓ v=Set.range (fun D : Model.{u} p ℓ => v.val D) := by
  ext r
  constructor
  · rintro ⟨E,a,b,c,F,x,hp,hl,hn,hx,rfl⟩
    exact ⟨_,v.reduce_val hp hl hn (Real.sqrt_pos.mpr hx) (Real.sq_sqrt hx.le).symm⟩
  rintro ⟨D,rfl⟩
  exact ⟨D.V,inferInstance,inferInstance,inferInstance,D.F,0,D.pl,D.lower,D.nn,
    D.start.symm ▸ zero_lt_one,by simp only [Point.val,Point.offset_zero,D.start,zero_add,div_one]⟩

#print axioms ratios_eq
end PL01.Family.Ultra
