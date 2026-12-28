import Family.ProxBound
/-! Separating the two endpoint curvatures of a smooth term. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- A normalized convex 1-smooth potential. -/
structure Sector (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  f : E → ℝ
  g : E → E
  val : f 0 = 0
  grad : g 0 = 0
  interp : ∀ u v, f v + ⟪g v,u-v⟫ + ‖g u-g v‖^2/2 ≤ f u

namespace Sector
variable {p ℓ β : ℝ} {x y z : E}

omit [CompleteSpace E] in
def nil (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Sector E where
  f := fun _ => 0
  g := fun _ => 0
  val := rfl
  grad := rfl
  interp _ _ := by simp

omit [CompleteSpace E] in
theorem of_cones {f : E → ℝ} {g : E → E}
    (lo : ∀ v w, f v + ⟪g v,w-v⟫ ≤ f w)
    (hi : ∀ v w, f w ≤ f v + ⟪g v,w-v⟫ + ‖w-v‖^2/2) (u v : E) :
    f v + ⟪g v,u-v⟫ + ‖g u-g v‖^2/2 ≤ f u := by
  have h := (lo v (u-(g u-g v))).trans (hi u _)
  rw [sub_right_comm u (g u-g v) v, sub_right_comm u (g u-g v) u, sub_self,
    zero_sub,inner_neg_right,norm_neg,inner_sub_right] at h
  have e := real_inner_self_eq_norm_sq (g u-g v)
  rw [inner_sub_left] at e
  linarith only [h,e]

omit [CompleteSpace E] in
lemma divide {f : E → ℝ} {g : E → E} (hf : f 0=0) (hg : g 0=0)
    (hℓ : ℓ ≤ 1)
    (lo : ∀ v w, f v + ⟪g v,w-v⟫ ≤ f w)
    (hi : ∀ v w, f w ≤ f v + ⟪g v,w-v⟫ + (1-ℓ)/2*‖w-v‖^2) :
    ∃ B : Sector E, (∀ u, f u=(1-ℓ)*B.f u) ∧ (∀ u, g u=(1-ℓ) • B.g u) := by
  rcases hℓ.eq_or_lt with h|h
  · subst ℓ
    have hz (u : E) : f u = 0 := by
      have a := lo 0 u
      have b := hi 0 u
      simpa [hf,hg] using (show f u = 0 from by
        simp only [hf,hg,inner_zero_left] at a b
        linarith only [a,b])
    refine ⟨nil E,by simp [hz],?_⟩
    intro u
    have a := lo u (u+g u)
    rw [add_sub_cancel_left,real_inner_self_eq_norm_sq,hz,hz] at a
    simp only [sub_self,zero_smul]
    exact norm_eq_zero.mp (by nlinarith only [a,norm_nonneg (g u)])
  have hd := sub_pos.mpr h
  let b := 1-ℓ
  have h0 : b ≠ 0 := hd.ne'
  let B : Sector E := {
    f := fun u => f u/b
    g := fun u => b⁻¹ • g u
    val := by simp [hf]
    grad := by simp [hg]
    interp := by
      apply of_cones
      · intro v w
        simp only [real_inner_smul_left]
        have hb : 0 < b := hd
        field_simp
        linarith only [lo v w]
      intro v w
      simp only [real_inner_smul_left]
      have hb : 0 < b := hd
      field_simp
      dsimp [b]
      linarith only [hi v w] }
  refine ⟨B,?_,?_⟩
  · intro u
    change f u = b*(f u/b)
    field_simp
  · intro u
    exact (smul_inv_smul₀ h0 (g u)).symm

lemma separate {F : Smooth E} (h : Strong F ℓ) (hℓ : ℓ ≤ 1) (y : E) :
    ∃ B : Sector E,
      (∀ u, F.f (y+u)-F.f y-⟪F.g y,u⟫-ℓ/2*‖u‖^2=(1-ℓ)*B.f u) ∧
      (∀ u, F.g (y+u)-F.g y-ℓ • u=(1-ℓ) • B.g u) := by
  apply divide (f:=fun u => F.f (y+u)-F.f y-⟪F.g y,u⟫-ℓ/2*‖u‖^2)
    (g:=fun u => F.g (y+u)-F.g y-ℓ • u) (by simp) (by simp) hℓ
  · intro v w
    have a := h (y+v) (y+w)
    rw [add_sub_add_left_eq_sub] at a
    have e := norm_add_sq_real v (w-v)
    rw [add_sub_cancel] at e
    simp only [inner_sub_left,real_inner_smul_left]
    have b := inner_sub_right (𝕜:=ℝ) (F.g y) w v
    linarith only [a,b,congrArg (fun t : ℝ => ℓ*t) e]
  intro v w
  have a := (le_abs_self _).trans (F.quadratic (y+v) (w-v))
  rw [add_assoc,add_sub_cancel] at a
  have e := norm_add_sq_real v (w-v)
  rw [add_sub_cancel] at e
  simp only [inner_sub_left,real_inner_smul_left]
  have b := inner_sub_right (𝕜:=ℝ) (F.g y) w v
  linarith only [a,b,congrArg (fun t : ℝ => ℓ*t) e]

variable (B : Sector E)

def slope (ℓ β : ℝ) (d : E) := (β-ℓ) • d - (1-ℓ) • B.g d
def part (ℓ β : ℝ) (d u : E) :=
  ⟪B.slope ℓ β d,u⟫+ℓ/2*‖u‖^2+(1-ℓ)*B.f u
end Sector

namespace Split
variable {A : Split E} {p ℓ β r : ℝ} {x y z : E}

def reg (A : Split E) (β : ℝ) (x y z : E) :=
  A.r z - A.r y - ⟪β • (x-y) - A.f.g x,z-y⟫

theorem Data.coordinates (H : A.Data p ℓ) (hℓ : ℓ ≤ 1) (h : A.Update β x y) :
    ∃ B : Sector E, 2*p*A.F y ≤ ‖B.slope ℓ β (x-y)‖^2 ∧
      ∀ z, A.F z=A.F y+B.part ℓ β (x-y) (z-y)+A.reg β x y z := by
  obtain ⟨B,hf,hg⟩ := Sector.separate H.low hℓ y
  have e : B.slope ℓ β (x-y) = A.f.g y-A.f.g x-β • (y-x) := by
    unfold Sector.slope
    rw [← hg (x-y),add_sub_cancel]
    module
  refine ⟨B,by rw [e];exact h.pl H,?_⟩
  intro z
  have u := hf (z-y)
  rw [add_sub_cancel] at u
  unfold F reg Sector.part
  rw [e,show A.f.g y-A.f.g x-β • (y-x) =
    A.f.g y + (β • (x-y)-A.f.g x) by module,inner_add_left]
  linarith only [u]

lemma Update.reg_nonneg (h : A.Update β x y) (H : A.Data p ℓ) (hz : z ∈ A.D) :
    0 ≤ A.reg β x y z := by
  unfold reg
  linarith only [h.sub H.cvx z hz]

lemma Update.reg_segment (h : A.Update β x y) (H : A.Data p ℓ)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    y+a • (x-y) ∈ A.D ∧ A.reg β x y (y+a • (x-y)) ≤ a*A.reg β x y x := by
  have hx := H.cvx.2 h.1 h.2.1 ha (sub_nonneg.mpr ha') (add_sub_cancel a 1)
  have e : a • x + (1-a) • y = y + a • (x-y) := by module
  constructor
  · rw [← e]
    exact H.cvx.1 h.1 h.2.1 ha (sub_nonneg.mpr ha') (add_sub_cancel a 1)
  rw [e,smul_eq_mul,smul_eq_mul] at hx
  unfold reg
  rw [add_sub_cancel_left,real_inner_smul_right]
  linarith only [hx]

end Split
end PL01.Family.PG
