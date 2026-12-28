import Family.ADeriv
/-! Eliminating the lifted time variable yields a closed-form segment. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp
namespace Arcs
open Module Submodule
variable {ι : Type*} [Fintype ι] {g : ι → E} {I J : Finset ι}
variable {a b c d r s t z : ℝ} {x y q : E} {U : ℝ → E} {Z : ℝ → ℝ}

open scoped Classical
variable {S : Finset ℝ} {w : ℝ → ℝ} {B : ℝ → ι → ℝ}
variable {T : Set ℝ} {D : ℝ → E} {H : ι → ℝ} {ε : ℝ}


omit [CompleteSpace E] in
lemma radial (he : x=y+(t*scale x) • q) (ho : ⟪y,q⟫=0) :
    ‖q‖*t < 1 ∧ unit x = speed q (unit y) t := by
  have hx := scale_pos x
  have hy := scale_pos y
  have hs : (scale x)^2*(1-(‖q‖*t)^2)=(scale y)^2 := by
    have h₁ := congrArg (fun v => ‖v‖^2) he
    rw [norm_add_sq_real,real_inner_smul_right,ho,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h₁
    linarith only [h₁,scale_sq x,scale_sq y]
  have hy' : 0 < 1-(‖q‖*t)^2 := pos_of_mul_pos_right
    (hs.symm ▸ sq_pos_of_pos hy) (sq_nonneg _)
  have hf : PairTest.ordinate (‖q‖*t) = scale y/scale x := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (div_nonneg hy.le hx.le)).mp
    rw [div_pow,sq_sqrt hy'.le,eq_div_iff (by positivity)]
    rw [mul_comm,hs]
  refine ⟨by nlinarith only [hy'],?_⟩
  rw [speed,hf,unit,unit,smul_smul,show (scale y/scale x)*(scale y)⁻¹=(scale x)⁻¹ by
    field_simp]
  calc
    _ = (scale x)⁻¹ • (y+(t*scale x) • q) := congrArg ((scale x)⁻¹ • ·) he
    _ = _ := by rw [smul_add,smul_smul,show (scale x)⁻¹*(t*scale x)=t by field_simp,add_comm]

def Segment (g : ι → E) (D : ℝ → E) (s t : ℝ) : Prop :=
  ∃ I : Finset ι, ∃ A : E, ‖A‖ ≤ 1 ∧ ⟪A,normal g I⟫=0 ∧ ‖normal g I‖*t ≤ 1 ∧
    ∀ r ∈ Icc s t, D r + track (normal g I) A r=D s + track (normal g I) A s

def DataArc (q A x y : E) (s t : ℝ) :=
  ‖A‖ ≤ 1 ∧ ⟪A,q⟫=0 ∧ ‖q‖*t ≤ 1 ∧ y+track q A t=x+track q A s

theorem Net.segment (h : Net g H b (Icc 0 b) B D) (hs : 0 < s) (ht : t < b)
    (hst : s ≤ t) (hp : Piece g (vector g B) (clock (vector g B)) s t) :
    Segment g D s t := by
  obtain ⟨I,y,ho,he⟩ := hp
  let q := normal g I
  have hh (r : ℝ) (hr : r ∈ Icc s t) : ‖q‖*r < 1 ∧
      unit (vector g B r) = speed q (unit y) r :=
    radial (he r hr) ho
  refine ⟨I,unit y,unit_bd _,by rw [unit,real_inner_smul_left,ho,mul_zero],
    (hh t (right_mem_Icc.mpr hst)).1.le,?_⟩
  intro r hr
  let P := fun r => D r+track q (unit y) r
  have hc : ContinuousOn P (Icc s r) :=
    (h.cont.mono (Icc_subset_Icc hs.le (hr.2.trans ht.le))).add (track_fixed _ _).continuousOn
  have hd (u : ℝ) (hu : u ∈ Ioo s r) : HasDerivAt P 0 u := by
    obtain ⟨hv,hw⟩ := hh u ⟨hu.1.le,hu.2.le.trans hr.2⟩
    have hu' : u ∈ Ioo 0 b := ⟨hs.trans hu.1,(hu.2.trans_le hr.2).trans ht⟩
    have e := (h.derivative hu').add (track_deriv q (unit y) hu'.1 hv)
    rw [hw,neg_add_cancel] at e
    exact e
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f':=fun _ => (0:E))
    hr.1 hc hd (continuous_const.intervalIntegrable _ _)
  rw [intervalIntegral.integral_zero] at e
  exact sub_eq_zero.mp e.symm

def At (g : ι → E) (H : ι → ℝ) (t : ℝ) (x : E) := ∀ i,H i ≤ t^2/2+⟪g i,x⟫

def plot (q A x : E) (s r : ℝ) := x+track q A s-track q A r

def Single (g : ι → E) (H : ι → ℝ) (s t : ℝ) (x y : E) :=
  ∃ I : Finset ι, ∃ A : E, DataArc (normal g I) A x y s t ∧
    ∀ r ∈ Icc s t, At g H r (plot (normal g I) A x s r)

def Route (g : ι → E) (H : ι → ℝ) (b : ℝ) : ℕ → ℝ → ℝ → E → E → Prop
  | 0,s,t,x,y => s=t ∧ x=y ∧ At g H s x
  | k+1,s,t,x,y => (s=t ∧ x=y ∧ At g H s x) ∨ ∃ u v m n, s ≤ u ∧ u ≤ v ∧ v ≤ t ∧
      ‖m‖ ≤ b ∧ ‖n‖ ≤ b ∧ Route g H b k s u x m ∧ Single g H u v m n ∧ Route g H b k v t n y

lemma Net.to_route (h : Net g H b (Icc 0 b) B D) (hs : 0 < s) (ht : t < b)
    (hst : s ≤ t) (k : ℕ) (hp : Chain (Piece g (vector g B) (clock (vector g B))) k s t) :
    Route g H b k s t (D s) (D t) := by
  have wall : At g H s (D s) := h.wall _ ⟨hs.le,hst.trans ht.le⟩
  have hb (r : ℝ) (hr : r ∈ Icc 0 b) : ‖D r‖ ≤ b := by
    have hl := h.lip _ hr _ ⟨hr.1.trans hr.2,le_rfl⟩ hr.2
    rw [h.stop,sub_zero] at hl
    linarith only [hl,hr.1]
  induction k generalizing s t with
  | zero =>
    change s=t at hp;subst t
    exact ⟨rfl,rfl,wall⟩
  | succ k ih =>
    rcases hp with rfl|⟨u,v,hu,hv,huv,hl,hm,hr⟩
    · exact .inl ⟨rfl,rfl,wall⟩
    have he := hs.trans_le hu
    have hv' := huv.trans_lt ht
    have h' := he.trans_le hv
    have ht' := hv.trans_lt hv'
    refine .inr ⟨u,v,D u,D v,hu,hv,huv,hb _ ⟨he.le,ht'.le⟩,hb _ ⟨h'.le,hv'.le⟩,
      ih hs ht' hu hl wall,?_,ih h' ht huv hr (h.wall _ ⟨h'.le,hv'.le⟩)⟩
    obtain ⟨I,A,ha,ho,hs',he'⟩ := h.segment he hv' hv hm
    refine ⟨I,A,⟨ha,ho,hs',he' v (right_mem_Icc.mpr hv)⟩,?_⟩
    intro r hr
    rw [plot,←he' r hr,add_sub_cancel_right]
    exact h.wall r ⟨he.le.trans hr.1,hr.2.trans hv'.le⟩

theorem Net.finite (h : Net g H b (Icc 0 b) B D) (hs : 0 < s) (ht : t < b)
    (hst : s ≤ t) :
    Route g H b (2^Fintype.card ι) s t (D s) (D t) :=
  h.to_route hs ht hst _ ((h.law hs ht).pieces hst)
