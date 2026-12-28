import Family.AMass
/-! A dimension-free trajectory certificate on arbitrary finite grids. -/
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

omit [CompleteSpace E]
open scoped Classical
variable {S : Finset ℝ} {w : ℝ → ℝ} {B : ℝ → ι → ℝ}
variable {T : Set ℝ} {D : ℝ → E} {H : ι → ℝ} {ε : ℝ}


structure Net (g : ι → E) (H : ι → ℝ) (b : ℝ) (T : Set ℝ)
    (B : ℝ → ι → ℝ) (D : ℝ → E) : Prop where
  up : Monotone B
  stop : D b=0
  lip : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → ‖D s-D t‖ ≤ t-s
  wall : ∀ s ∈ T, ∀ i, H i ≤ s^2/2+⟪g i,D s⟫
  tight : ∀ i, ∀ s ∈ T, ∀ t ∈ T, s ≤ t → B s i < B t i →
    s^2/2+⟪g i,D s⟫ ≤ H i+‖g i‖*(t-s)
  secant : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → ∀ r ∈ Icc s t,
    ‖D s-D t-(t-s) • unit (center g (B r))‖ ≤ (t-s)*rangeCost g (B s) (B t)

def relax (H : ι → ℝ) (ε : ℝ) (i : ι) := H i-ε
def bias (H : ι → ℝ) (j : Index ι S) := dates j ^ 2/2-H j.1

lemma finite_net (h : Possible g H b D) (h0 : 0 ∈ S) (hb : b ∈ S)
    (hs : ∀ t ∈ S, t ∈ Icc 0 b) (he : 0 < ε) :
    ∃ B D', Net g (relax H ε) b (S:Set ℝ) B D' ∧
      ∀ t i, B t i ∈ Icc 0 (b/ε) := by
  obtain ⟨w,V,m,hv⟩ := h.1.grid hs
  let G := walls S g
  let C := bias (S:=S) (relax H ε)
  have hc (j : Index ι S) : ε ≤ C j+⟪G j,tail S V (dates j)⟫ := by
    obtain ⟨i,t,ht⟩ := j
    change ε ≤ t^2/2-(H i-ε)+⟪g i,tail S V t⟫
    rw [(hv t ht).2]
    linarith only [h.2 t (hs _ ht) i]
  obtain ⟨x,hx,hl⟩ := minimize m h0 (fun t ht => (hv t ht).1) he hc
  let Y := tail S (fieldV w G dates x)
  have kl (t : ↥S) (i : ι) :
      relax H ε i ≤ t.val^2/2+⟪g i,Y t.val⟫ ∧
      (0 < x (i,t) → t.val^2/2+⟪g i,Y t.val⟫ = relax H ε i) := by
    have e := hx.kkt m h0 (i,t)
    change 0 ≤ t.val^2/2-relax H ε i+⟪g i,Y t.val⟫ ∧
      (0 < x (i,t) → t.val^2/2-relax H ε i+⟪g i,Y t.val⟫ = 0) at e
    exact ⟨by linarith only [e.1],fun hp => by linarith only [e.2 hp]⟩
  refine ⟨mass x,Y,⟨mass_up hx.nn,m.stop hb,fun _ hi _ hj => m.lip hi hj,
    fun t ht i => (kl ⟨t,ht⟩ i).1,?_,?_⟩,?_⟩
  · intro i s hs' t _ _ hq
    obtain ⟨r,hr,ht,hp⟩ := mass_jump hx.nn i hq
    exact wall_near (hs _ hs').1 hr.le ht (m.lip (G:=G) (τ:=dates) (ν:=x)
      hs' r.property hr.le) ((kl r i).2 hp)
  · exact fun _ hs _ ht hst _ hr => m.approx (mass_up hx.nn) (score x g) hs ht hst hr
  · intro t i
    exact ⟨Finset.sum_nonneg (fun _ _ => ite_nonneg (hx.nn _) le_rfl),
      (mass_cost hx.nn t i).trans hl⟩
