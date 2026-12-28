import Papers.ActionSweep
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β r h t s a b K U M C ε : ℝ} {x y z g d G : E}

namespace Model
variable (B : Model E p ℓ β)

variable {S W l u : ℝ → ℝ} {V : ℝ → E → ℝ}
def Touch (a : ℝ) (S W : ℝ → ℝ) (V : ℝ → E → ℝ) : Prop :=
  ∀ M > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] a, ∀ z∈B.D, ‖z‖≤S t*M →
    -ε≤barrier W (B.F 0) V t z (B.F z)

variable {B}
theorem Sweep.singular (hab : a<b) (hx : x∈B.D)
    (P : ∀ s∈Ioc a b,B.Sweep s b S W l u V C) (ha : B.Touch a S W V) :
    V b x≤W b*(B.F x-B.F 0) := by
  have h := P b (right_mem_Ioc.mpr hab)
  have hp := h.ps b (right_mem_Icc.mpr le_rfl)
  let M := max 1 (‖x‖/S b)
  let d := C*(1+‖B.g0‖)+1
  have hm : 1≤M := le_max_left _ _
  have hd : 0≤d := by have := h.lc;unfold d;positivity
  have hr : ‖x‖≤S b*M := (div_le_iff₀' hp).mp (le_max_right _ _)
  have hv := zero_lt_one.trans_le (inflate_one hm hd hab.le)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨s,hs,h1⟩ := ((ha _ hv ε he).and (Ioo_mem_nhdsGT hab)).exists
  have A := P s (Ioo_subset_Ioc_self h1)
  have hh : -ε≤barrier W (B.F 0) V b x (B.F x) := by
    refine A.reach h1.2.le hx hm hr (fun z hz h2 => hs z hz ?_)
    exact h2.trans (mul_le_mul_of_nonneg_left (inflate_upper hm hd h1.1.le)
      (A.ps _ (left_mem_Icc.mpr h1.2.le)).le)
  unfold barrier at hh
  linarith only [hh]
end Model
end PL01.Family.PG.Action
