import Papers.JuncoCertified
import Papers.EncloseExtras
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}
open PL01.Family.Bounds
variable {a b c d : ℤ}

def fa (p ℓ : ℝ) := left p ℓ 1 0
def fb (p ℓ : ℝ) := right p ℓ 1 0
def fc (p ℓ : ℝ) := left p ℓ 0 1
def fd (p ℓ : ℝ) := right p ℓ 0 1
def weight (ℓ z : ℝ) := W z*V ℓ z

lemma capital (L : Frame p ℓ) (hz : |z|<1) :
    L.A z=W z*fa p ℓ z ∧ L.C z=V ℓ z*fb p ℓ z ∧
    L.B z=W z*fc p ℓ z ∧ L.D z=V ℓ z*fd p ℓ z := by
  have h₀ : First p ℓ 1 0 := ⟨L.toDomain,by norm_num,by norm_num⟩
  have h₁ : First p ℓ 0 1 := ⟨L.toDomain,by norm_num,by norm_num⟩
  have h := h₀.evaluated L hz
  have g := h₁.evaluated L hz
  simp only [mul_one,mul_zero,zero_add,add_zero] at h g
  exact ⟨h.1.symm,h.2.symm,g.1.symm,g.2.symm⟩

lemma entries (L : Frame p ℓ) (h : 0<z) (hu : z<1) :
    L.diag z=weight ℓ z*(fa p ℓ z*fd p ℓ z+fb p ℓ z*fc p ℓ z) ∧
    L.G z=2*weight ℓ z*fa p ℓ z*fc p ℓ z/z ∧
    L.J z=2*weight ℓ z*fb p ℓ z*fd p ℓ z/z := by
  have hz : |z|<1 := (abs_of_pos h).trans_lt hu
  obtain ⟨ha,hc,hb,hd⟩ := capital L hz
  have hw := wp hz
  have hv := vp L.lt hz
  unfold weight
  refine ⟨?_,?_,?_⟩
  · rw [Frame.diag,ha,hb,hc,hd];ring
  · apply mul_left_cancel₀ h.ne'
    rw [← L.top_eq,Frame.top,ha,hb]
    field_simp
  apply mul_left_cancel₀ h.ne'
  rw [← L.bot_eq,Frame.bot,hc,hd]
  field_simp

lemma box_at {n : ℤ} : Box (q n) n n := ⟨le_rfl,le_rfl⟩
lemma left_end {x : ℝ} {e f : ℤ} (h : x∈Icc (q e) (q f)) : Box x e f := ⟨h.1,h.2⟩
lemma positions {e f : ℤ} (H : decide (0<e ∧ e≤f ∧ 3*f≤2*D)=true) :
    0<q e ∧ q e≤q f ∧ q f≤2/3 := by
  obtain ⟨hl,hh,hu⟩ := of_decide_eq_true H
  refine ⟨div_pos (by exact_mod_cast hl) plus,ord hh,?_⟩
  rw [q,div_le_div_iff₀ plus (by norm_num)]
  rw [mul_comm]
  exact_mod_cast hu

end PL01.Family.PG.Transfer.Columns
