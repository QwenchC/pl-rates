import Papers.JuncoQuadratics
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}

def Eight (x y : ℝ) := |x-y|<1/(2*10^8)
def Line (p ℓ q h R : ℝ) : Prop :=
  Eight (benchmark p ℓ) q ∧ ∃ β r,Best p ℓ β r ∧ Eight (1/β) h ∧ Eight r R

lemma eight_of {x l h r : ℝ} (hx : x∈Ioo l r) (hl : h-1/(2*10^8)≤l) (hu : r≤h+1/(2*10^8)) :
    Eight x h := by
  rw [Eight,abs_lt];constructor <;> linarith only [hl,hu,hx.1,hx.2]

lemma row {q h r a b c d i j : ℝ} (ht : benchmark p ℓ∈Ioo i j)
    (hw : OptimumDigits p ℓ a b c d)
    (hq : q-1/(2*10^8)≤ i) (hq' : j≤q+1/(2*10^8))
    (hh : h-1/(2*10^8)≤a) (hh' : b≤h+1/(2*10^8))
    (hr : r-1/(2*10^8)≤c) (hr' : d≤r+1/(2*10^8)) : Line p ℓ q h r := by
  obtain ⟨β,y,hb,hv,hy⟩ := hw
  exact ⟨eight_of ht hq hq',β,y,hb,eight_of hv hh hh',eight_of hy hr hr'⟩

end PL01.Family.PG.Transfer.Columns
