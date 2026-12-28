import Papers.JuncoExact
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}
open PL01.Family.Bounds
variable {a b c d : ℤ}

/-- A pair of outward rounded integer evaluations at one rational center. -/
def test (a b c : ℤ) (e : Bool) (l r : ℤ) :=
  let C := Record.run a b c e 200
  decide (l*C.den ≤ C.l*D ∧ C.l*D ≤ (l+1)*C.den ∧
      r*C.den ≤ C.r*D ∧ C.r*D ≤ (r+1)*C.den)

def pad (c d : ℤ) := 9*(d-c)+100

lemma padded (h : Box z c d) (hc : 0≤q c) (hd : q d≤2/3) {f : ℕ → ℝ}
    (hf : ∀ i,|f i|≤1) {k t w : ℤ} (hp : (0:ℝ)<k)
    (he : (w:ℝ)=partialValue f (q c) 200*k) (hl : t*k≤w*D) (hu : w*D≤(t+1)*k) :
    Box (value f z) (t-pad c d) (t+1+pad c d) := by
  have h₀ := h.lo
  have h₁ := h.hi
  have h₂ : (t:ℝ)*k≤(w:ℝ)*D := by exact_mod_cast hl
  have h₃ : (w:ℝ)*D≤((t:ℝ)+1)*k := by exact_mod_cast hu
  rw [he,mul_right_comm] at h₂ h₃
  have hs := enclosure hf (show q c∈Icc (0:ℝ) (2/3) from ⟨hc,(h₀.trans h₁).trans hd⟩)
    (show z∈Icc (0:ℝ) (2/3) from ⟨hc.trans h₀,h₁.trans hd⟩) 200
  rw [abs_of_nonneg (sub_nonneg.mpr h₀),abs_le] at hs
  have hai := le_of_mul_le_mul_right h₂ hp
  have hbi := le_of_mul_le_mul_right h₃ hp
  constructor <;> unfold q pad <;> push_cast <;>
    norm_num [q,D] at hai hbi hs h₁ ⊢ <;> linarith only [hai,hbi,hs.1,hs.2,h₁]

lemma verified {e : Bool} {l r : ℤ} (H : Domain (params a) (params b))
    (h : Box z c d) (hc : 0≤q c) (hd : q d≤2/3) (ht : test a b c e l r=true) :
    Box (left (params a) (params b) (u e) (v e) z) (l-pad c d) (l+1+pad c d) ∧
    Box (right (params a) (params b) (u e) (v e) z) (r-pad c d) (r+1+pad c d) := by
  have ha : First (params a) (params b) (u e) (v e) :=
    ⟨H,by cases e <;> simp [u],by cases e <;> simp [v]⟩
  have hm := Record.correct a b c e 200
  simp only [test,decide_eq_true_eq] at ht
  exact ⟨padded h hc hd (fun i => (ha.bounds i).1) hm.pos hm.sumL ht.1 ht.2.1,
    padded h hc hd (fun i => (ha.bounds i).2.1) hm.pos hm.sumR ht.2.2.1 ht.2.2.2⟩

end PL01.Family.PG.Transfer.Columns
