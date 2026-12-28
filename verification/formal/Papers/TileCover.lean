import Papers.TileBoxXM
import Papers.TileBoxXP
import Papers.TileBoxFM
import Papers.TileBoxFP
import Papers.TileBoxSM
import Papers.TileBoxSP
import Papers.TileBoxLM
import Papers.TileBoxLP
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ}

def hp (q : ℝ) := if q≤2/5 then (1/3:ℝ) else 7/8

lemma hp_pos (q : ℝ) : 0<hp q := by unfold hp;split <;> norm_num
lemma hp_lt (q : ℝ) : hp q<1 := by unfold hp;split <;> norm_num
lemma hp_gt (h : q<1) : 1/2*q<hp q := by unfold hp;split <;> linarith

lemma affinely (ha : a≤q) (hb : q≤b) : ∃ x∈Icc (0:ℝ) 1, a+(b-a)*x=q := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  have hd := sub_pos.mpr h
  exact ⟨(q-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr ha) hd.le,
    (div_le_iff₀ hd).mpr (by linarith)⟩,by rw [mul_div_cancel₀ _ hd.ne'];ring⟩

lemma param (hl : -1≤ℓ) (hu : ℓ≤3/4) : ∃ r∈Icc (0:ℝ) 1,
    (ℓ= -r ∧ max ℓ 0=0) ∨ (ℓ=3/4*r ∧ max ℓ 0=3/4*r) := by
  rcases le_total ℓ 0 with h|h
  · exact ⟨-ℓ,⟨by linarith,by linarith⟩,Or.inl ⟨by ring,max_eq_right h⟩⟩
  exact ⟨4/3*ℓ,⟨by linarith,by linarith⟩,Or.inr ⟨by ring,by rw [max_eq_left h];ring⟩⟩

theorem far (hl : -1≤ℓ) (hu : ℓ≤3/4) (he : quota ℓ (max ℓ 0)≤q) (hq : q≤1) :
    Gate q ℓ := by
  obtain ⟨x,hx,eq⟩ := affinely he hq
  rw [← eq]
  have hz : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨r,hr,⟨ha,hb⟩|⟨ha,hb⟩⟩ := param hl hu
  · rw [hb,ha];exact boxXM hx hr hz
  rw [hb,ha];exact boxXP hx hr hz

theorem light (hl : -1≤ℓ) (hu : ℓ≤3/4) (hq : 0≤q) (he : q≤quota ℓ (max ℓ 0))
    (hy : y∈Icc (0:ℝ) 1) : Sun q ℓ (max ℓ 0) y := by
  obtain ⟨x,hx,eq⟩ := affinely hq he
  simp only [zero_add,sub_zero] at eq
  rw [← eq]
  obtain ⟨r,hr,⟨ha,hb⟩|⟨ha,hb⟩⟩ := param hl hu
  · rw [hb,ha];exact boxFM hx hr hy
  rw [hb,ha];exact boxFP hx hr hy

theorem shadow (hl : -1≤ℓ) (hu : ℓ≤3/4) (hq : 0≤q) (he : q≤quota ℓ (max ℓ 0))
    (hy : y∈Icc (-1:ℝ) 0) : Shade q ℓ (max ℓ 0) y (hp q) := by
  have hz : -y∈Icc (0:ℝ) 1 := ⟨neg_nonneg.mpr hy.2,by linarith only [hy.1]⟩
  unfold hp
  split
  next h =>
    obtain ⟨x,hx,eq⟩ := affinely hq h
    simp only [zero_add,sub_zero] at eq
    rw [← eq]
    obtain ⟨r,hr,⟨ha,hb⟩|⟨ha,hb⟩⟩ := param hl hu
    · rw [hb,ha];simpa only [neg_neg] using boxSM hx hr hz
    rw [hb,ha];simpa only [neg_neg] using boxSP hx hr hz
  next h =>
    obtain ⟨x,hx,eq⟩ := affinely (le_of_not_ge h) he
    rw [← eq]
    obtain ⟨r,hr,⟨ha,hb⟩|⟨ha,hb⟩⟩ := param hl hu
    · rw [hb,ha];simpa only [neg_neg] using boxLM hx hr hz
    rw [hb,ha];simpa only [neg_neg] using boxLP hx hr hz

end PL01.Family.PG.Transfer.Seed.Mirror.Tile
