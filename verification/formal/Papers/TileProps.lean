import Papers.TileEval
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
variable {x y z h r : ℝ}

structure Gate (q ℓ : ℝ) : Prop where
  coef : 0≤ 315-shape (ℓ*q)-1
  bound : 0≤ obstruct q ℓ

structure Sun (q ℓ u y : ℝ) : Prop where
  length : 0≤ 1-bias q ℓ u
  omega : 0≤ omega q ℓ u y (front q y) (1/2*q)-1/1000
  disc : 0≤ disc q ℓ (bias q ℓ u) y (front q y) (3/5)
  HA0 : 0≤ bright q ℓ u y (front q y) q
  EA0 : 0≤ short q ℓ y (front q y) (bright q ℓ u y (front q y) q)
  HB0 : 0≤ bright q ℓ u y (front q y) 1
  EB0 : 0≤ long q ℓ y (front q y) (bright q ℓ u y (front q y) 1)

structure Shade (q ℓ u y h : ℝ) : Prop where
  length : 0≤ 1-bias q ℓ u
  omega : 0≤ omega q ℓ u y (rear q y h) (speed q y h)
  disc : 0≤ disc q ℓ (bias q ℓ u) y (rear q y h) 1
  HA0 : 0≤ darkA q ℓ u y (rear q y h) (speed q y h) q
  EA0 : 0≤ short q ℓ y (rear q y h) (darkA q ℓ u y (rear q y h) (speed q y h) q)
  HB0 : 0≤ darkA q ℓ u y (rear q y h) (speed q y h) 1
  EB0 : 0≤ long q ℓ y (rear q y h) (darkA q ℓ u y (rear q y h) (speed q y h) 1)
  HA1 : 0≤ darkB q ℓ u y (rear q y h) (speed q y h) q
  EA1 : 0≤ short q ℓ y (rear q y h) (darkB q ℓ u y (rear q y h) (speed q y h) q)
  HB1 : 0≤ darkB q ℓ u y (rear q y h) (speed q y h) 1
  EB1 : 0≤ long q ℓ y (rear q y h) (darkB q ℓ u y (rear q y h) (speed q y h) 1)

lemma span {f : ℝ → ℝ} (hh : 0<h) (hr : 0<r) (hs : h+r=1)
    (hl : ∀ x∈Icc (0:ℝ) 1,0≤ f (h*x))
    (hu : ∀ x∈Icc (0:ℝ) 1,0≤ f (h+r*x)) (hz : z∈Icc (0:ℝ) 1) : 0≤ f z := by
  rcases le_total z h with a|a
  · have hx : z/h∈Icc (0:ℝ) 1 :=
      ⟨div_nonneg hz.1 hh.le,(div_le_iff₀ hh).mpr (by linarith)⟩
    simpa only [mul_div_cancel₀ _ hh.ne'] using hl _ hx
  have hx : (z-h)/r∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr a) hr.le,(div_le_iff₀ hr).mpr (by linarith only [hs,hz.2])⟩
  simpa only [mul_div_cancel₀ _ hr.ne',add_sub_cancel] using hu _ hx

end PL01.Family.PG.Transfer.Seed.Mirror.Tile
