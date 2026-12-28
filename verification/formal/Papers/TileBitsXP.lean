import Papers.TilePolys
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def XPcoef : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := quota ℓ u+(1-quota ℓ u)*X
  315-shape (ℓ*q)-1
lemma XPcoef_ok : XPcoef.OK thin := by decide +kernel

def XPbound : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := quota ℓ u+(1-quota ℓ u)*X
  obstruct q ℓ
lemma XPbound_ok : XPbound.OK thin := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Tile
