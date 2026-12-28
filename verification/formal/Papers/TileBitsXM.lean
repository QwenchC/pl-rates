import Papers.TilePolys
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def XMcoef : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := quota ℓ u+(1-quota ℓ u)*X
  315-shape (ℓ*q)-1
lemma XMcoef_ok : XMcoef.OK thin := by decide +kernel

def XMbound : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := quota ℓ u+(1-quota ℓ u)*X
  obstruct q ℓ
lemma XMbound_ok : XMbound.OK thin := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Tile
