import Papers.MintBids094
noncomputable section
namespace PL01.Family.Coin.Noise.Price.Game094
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000

lemma accepted : bids.run.test price := by decide +kernel

theorem charge (G : Market) : price.due G≤0 := Book.pay _ bids.valid accepted G

end PL01.Family.Coin.Noise.Price.Game094
