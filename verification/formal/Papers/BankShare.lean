import Papers.BankNode
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave
open Cert
namespace Node
variable (N : Node B t q y)
include N

lemma s_min : sTop q ℓ y ≤ sBot q ℓ y*B.S t := by
  have hh := N.box.hq
  have hz := B.run.hz
  have hg := gp B.run.lt B.run.right
  have hp := Mirror.origin_pos N.kind
  have hb : 0≤ t+B.z := by linarith only [N.ht.1]
  have he := Orbit.gamma_min B.run.lt B.run.ht N.ht
  have h1 : (t+B.z)*((1-ℓ)*B.z/2)*gamma ℓ B.z ≤ R ℓ t*B.S t := by
    have hr := mul_nonneg (Rp B.run.lt B.run.right).le (B.run.nn _ B.first_mem).1
    linear_combination avg_lower N.box.lnn N.kind N.ht + hr +
      (t+B.z)*gamma ℓ B.z*Mirror.origin_ge N.kind+(t+B.z)*Mirror.origin B/2*he
  have h2 : 2*(1-q)*R ℓ t ≤ gamma ℓ B.z*sBot q ℓ y := by
    rw [N.hq,N.hy,show sBot (B.z^2) ℓ (t/B.z)=
      Mirror.Tile.major (B.z^2) ℓ (t/B.z) by
        unfold sBot ww Cert.nn Mirror.Tile.major;ring]
    exact major_bound N.ht
  have hs := (B.run.nn _ N.ht).1
  have hw := N.box.wzp
  apply le_of_mul_le_mul_left _ hg
  have h3 : (1-ℓ)*q*(1+y)=(t+B.z)*(1-ℓ)*B.z := by rw [N.tz,N.hq];ring
  rw [sTop,h3]
  linear_combination 2*(1-q)*h1+B.S t*h2

lemma s_max : B.S t<1 := by
  apply (B.run.s_max N.ht).trans_lt
  exact N.kind.elim (fun h => h.unit) (fun h => h.unit)

lemma fraction (hm : Mirror.Weave.ratio B≤ m) :
    Mirror.Weave.ratio B*(1-B.S t)*(sBot q ℓ y-m*y*sTop q ℓ y) ≤
    m*(sBot q ℓ y-sTop q ℓ y)*(1-Mirror.Weave.ratio B*y*B.S t) := by
  have hp := rp B
  have h₁ := hp.le.trans hm
  have h₂ := sub_nonneg.mpr N.s_max.le
  have h₃ : 0≤1-Mirror.Weave.ratio B*y := sub_nonneg.mpr
    ((mul_le_of_le_one_right hp.le N.box.hy.2).trans (ru B))
  have h₅ := (N.box.st.trans N.box.sb.le)
  -- First increase the ratio, then lower S at fixed m.
  linear_combination (1-B.S t)*sBot q ℓ y*hm + m*(1-Mirror.Weave.ratio B*y)*N.s_min

end Node

end PL01.Family.PG.Transfer.Seed.Bank
