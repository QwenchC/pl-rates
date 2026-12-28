import Papers.GladeRows
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Ladder
variable {ι κ₀ : Type} [Fintype ι] [Fintype κ₀]
variable {f g ρ q v w u : ι → ℝ} {x y z c d b r s t e u₀' ℓ α m₁ : ℝ}

namespace Book
variable {J : Chart ι κ₀} {M : Book ι κ₀} {i j h k : ℚ}
  {p P : ι ⊕ κ₀ → ℝ} {σ : ι → ℝ}

namespace Witness
variable (F : Witness M J)

lemma value_turn (A : M.Sound J c) (hh : 0<h) :
    0<OracleGame.Ladder.avg (F.zero h) M.zprice+β*(F.turn h).r^2+M.pad ∧
    M.depth<OracleGame.Ladder.avg (F.zero h) M.time+Noise.M*F.rate h := by
  have he := F.fees h hh
  let t := F.rate h/(1+F.rate h)
  have hn := he.nonneg
  have hp : 0<1+F.rate h := by positivity
  have ht : t∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg hn hp.le,(div_le_one hp).mpr (by linarith)⟩
  let g := linear M.zcost M.rad 1 (F.zero h)
  have h₁ : M.motion t (F.zero h)=fun i => (g i+F.rate h*M.time i)/(1+F.rate h) := by
    ext i
    unfold motion t g linear
    field_simp
    ring
  have hv : M.Select t (F.zero h) := by
    intro i
    rw [h₁,avg_dvd,avg_add,avg_scale]
    apply div_le_div_of_nonneg_right _ hp.le
    have hc := he.free
    unfold g
    linarith only [hc,he.line i]
  obtain ⟨h₂,h₃⟩ := A.turn _ ht _ (F.actual _ hh).prob hv
  refine ⟨h₂,?_⟩
  unfold t at h₃
  field_simp at h₃
  linarith only [h₃]

lemma tangent (hh : 0<h) (hσ : Prob σ) :
    M.fee J-cost M.zcost M.rad 1 σ+(OracleGame.Ladder.avg σ M.rad-(F.turn h).r)^2/2≤
      F.top h+F.rate h*(OracleGame.Ladder.avg σ M.time-M.depth*h) := by
  have hv := (F.fees h hh).compare hσ
  unfold linear at hv
  rw [avg_add,avg_scale,avg_add,avg_scale] at hv
  rw [top,turn,cost,cost]
  dsimp only
  linarith only [hv]

lemma tip (A : M.Sound J c) (hh : 0<h) :
    (h:ℝ)*(F.turn h).b+(F.turn h).r^2/2 ≤ (F.turn h).k := by
  have he := F.tangent hh (pure_ok J.far)
  have hf : M.rad J.far=0 := A.farR
  have hg : M.zcost J.far=M.fee J := add_eq_left.mpr A.farP
  rw [cost,avg_pure,avg_pure,avg_pure,A.start,hf,hg,turn] at he
  dsimp only [turn] at he ⊢
  linarith only [he]

lemma all_turn (hh : 0<h) (hi : 0< i) :
    (F.turn i).k+((F.turn i).r-(F.turn h).r)^2/2≤
    (F.turn h).k+(F.turn h).b*((i:ℝ)-h) := by
  have ht := F.actual i hi
  have hv := F.tangent hh ht.prob
  have hb := mul_le_mul_of_nonneg_left ht.bound (F.fees h hh).nonneg
  simp only [turn,top] at hv ⊢
  linarith only [hv,hb]

lemma rate_le (A : M.Sound J c) (hh : 0<h) :
    κ*M.depth^2*(1-h)≤(F.turn h).b := by
  have ht := (F.value_turn A hh).2
  have h₀ := F.actual _ hh
  rw [turn,κ]
  dsimp only
  have := mp
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (ht.trans_le
    (add_le_add h₀.bound le_rfl)).le A.dp.le]
end Witness
end Book

end PL01.Family.Coin.Noise.Compute
