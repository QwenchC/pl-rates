import Papers.GladeSource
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

lemma pay_zero (h : ℚ) :
    (F.plan.bend h).l = OracleGame.Ladder.avg (F.zero h) (fun i => M.L (.inl i))+
      (OracleGame.Ladder.avg (F.zero h) M.zprice+β*(F.turn h).r^2)+2*M.pad := by
  simp only [plan,Plan.bend,turn,top,cost,β]
  unfold zcost zprice
  rw [avg_add]
  ring
lemma grounded (A : M.Sound J c) (hh : 0<h) : 0≤(F.plan.bend h).l := by
  rw [F.pay_zero]
  have hv := (F.actual h hh).prob.ge (f:=fun i => M.L (.inl i)) (fun i _ => A.ll _)
  linarith only [hv,(F.value_turn A hh).1,A.ep]
lemma crossing (A : M.Sound J c) (hh : 0<h) (hj : 0<j) :
    Cross 0 j (F.plan.bend h) (F.line j) := by
  have he := F.transport (g:=Sum.inl) (F.actual h hh).prob hj
  have e : OracleGame.Ladder.avg (F.zero h) (fun i => J.idx (.inl i))=0 := (F.actual _ hh).prob.const _
  rw [e,mul_zero,zero_mul,add_zero] at he
  rw [Cross,F.pay_zero,sub_zero]
  have hz := mul_pos (show 0<(j:ℝ) by exact_mod_cast hj) (F.value_turn A hh).1
  simp only [Plan.bend,plan,turn,line] at he hz ⊢
  unfold zprice rad at hz ⊢
  linarith only [he,hz,A.ep,mul_pos (show 0<(j:ℝ) by exact_mod_cast hj) A.ep]

lemma far (A : M.Sound J c) (hj : 0<j) : Cross 0 j F.plan.far (F.line j) := by
  have hh := F.lower_row hj J.B
  rw [J.zero,A.farP,A.farR] at hh
  simp only [Cross,plan,Plan.far,fee,line,sub_zero] at hh ⊢
  linarith only [hh,A.ep,mul_pos (show 0<(j:ℝ) by exact_mod_cast hj) A.ep]

theorem works (A : M.Sound J c) : Valid c F.plan := by
  have ep := A.ep
  have hp : 0≤M.fee J := A.ll _
  refine ⟨add_nonneg hp (by positivity),add_nonneg A.α ep.le,sqrt_nonneg _,?_,A.disk.le,?_,
    fun _ hj => F.value A hj,fun _ hi _ hj => F.cross hi hj,fun _ hj => F.far A hj,
    ?_,fun _ hv => F.rate_le A hv.1,fun _ hv => F.tip A hv.1,
    fun _ hv _ hw => F.all_turn hv.1 hw.1,fun _ hv => F.grounded A hv.1,
    fun _ hv _ hj => F.crossing A hv.1 hj⟩
  · change √M.depth^4≤M.depth^2
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt A.dp.le]
  · intro i hi
    have he := (F.standard _ hi).prob
    exact ⟨he.ge (fun i _ => A.ll i),he.ge (fun i _ => A.rr i),(F.prices _ hi).nonneg⟩
  intro v hv
  exact (F.actual _ hv.1).prob.ge (fun i _ => A.rr (.inl i))
end Witness

theorem Sound.lower (A : M.Sound J c) : M.reward c J≤H c := by
  rw [reward,add_assoc _ (m*_) (n*_)]
  exact score_le ((setup A).works A) A.cp.le
end Book

end PL01.Family.Coin.Noise.Compute
