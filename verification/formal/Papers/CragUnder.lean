import Papers.CragShift
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}
variable {S : Spec} {T : Set Tick} {L R X Y Z : Tick}

namespace Chain
variable (G : Chain S T L R)
include G

lemma small_shift (hv : ∀ X∈T,S.reserve X)
    (hi : ∀ X∈T,Mean.level S.ell p+S.diff (Mean.radius X.pt) (Mean.radius p)<S.k X-X.slope*X.time) :
    ∃ t>0,∀ X∈T,S.reserve (slide t X) ∧
      Mean.level S.ell p+S.diff (Mean.radius X.pt) (Mean.radius p)≤S.k X-X.slope*(X.time+t) := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ),∀ X∈T,S.reserve (slide t X) ∧
      Mean.level S.ell p+S.diff (Mean.radius X.pt) (Mean.radius p)≤S.k X-X.slope*(X.time+t) := by
    apply (eventually_all_finite G.fin).mpr
    intro X hX
    have hf : ContinuousAt (fun t : ℝ => S.k X-X.slope*(X.time+t)) 0 := by fun_prop
    have h₁ := hv X hX
    unfold Spec.reserve at h₁
    exact (hf.eventually (lt_mem_nhds (by simpa using h₁))).and
      ((hf.eventually (lt_mem_nhds (by simpa using hi X hX))).mono fun _ h => le_of_lt h)
  exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ),0< t from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

lemma new_slope (p : Label) (ht : 0< t) :
    ∃ s,κ*S.goal≤ s ∧ ∀ X∈T,S.line ⟨p,0,s⟩ (slide t X) := by
  have h : ∀ᶠ s in atTop,∀ X∈T,S.line ⟨p,0,s⟩ (slide t X) := by
    apply (eventually_all_finite G.fin).mpr
    intro X hX
    have he := add_pos_of_nonneg_of_pos (G.range _ hX).1 ht
    filter_upwards [eventually_ge_atTop ((S.k X+S.diff (Mean.radius p) (Mean.radius X.pt)-
      Mean.level S.ell p)/(X.time+t))] with s hs
    rw [div_le_iff₀ he] at hs
    change S.k X+S.diff (Mean.radius p) (Mean.radius X.pt)≤Mean.level S.ell p+s*(X.time+t-0)
    linarith only [hs]
  exact ((eventually_ge_atTop _).and h).exists

lemma prepend (hv : ∀ X∈T,S.reserve X)
    (hi : ∀ X∈T,Mean.level S.ell p+S.diff (Mean.radius X.pt) (Mean.radius p)<S.k X-X.slope*X.time)
    (hw : S.k L-Mean.level S.ell p≤S.tol) (hg : Stable S.c S.data S.star p) :
    ∃ U X Y,Chain S U X Y ∧ X.pt=p ∧ Y.pt=R.pt ∧ ∀ Z∈U,Z≠X → S.reserve Z := by
  obtain ⟨t,ht,hh⟩ := G.small_shift hv hi
  obtain ⟨s,hs,hf⟩ := G.new_slope p ht
  let X := Tick.mk p 0 s
  have hb (Y) (hY : Y∈T) : S.line (slide t Y) X := by
    change Mean.level S.ell p+S.diff (Mean.radius Y.pt) (Mean.radius p)≤S.k Y+Y.slope*(0-(Y.time+t))
    rw [zero_sub,mul_neg,←sub_eq_add_neg]
    exact (hh _ hY).2
  refine ⟨_,_,_,G.before X rfl hs hg ht hb hf hw,rfl,rfl,?_⟩
  rintro Z hz hn
  obtain ⟨Y,hY,rfl⟩ := (Set.mem_insert_iff.mp hz).resolve_left hn
  exact (hh _ hY).1
end Chain

end PL01.Family.Coin.Noise.OracleGame.Ladder
