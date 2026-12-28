import Papers.GladeBuild
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Ladder
variable {ι κ₀ : Type} [Fintype ι] [Fintype κ₀]
variable {f g ρ q v w u : ι → ℝ} {x y z c d b r s t e u₀' ℓ α m₁ : ℝ}

/-- Labels of a finite construction may be enumerated in either order. -/
structure Alignment (ι κ₀ : Type) (D : Deck) where
  left : ι ≃ D.Z
  right : κ₀ ≃ D.Ord

namespace Alignment
variable {D : Deck} (F : Alignment ι κ₀ D)
def chart : Chart ι κ₀ where
  far := F.left.symm ⟨_,D.chain.left⟩
  loc i := (F.right i).val
  pos i := D.pos _ (F.right i).property

def tag : ι ⊕ κ₀ → D.Id := Sum.elim (fun i => D.tip (F.left i)) (fun j => D.row (F.right j))
def book (d e : ℝ) : Book ι κ₀ :=
  ⟨fun i => D.fee (F.tag i),fun i => D.P (F.tag i),fun i => D.R₀ (F.tag i),
    fun i => D.time (D.tip (F.left i)),D.S.data.α,D.S.data.U,D.S.data.Xc,d,e⟩

omit [Fintype ι] [Fintype κ₀] in
lemma tag_idx (i : ι ⊕ κ₀) : F.chart.idx i=D.J (F.tag i) := by
  cases i with
  | inl i => exact (D.tip_idx _).symm
  | inr i => rfl

omit [Fintype ι] [Fintype κ₀] in
lemma far : F.tag F.chart.B=D.last := by simp [tag,chart,Chart.B,Deck.last]

omit [Fintype ι] [Fintype κ₀] in
lemma cover (q : Mean.Label) (hq : q∈D.menu.kept D.rows) : ∃ i,D.label (F.tag i)=q := by
  obtain ⟨i,rfl,hi⟩ := D.all_hit hq
  rcases i with _|⟨x|x⟩
  · exact (hi rfl).elim
  · exact ⟨.inl (F.left.symm x),by simp [tag,Deck.tip]⟩
  exact ⟨.inr (F.right.symm x),by simp [tag,Deck.row]⟩

def bar (ρ : ι ⊕ κ₀ → ℝ) : Mean.Label := ∑ i,ρ i • D.label (F.tag i)
lemma bar_mem {p : ι ⊕ κ₀ → ℝ} (hp : Prob p) :
    F.bar p∈closedConvexHull ℝ (D.menu.kept D.rows) :=
  convex_closedConvexHull.sum_mem (z:=fun i => D.label (F.tag i))
    (fun i _ => hp.pos i) hp.total (fun i _ => subset_closedConvexHull (D.label_mem (F.tag i)))

lemma idx_bar (p : ι ⊕ κ₀ → ℝ) : Mean.idx (F.bar p)=OracleGame.Ladder.avg p F.chart.idx := by
  simp only [Mean.idx,bar,Prod.fst_sum,Prod.smul_fst,smul_eq_mul,OracleGame.Ladder.avg,F.tag_idx,Deck.J]

lemma height_bar (d e : ℝ) (p : ι ⊕ κ₀ → ℝ) :
    Mean.height (F.bar p)=OracleGame.Ladder.avg p (F.book d e).L := by
  simp only [Mean.height,bar,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    OracleGame.Ladder.avg,book,Deck.fee]

lemma price_bar (d e : ℝ) (p : ι ⊕ κ₀ → ℝ) :
    Mean.price (F.bar p)=OracleGame.Ladder.avg p (F.book d e).P := by
  simp only [Mean.price,bar,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    OracleGame.Ladder.avg,book,Deck.P]

lemma radius_bar (d e : ℝ) (p : ι ⊕ κ₀ → ℝ) :
    Mean.radius (F.bar p)=OracleGame.Ladder.avg p (F.book d e).R := by
  simp only [Mean.radius,bar,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    OracleGame.Ladder.avg,book,Deck.R₀]
end Alignment

end PL01.Family.Coin.Noise.Compute
