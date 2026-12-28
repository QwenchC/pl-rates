import Papers.BerylKeys
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}
open OracleGame.Ladder (Prob)
namespace Probe
variable {α β' : Type} [Fintype α] [Fintype β'] [DecidableEq α] [DecidableEq β']

variable {J : Chart α β'} {a y : ℚ}

lemma in_range {w : κ₀ → ℝ} [Fintype κ₀] (h : Prob w) : Block w := by
  intro i
  exact ⟨h.pos _,(single_le_sum (f:=w) (fun j _ => h.pos j) (mem_univ i)).trans_eq h.total⟩

lemma accept_sound {d : Slot α β' → ℚ} (h : accept J a y n d=true) :
    (y:ℝ)<H a := by
  let M := supply J (fun i => (d i:ℝ))
  have hc (q : Box α β' → ℝ) (hq : Block q) := (screen J a y).good _ h hq
  obtain ⟨hp,he,hv,hu,hw,_⟩ := hc (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩)
  apply lt_of_lt_of_le (show (y:ℝ)<M.reward a J from hw)
  apply Book.Sound.lower
  refine ⟨hp,he,hv,le_max_left _ _,hu,fun _ => le_max_left _ _,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp only [M,supply];split
    · exact le_rfl
    exact le_max_left _ _
  · simp [M,supply]
  · simp [M,supply]
  · simp [M,supply]
  · intro b hb ρ hρ
    let x : Box α β' → ℝ := fun i => i.elim b ρ
    have hx : Block x := by rintro (_|i);exact hb;exact in_range hρ i
    exact (hc x hx).2.2.2.2.2.1 hρ
  intro b hb ρ hρ
  let x : Box α β' → ℝ := fun i => i.elim b (Sum.elim ρ (fun _ => 0))
  have hx : Block x := by
    rintro (_|⟨i|i⟩)
    · exact hb
    · exact in_range hρ i
    exact ⟨le_rfl,zero_le_one⟩
  exact (hc x hx).2.2.2.2.2.2 hρ

noncomputable def pack (M : Book α β') : Slot α β' → ℝ
  | .inl i => ![M.α,M.U,M.x,M.depth,M.pad] i
  | .inr (i,j) => ![M.L i,M.P i,M.R i,Sum.elim M.time (fun _ => 0) i] j

lemma pack_eq {M : Book α β'} (h : M.Sound J a) : supply J (pack M)=M := by
  have hl : (fun i => max 0 (M.L i))=M.L := funext fun i => max_eq_right (h.ll i)
  have hp : (fun i => if i=J.B then 0 else M.P i)=M.P := by
    funext i
    split
    · subst i;exact h.farP.symm
    rfl
  have hr : (fun i => if i=J.B then 0 else max 0 (M.R i))=M.R := by
    funext i
    split
    · subst i;exact h.farR.symm
    exact max_eq_right (h.rr i)
  have ht : (fun i => if i=J.far then 0 else M.time i)=M.time := by
    funext i
    split
    · subst i;exact h.start.symm
    rfl
  change Book.mk (fun i => max 0 (M.L i)) (fun i => if i=J.B then 0 else M.P i)
    (fun i => if i=J.B then 0 else max 0 (M.R i))
    (fun i => if i=J.far then 0 else M.time i) (max 0 M.α) M.U M.x M.depth M.pad=M
  rw [hl,hp,hr,ht,max_eq_right h.α]

lemma accept_complete {M : Book α β'} (h : M.Sound J a) (he : (y:ℝ)<M.reward a J) :
    ∃ n,∃ d : Slot α β' → ℚ,accept J a y n d=true := by
  apply (screen J a y).complete (x:=pack M)
  intro x hx
  have hw : entry J (Sum.elim (pack M) x)=M := pack_eq h
  rw [clean,hw]
  exact ⟨h.cp,h.dp,h.ep,h.disk,he,fun hρ => h.ordinary _ (hx none) _ hρ,
    fun hρ => h.turn _ (hx none) _ hρ⟩
end Probe

end PL01.Family.Coin.Noise.Compute
