import Papers.CragSetup
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}
variable {S : Spec} {T : Set Tick} {L R X Y Z : Tick}

def slide (t : ℝ) (X : Tick) : Tick := ⟨X.pt,X.time+t,X.slope⟩

lemma line_shift (S : Spec) (X Y : Tick) (t : ℝ) :
    S.line (slide t X) (slide t Y) ↔ S.line X Y := by
  simp only [Spec.line,Spec.k,slide,add_sub_add_right_eq_sub]

lemma anchor_line (G : Chain S T L R) (hR : R.pt=S.star) : S.ahead L := by
  have h := G.control R G.right L G.left
  rw [Spec.line,G.zero,zero_sub,Spec.k,Spec.k,hR,S.diff_eq] at h
  have hp := mul_pos (G.pos _ G.right) (S.gp.trans_le G.large)
  exact h.trans_lt (by change _<Mean.level S.ell S.star;linarith only [hp])

namespace Chain
variable (G : Chain S T L R)
include G
lemma before (X : Tick) (hX : X.time=0) (hp : κ*S.goal≤X.slope) (hg : S.good X)
    (ht : 0< t) (hb : ∀ Y∈T,S.line (slide t Y) X)
    (hf : ∀ Y∈T,S.line X (slide t Y)) (hw : S.k L-S.k X≤S.tol) :
    Chain S (insert X (slide t '' T)) X (slide t R) := by
  have hu : 0<X.slope := (mul_pos kp S.gp).trans_le hp
  refine ⟨(G.fin.image _).insert _,mem_insert _ _,mem_insert_of_mem _ (mem_image_of_mem _ G.right),
    hX,G.large.trans (le_add_of_nonneg_right ht.le),hp,
    forall_mem_insert.mpr ⟨hg,?_⟩,forall_mem_insert.mpr ⟨hu,?_⟩,?_,?_,?_,?_⟩
  · rintro _ ⟨Y,hY,rfl⟩
    exact G.safe Y hY
  · rintro _ ⟨Y,hY,rfl⟩
    exact G.pos Y hY
  · refine forall_mem_insert.mpr ⟨?_,?_⟩
    · simp only [slide,hX];have := S.gp;have := G.large;constructor <;> linarith
    rintro _ ⟨Y,hY,rfl⟩
    exact ⟨add_nonneg (G.range _ hY).1 ht.le,add_le_add (G.range _ hY).2 le_rfl⟩
  · refine forall_mem_insert.mpr ⟨fun _ => rfl,?_⟩
    rintro _ ⟨Y,hY,rfl⟩ he
    exact ((add_pos_of_nonneg_of_pos (G.range _ hY).1 ht).ne' he).elim
  · refine forall_mem_insert.mpr ⟨forall_mem_insert.mpr ⟨?_,?_⟩,?_⟩
    · simp [Spec.line,Spec.diff]
    · rintro _ ⟨Y,hY,rfl⟩;exact hf _ hY
    rintro _ ⟨Y,hY,rfl⟩
    refine forall_mem_insert.mpr ⟨hb _ hY,?_⟩
    rintro _ ⟨Z,hZ,rfl⟩
    exact (line_shift _ _ _ _).mpr (G.control _ hY _ hZ)
  intro x hx
  change x∈Ico (0:ℝ) (R.time+t) at hx
  rcases lt_or_ge x t with he|he
  · refine ⟨X,mem_insert _ _,slide t L,mem_insert_of_mem _ (mem_image_of_mem _ G.left),
      hX.symm ▸ hx.1,?_,?_,hw⟩
    · simpa [slide,G.zero] using he
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ hx.1) kp.le).trans G.front
  obtain ⟨U,hU,V,hV,h₁,h₂,h₃,h₄⟩ := G.cover (x-t)
    ⟨sub_nonneg.mpr he,sub_lt_iff_lt_add.mpr hx.2⟩
  exact ⟨slide t U,mem_insert_of_mem _ (mem_image_of_mem _ hU),
    slide t V,mem_insert_of_mem _ (mem_image_of_mem _ hV),
    le_sub_iff_add_le.mp h₁,sub_lt_iff_lt_add.mp h₂,
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (sub_le_self _ ht.le) _) kp.le).trans h₃,h₄⟩
end Chain

end PL01.Family.Coin.Noise.OracleGame.Ladder
