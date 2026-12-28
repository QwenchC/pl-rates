import Papers.CragList
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

namespace Deck
variable (D : Deck)

abbrev Z := ↥D.T
abbrev Ord := ↥D.rows
instance : Fintype D.Z := D.chain.fin.fintype

abbrev Id := Option (D.Z ⊕ D.Ord)
def head : D.Id := none
def tip (x : D.Z) : D.Id := some (.inl x)
def row (i : D.Ord) : D.Id := some (.inr i)
def last : D.Id := D.tip ⟨D.L,D.chain.left⟩
def anchor : D.Id := D.tip ⟨D.R,D.chain.right⟩
def menu := book D.S D.T D.ν
def cost := D.S.ell+D.ν
def label : D.Id → Label
  | none => D.menu.star
  | some (.inl x) => raiseLabel D.ν x.val.pt
  | some (.inr i) => D.menu.label i.val
def weight : D.Id → ℝ
  | none => 0
  | some (.inl _) => 1
  | some (.inr i) => 1/(1+(i.val:ℝ))
def time : D.Id → ℝ
  | none => 0
  | some (.inl x) => x.val.time
  | some (.inr _) => 0
def fee (i : D.Id) := Mean.height (D.label i)
def P (i : D.Id) := Mean.price (D.label i)
def R₀ (i : D.Id) := Mean.radius (D.label i)
def J (i : D.Id) := idx (D.label i)
def value (i : D.Id) := Mean.level D.cost (D.label i)
def addP (i : D.Id) := D.P i+D.S.data.α*D.J i
def rel (i : D.Id) := D.weight i*D.addP i

lemma prepared : Prepared D.menu := prep D.chain D.far D.endPt D.np
lemma head_weight : D.weight D.head=0 := rfl
lemma last_weight : D.weight D.last=1 := rfl
lemma last_time : D.time D.last=0 := D.chain.zero
lemma last_label : D.label D.last=zeroRow D.cost 0 0 := by
  change raiseLabel D.ν D.L.pt=_
  rw [D.far,raise_zero];rfl

lemma posOrd (i : D.Ord) : 0<(i.val:ℝ) := by exact_mod_cast D.pos _ i.property
lemma weight_mem (i : D.Id) : D.weight i∈Icc (0:ℝ) 1 := by
  rcases i with _|⟨x|x⟩
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl⟩
  have hp := D.posOrd x
  exact ⟨by rw [weight];positivity,
    (div_le_one (by positivity : 0<1+(x.val:ℝ))).mpr (by linarith only [hp])⟩

lemma Jnn (i : D.Id) : 0≤D.J i := by
  rcases i with _|⟨x|x⟩
  · exact D.prepared.iz.ge
  · exact (D.chain.safe _ x.property).zi.ge
  exact (D.posOrd x).le

lemma time_nn (i : D.Id) : 0≤D.time i := by
  rcases i with _|⟨x|x⟩
  · exact le_rfl
  · exact (D.chain.range _ x.property).1
  exact le_rfl

lemma time_max (i : D.Id) : D.time i≤D.R.time := by
  have hr := D.S.gp.trans_le D.chain.large
  rcases i with _|⟨x|x⟩
  · exact hr.le
  · exact (D.chain.range _ x.property).2
  exact hr.le

lemma tip_time (x : D.Z) : D.time (D.tip x)=x.val.time := rfl
lemma tip_radius (x : D.Z) : D.R₀ (D.tip x)=Mean.radius x.val.pt := rfl
lemma tip_val (x : D.Z) : D.value (D.tip x)=D.S.k x.val := by
  have h := (D.chain.safe _ x.property).zi
  simp only [value,tip,label,Mean.level,raiseLabel,Mean.price,Mean.height,Mean.radius,h,cost,Spec.k]
  ring
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
