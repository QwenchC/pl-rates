import Papers.MeanExpose
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

/-! The fifth coordinate is iEᵢ. It is auxiliary and is never optimized.
It keeps the comparisons closed even when targets tend to index zero. -/
abbrev Label := ℝ × ℝ × ℝ × ℝ × ℝ
def idx (q : Label) := q.1
def height (q : Label) := q.2.1
def price (q : Label) := q.2.2.1
def radius (q : Label) := q.2.2.2.1
def aux (q : Label) := q.2.2.2.2
def zeroRow (l p r : ℝ) : Label := (0,l,p,r,0)
def objective (z : ℝ) (q : Label) := (1+z)*height q+price q+(radius q)^2/2
def slack (p q : Label) := (1+idx q)*(height p-height q)+price p-price q+
    (radius p-radius q)*radius q
def excess (p q : Label) := idx q*slack p q-
    (1+idx q)*(idx q-idx p)*aux q
def Edge (ν : ℝ) (p q : Label) :=
  ν*idx q*(idx q-idx p)^2 ≤ (1+idx p)*(1+idx q)*excess p q

structure Menu where
  c : ℝ
  x : ℝ
  α : ℝ
  ν : ℝ
  row : ℚ → Row
  zeros : Set Label
  star : Label

namespace Menu
variable (M : Menu)
def label (i : ℚ) : Label := (i,(M.row i).l,(M.row i).p,(M.row i).r,(i:ℝ)*(M.row i).e)
def target (z : ℝ) := a*X*(M.c*Y+z*M.x*X-M.c*√(Y^2+z^2*X^2))
def gain (p : Label) := price p+β*(radius p)^2+M.α*idx p
def all : Set Label := M.zeros ∪ M.label '' Ioi 0
def ordinary (J : ℝ) := closure (M.label '' {i : ℚ | 0< i ∧ (i:ℝ)≤J})
def points (J : ℝ) := M.zeros ∪ M.ordinary J
def kept (s : Finset ℚ) := M.zeros ∪ M.label '' (s:Set ℚ)
def Within (s : Finset ℚ) (J : ℝ) := ∀ i∈s,0< i ∧ (i:ℝ)≤J
def Optimal (s : Finset ℚ) (z : ℝ) (p : Label) :=
  p∈closedConvexHull ℝ (M.kept s) ∧ idx p≤z ∧
  ∀ q∈M.kept s,idx q≤z → objective z p≤objective z q
def Ok (ε z : ℝ) (p : Label) :=
  (1/(1+z))*M.target z-ε≤(1/(1+z))*M.gain p
end Menu

structure Prepared (M : Menu) : Prop where
  c : 0≤M.c
  x : M.x≤M.c
  α : 0≤M.α
  ν : 0<M.ν
  compact : IsCompact M.zeros
  zero : ∀ p∈M.zeros,idx p=0
  star : M.star∈M.zeros
  cluster : M.star∈M.ordinary 1
  contact : ∀ p∈M.zeros,slack p M.star=0 → radius p=radius M.star
  far : ∃ l : ℝ,zeroRow l 0 0∈M.zeros
  rows : ∀ i>0,0≤(M.row i).l ∧ 0≤(M.row i).r ∧ 0≤(M.row i).e
  goal : ∀ p∈M.all,M.target (idx p) ≤ M.gain p
  source : ∀ j>0,∀ p∈M.all,Edge M.ν p (M.label j)

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}

@[fun_prop] lemma idx_cont : Continuous idx := continuous_fst
@[fun_prop] lemma height_cont : Continuous height := by unfold height;fun_prop
@[fun_prop] lemma price_cont : Continuous price := by unfold price;fun_prop
@[fun_prop] lemma radius_cont : Continuous radius := by unfold radius;fun_prop
@[fun_prop] lemma aux_cont : Continuous aux := by unfold aux;fun_prop
@[fun_prop] lemma target_cont (M : Menu) : Continuous M.target := by unfold Menu.target;fun_prop
@[fun_prop] lemma gain_cont (M : Menu) : Continuous M.gain := by unfold Menu.gain;fun_prop

lemma idx_aff : Aff idx := ⟨idx_cont,by intros;rfl⟩
lemma rad_aff : Aff radius := ⟨radius_cont,by intros;rfl⟩
lemma label_idx (M : Menu) (i : ℚ) : idx (M.label i)=i := rfl
lemma Menu.mem (M : Menu) (hi : 0< i) : M.label i∈M.all := Or.inr ⟨i,hi,rfl⟩
lemma Menu.ordinary_mono (h : x≤y) : M.ordinary x ⊆ M.ordinary y :=
  closure_mono (image_mono (fun _ he => ⟨he.1,he.2.trans h⟩))
lemma Menu.subset (M : Menu) (J : ℝ) : M.points J ⊆ closure M.all := by
  refine union_subset (fun _ h => subset_closure (Or.inl h)) (closure_mono ?_)
  rintro _ ⟨i,hi,rfl⟩
  exact M.mem hi.1
lemma kept_sub (hs : Menu.Within s J) : M.kept s ⊆ M.points J := by
  refine union_subset subset_union_left ?_
  rintro _ ⟨i,hi,rfl⟩
  exact Or.inr (subset_closure ⟨i,hs i hi,rfl⟩)
lemma extend_edge (M : Menu) (h : ∀ j>0,∀ p∈M.all,Edge M.ν p (M.label j))
    (hp : p∈closure M.all) (hq : q∈M.ordinary J) : Edge M.ν p q := by
  have hc : IsClosed {q | Edge M.ν p q} := by
    unfold Edge excess slack
    exact isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hc hq
  rintro _ ⟨j,hj,rfl⟩
  have he : IsClosed {p | Edge M.ν p (M.label j)} := by
    unfold Edge excess slack
    exact isClosed_le (by fun_prop) (by fun_prop)
  exact closure_minimal (fun p hv => h j hj.1 p hv) he hp

end PL01.Family.Coin.Noise.Mean
