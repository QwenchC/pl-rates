import Papers.MeanLaw
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}

structure Raw (M : Menu) : Prop where
  c : 0≤M.c
  x : M.x≤M.c
  α : 0≤M.α
  compact : IsCompact M.zeros
  zero : ∀ p∈M.zeros,idx p=0
  star : M.star∈M.zeros
  cluster : M.star∈M.ordinary 1
  contact : ∀ p∈M.zeros,slack p M.star=0 → radius p=radius M.star
  far : ∃ l : ℝ,zeroRow l 0 0∈M.zeros
  rows : ∀ i>0,0≤(M.row i).l ∧ 0≤(M.row i).r ∧ 0≤(M.row i).e
  goal : ∀ p∈M.all,M.target (idx p) ≤ M.gain p
  source : ∀ j : ℚ,0 < j → ∀ p∈M.all,(1+(j:ℝ))*((j:ℝ)-idx p)*(M.row j).e ≤ slack p (M.label j)

def raiseLabel (ν : ℝ) (p : Label) : Label :=
  (idx p,height p+ν/(1+idx p),price p,radius p,aux p+idx p*(ν/(1+idx p)^2))

def raiseRow (ν i : ℝ) (q : Row) : Row :=
  ⟨q.l+ν/(1+i),q.p,q.r,q.e+ν/(1+i)^2⟩

def raiseMenu (M : Menu) (ν : ℝ) : Menu :=
  ⟨M.c,M.x,M.α,ν,fun i => raiseRow ν i (M.row i),
    raiseLabel ν '' M.zeros,raiseLabel ν M.star⟩

lemma raise_idx (ν : ℝ) (q : Label) : idx (raiseLabel ν q)=idx q := rfl
lemma raise_radius (ν : ℝ) (q : Label) : radius (raiseLabel ν q)=radius q := rfl

lemma raise_zero (ν L : ℝ) :
    raiseLabel ν (zeroRow L 0 0)=zeroRow (L+ν) 0 0 := by
  simp [raiseLabel,zeroRow,height,price,radius,aux,idx]

lemma raise_label (M : Menu) (ν : ℝ) (i : ℚ) :
    (raiseMenu M ν).label i=raiseLabel ν (M.label i) := by
  simp [Menu.label,raiseMenu,raiseLabel,raiseRow,height,idx,price,radius,aux,mul_add]

lemma raise_all (hp : p∈(raiseMenu M ν).all) : ∃ s∈M.all, p=raiseLabel ν s := by
  rcases hp with ⟨q,hq,rfl⟩|⟨k,hk,rfl⟩
  · exact ⟨q,Or.inl hq,rfl⟩
  exact ⟨_,M.mem hk,raise_label M ν k⟩

lemma raise_zero_pair (hp : idx p=0) (hq : idx q=0) :
    slack (raiseLabel ν p) (raiseLabel ν q)=slack p q := by
  simp only [slack,raiseLabel,idx,height,price,radius,aux]
  unfold idx at hp hq
  rw [hp,hq]
  ring

lemma raise_cluster (hp : p∈M.ordinary J) (hi : idx p=0) :
    raiseLabel ν p∈(raiseMenu M ν).ordinary J := by
  have hn : 1+idx p≠0 := by rw [hi];norm_num
  have hc : ContinuousAt (raiseLabel ν) p := by
    unfold raiseLabel
    fun_prop (disch:=first | exact hn | exact pow_ne_zero _ hn)
  obtain ⟨x,hx,he⟩ := mem_closure_iff_seq_limit.mp hp
  refine mem_closure_iff_seq_limit.mpr ⟨raiseLabel ν ∘ x,?_,hc.tendsto.comp he⟩
  intro n
  obtain ⟨i,hi,he⟩ := hx n
  exact ⟨i,hi,(raise_label M ν i).trans (congrArg _ he)⟩

lemma raise_margin (hu : 0≤ idx p) (hv : 0< idx q)
    (h : 0≤excess p q) : Edge ν (raiseLabel ν p) (raiseLabel ν q) := by
  have he : excess (raiseLabel ν p) (raiseLabel ν q)=
      excess p q+ν*idx q*(idx q-idx p)^2/((1+idx p)*(1+idx q)) := by
    change idx q*((1+idx q)*(height p+ν/(1+idx p)-(height q+ν/(1+idx q)))+
      price p-price q+(radius p-radius q)*radius q)-
      (1+idx q)*(idx q-idx p)*(aux q+idx q*(ν/(1+idx q)^2))=_
    unfold excess slack
    field_simp
    ring
  have hp := mul_pos (show 0<1+idx p by positivity) (show 0<1+idx q by positivity)
  rw [Edge,raise_idx,raise_idx,he,mul_add,mul_div_cancel₀ _ hp.ne']
  exact le_add_of_nonneg_left (mul_nonneg hp.le h)

end PL01.Family.Coin.Noise.Mean
