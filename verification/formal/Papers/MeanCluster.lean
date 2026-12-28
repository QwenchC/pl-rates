import Papers.MeanFaces
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}
variable {A : Plan}

/-- Ordinary data of the limiting program, before strict regularization. -/
def base (c : ℝ) (A : Plan) : Menu := ⟨c,A.Xc,A.α,0,A.row,∅,zeroRow 0 0 0⟩

def front (c : ℝ) (A : Plan) (p : Label) (j : ℚ) :=
  (1+(j:ℝ))*(j:ℝ)*(A.row j).e ≤ slack p ((base c A).label j)

structure Admissible (c : ℝ) (A : Plan) (p : Label) : Prop where
  zi : idx p=0
  hl : 0≤height p
  hr : 0≤radius p
  target : 0≤price p+β*radius p^2
  compare : ∀ j>0,front c A p j

structure Star (c : ℝ) (A : Plan) (s : Label) : Prop extends Admissible c A s where
  lim : s∈(base c A).ordinary 1

lemma cross_bound (F : Valid c A) (hi : 0< i) (hj : 0<j) :
    (1+(j:ℝ))*((j:ℝ)-i)*(A.row j).e≤ slack ((base c A).label i) ((base c A).label j) := by
  have h := F.cross i hi j hj
  simp only [Cross,Rat.cast_sub] at h
  simp only [slack,base,Menu.label,height,price,radius,idx]
  linarith only [h]

lemma base_goal (F : Valid c A) (hi : 0 < i) :
    (base c A).target (idx ((base c A).label i)) ≤ (base c A).gain ((base c A).label i) := by
  have he := F.goal i hi
  rw [Target,mul_comm (i:ℝ) A.α] at he
  exact he

lemma base_compact (F : Valid c A) : IsCompact ((base c A).ordinary 1) := by
  refine Prepared.compact_aux A.fee ?_ F.pos (fun _ hi => base_goal F hi) zero_le_one
  intro i hi
  have h := F.far i hi
  have he := (F.pos i hi).2.2
  have hl := (F.pos i hi).1
  have hx : 0<(i:ℝ) := by exact_mod_cast hi
  simp only [base,Cross,Plan.far,sub_zero,zero_mul] at h ⊢
  linear_combination h+(i:ℝ)*hl+(i:ℝ)^2*he

lemma Admissible.back (F : Valid c A) (hp : Admissible c A p)
    (hq : q∈(base c A).ordinary J) : 0≤ slack p q := by
  refine closure_minimal (t:={q | 0≤ slack p q}) ?_
    (isClosed_le continuous_const (by unfold slack;fun_prop)) hq
  rintro _ ⟨j,hj,rfl⟩
  have ht : 0<(j:ℝ) := by exact_mod_cast hj.1
  exact (mul_nonneg (by positivity : 0≤(1+(j:ℝ))*(j:ℝ)) (F.pos _ hj.1).2.2).trans (hp.compare _ hj.1)

lemma pick_star (F : Valid c A) : ∃ p, Star c A p := by
  have hk := base_compact F
  have h : (0:ℝ)∈idx '' (base c A).ordinary 1 := by
    by_contra he
    have h₀ := ((hk.image idx_cont).isClosed.isOpen_compl.mem_nhds
      (show (0:ℝ)∈(idx '' (base c A).ordinary 1)ᶜ from he))
    obtain ⟨a,b,⟨ha,hb⟩,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp h₀
    obtain ⟨i,hi,hj⟩ := exists_rat_btwn (lt_min hb zero_lt_one)
    have hi' : 0< i := by exact_mod_cast hi
    exact h₁ (show (i:ℝ)∈Ioo a b from ⟨ha.trans hi,(lt_min_iff.mp hj).1⟩)
      ⟨(base c A).label i,subset_closure ⟨i,⟨hi',(lt_min_iff.mp hj).2.le⟩,rfl⟩,rfl⟩
  obtain ⟨p,hp,hi⟩ := h
  have hol : 0≤height p := by
    refine closure_minimal (t:={p | 0≤height p}) ?_ (isClosed_le continuous_const height_cont) hp
    rintro _ ⟨i,h,rfl⟩
    exact (F.pos i h.1).1
  have hor : 0≤radius p := by
    refine closure_minimal (t:={p | 0≤radius p}) ?_ (isClosed_le continuous_const radius_cont) hp
    rintro _ ⟨i,h,rfl⟩
    exact (F.pos i h.1).2.1
  refine ⟨p,⟨hi,hol,hor,?_,?_⟩,hp⟩
  · have he : (base c A).target (idx p)≤(base c A).gain p := by
      refine closure_minimal (t:={p | (base c A).target (idx p)≤(base c A).gain p}) ?_
        (isClosed_le ((target_cont _).comp idx_cont) (gain_cont _)) hp
      rintro _ ⟨i,h,rfl⟩
      exact base_goal F h.1
    simpa [Menu.target,Menu.gain,hi,Real.sqrt_sq yp.le] using he
  intro j hj
  have he : (1+(j:ℝ))*((j:ℝ)-idx p)*(A.row j).e≤ slack p ((base c A).label j) := by
    refine closure_minimal (t:={p | (1+(j:ℝ))*((j:ℝ)-idx p)*(A.row j).e≤
      slack p ((base c A).label j)}) ?_ (isClosed_le (by fun_prop) (slack_aff _).cont) hp
    rintro _ ⟨i,h,rfl⟩
    exact cross_bound F h.1 hj
  simpa only [front,hi,sub_zero] using he

end PL01.Family.Coin.Noise.Mean
