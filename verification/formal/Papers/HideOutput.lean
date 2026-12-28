import Papers.HaarPair
/-! Paper V. A stabilizer reflection couples two outputs. The reflection may
depend on the frame and the observation, but not on the stabilizer variable. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {a b x y : E} {θ t ε : ℝ} {m n : ℕ}

variable {B : Fin n → E}

variable {J : Fin 2 → E} {c : ℝ}

variable {A : Fin m → E} {p ℓ e Q r s h d : ℝ}
  {F : Smooth E} {V : E → E} {u z y' : E}


def reading (V : E → E) (x : E) (T : Rot E) :=
  (act T).symm (V (act T x))

def place (F : Smooth E) (V : E → E) (x : E) (out : ℝ → E → E) (T : Rot E) :=
  act T (out (F.f (act T x)) (reading V x T))

def loss (F : Smooth E) (V : E → E) (x : E) (out : ℝ → E → E) (T : Rot E) :=
  ENNReal.ofReal (F.f (place F V x out T))

lemma fixed (T : Rot E) (S : fix x) : act (T*(S:Rot E)) x=act T x :=
  congrArg (act T) (show act (S:Rot E) x=x from S.property)

lemma before (T : Rot E) (S : fix x) :
    reading V x (T*(S:Rot E))=(act (S:Rot E)).symm (reading V x T) := by
  rw [reading,fixed,reading]
  apply (act (T*(S:Rot E))).symm_apply_eq.mpr
  rw [act_mul,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

lemma reflected (T : Rot E) (out : ℝ → E → E) :
    ∃ L : fix x, ∀ S : fix x, ∃ r s : ℝ,
      let y := act T x
      place F V x out (T*(S:Rot E))+place F V x out (T*((L*S : fix x) : Rot E)) =
        (r • y+s • V y)+(r • y+s • V y) := by
  let z := reading V x T
  let K := Submodule.span ℝ ({x,z} : Set E)
  have hx : x ∈ K := Submodule.subset_span (mem_insert _ _)
  have hz : z ∈ K := Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))
  have hx' : pack K.reflection ∈ fix x := by
    change act (pack K.reflection) x=x
    rw [act_pack]
    exact Submodule.reflection_mem_subspace_eq_self hx
  let L : fix x := ⟨_,hx'⟩
  have hL : act (L:Rot E)=K.reflection := act_pack _
  have hLz : act (L:Rot E) z=z := hL ▸ Submodule.reflection_mem_subspace_eq_self hz
  refine ⟨L,?_⟩
  intro S
  let W := act (S:Rot E) (out (F.f (act T x)) ((act (S:Rot E)).symm z))
  have he : (act ((L*S:fix x):Rot E)).symm z=(act (S:Rot E)).symm z := by
    apply (act ((L*S:fix x):Rot E)).symm_apply_eq.mpr
    rw [Subgroup.coe_mul,act_mul,LinearIsometryEquiv.apply_symm_apply,hLz]
  obtain ⟨r,s,hs⟩ := Submodule.mem_span_pair.mp (K.starProjection_apply_mem W)
  refine ⟨r,s,?_⟩
  rw [place,place,fixed,fixed,before,before]
  change _+act ((T:Rot E)*_) (out _ ((act ((L*S:fix x):Rot E)).symm z))=_
  rw [he,Subgroup.coe_mul,act_mul T (S:Rot E),act_mul T,act_mul (L:Rot E),hL]
  change act T W+act T (K.reflection W)=_
  rw [← map_add,Submodule.reflection_apply,two_smul,add_sub_cancel,← hs,map_add,map_add,
    map_smul,map_smul,show act T z=V (act T x) from (act T).apply_symm_apply _]

end PL01.Family.Relative.OneQuery.Haar
