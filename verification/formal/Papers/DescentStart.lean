import Papers.DescentTube
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

variable {q : ℝ} {F : E → ℝ} {D : Set E} {V : ℝ → E → ℝ}
variable {R W : ℝ → ℝ}


lemma descend (hcl : IsClosed (tube D F a b R W q V M ε))
    (hn : ∀ z∈D, 0≤F z) (hw : ∀ t∈Icc a b, 0<W t) (hc : 0≤C)
    (hb : (tube D F a b R W q V M ε).Nonempty)
    (hd : ∀ t∈Ioc a b, ∀ x∈D, ‖x‖≤R t →
      ∃ s∈Ico a t, ∃ z∈D, ‖z‖≤R s ∧ F z+‖z-x‖≤F x+C*(t-s) ∧
        barrier W q V s z (F z) ≤ barrier W q V t x (F x)+ε*(t-s)) :
    ∃ z∈D, ‖z‖≤R a ∧ barrier W q V a z (F z) ≤ M+ε*(b-a) := by
  let S := tube D F a b R W q V M ε
  have : IsClosed S := hcl
  let O : S → ℝ := fun x => cost C x.val
  have hO : Continuous O := by unfold O cost;fun_prop
  have hB : BddBelow (range O) := by
    refine ⟨(3*C+1)*a,?_⟩
    rintro _ ⟨⟨⟨t,x,f⟩,⟨⟨⟨ht,hx,he⟩,_⟩,_⟩⟩,rfl⟩
    exact (mul_le_mul_of_nonneg_left ht.1 (show 0≤3*C+1 by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ)≤2) ((hn x hx).trans he)))
  obtain ⟨u,hu⟩ := hb
  obtain ⟨⟨⟨t,x,f⟩,⟨⟨⟨ht,hx,he⟩,hr⟩,hm⟩⟩,hs⟩ := sink hO hB ⟨u,hu⟩
  have h1 : barrier W q V t x (F x)≤ M+ε*(b-t) :=
    (sub_le_sub (mul_le_mul_of_nonneg_left
      (sub_le_sub he (le_refl q)) (hw t ht).le) (le_refl (V t x))).trans hm
  change t∈Icc a b at ht
  rcases ht.1.eq_or_lt with e|e
  · subst t
    exact ⟨x,hx,hr,h1⟩
  obtain ⟨s,hst,z,hz,hsz,hf,hg⟩ := hd t ⟨e,ht.2⟩ x hx hr
  have hy : (s,z,F z)∈S :=
    ⟨⟨⟨⟨hst.1,hst.2.le.trans ht.2⟩,hz,le_rfl⟩,hsz⟩,by linarith only [hg,h1]⟩
  have h2 := hs ⟨(s,z,F z),hy⟩ (cost_decrease hc hst.2.le
    (hf.trans (add_le_add he le_rfl)))
  exact False.elim (hst.2.ne (congrArg (fun v : S => v.val.1) h2))
end PL01.Family.PG.Action
