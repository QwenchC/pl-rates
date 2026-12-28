import Papers.NoiseCoordinate
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {J K' : Finset ℚ}
variable {ι : Type} {l : Filter ι} {f : ι → Plan}

structure Net (c : ℝ) (l : Filter ι) (f : ι → Plan) : Prop where
  ok : ∀ J, ∀ᶠ t in l, Part c J (f t)
  live : ∀ᶠ t in l, 0≤ score c (f t)

structure Converges (l : Filter ι) (f : ι → Plan) (A : Plan) : Prop where
  root : Tendsto (fun t => (f t).root) l (𝓝 A.root)
  T : Tendsto (fun t => (f t).T) l (𝓝 A.T)
  fee : Tendsto (fun t => (f t).fee) l (𝓝 A.fee)
  α : Tendsto (fun t => (f t).α) l (𝓝 A.α)
  U : Tendsto (fun t => (f t).U) l (𝓝 A.U)
  Xc : Tendsto (fun t => (f t).Xc) l (𝓝 A.Xc)
  rowl : ∀ i : ℚ, 0< i → Tendsto (fun t => ((f t).row i).l) l (𝓝 (A.row i).l)
  rowp : ∀ i : ℚ, 0< i → Tendsto (fun t => ((f t).row i).p) l (𝓝 (A.row i).p)
  rowr : ∀ i : ℚ, 0< i → Tendsto (fun t => ((f t).row i).r) l (𝓝 (A.row i).r)
  rowe : ∀ i : ℚ, 0< i → Tendsto (fun t => ((f t).row i).e) l (𝓝 (A.row i).e)
  turnk : ∀ i∈Ioo (0:ℚ) 1, Tendsto (fun t => ((f t).turn i).k) l (𝓝 (A.turn i).k)
  turnb : ∀ i∈Ioo (0:ℚ) 1, Tendsto (fun t => ((f t).turn i).b) l (𝓝 (A.turn i).b)
  turnr : ∀ i∈Ioo (0:ℚ) 1, Tendsto (fun t => ((f t).turn i).r) l (𝓝 (A.turn i).r)

def collect (l : Filter ι) (f : ι → Plan) : Plan :=
  ⟨limUnder l (fun t => (f t).root),
   limUnder l (fun t => (f t).T),
   limUnder l (fun t => (f t).fee),
   limUnder l (fun t => (f t).α),
   limUnder l (fun t => (f t).U),
   limUnder l (fun t => (f t).Xc),
   fun i => ⟨limUnder l (fun t => ((f t).row i).l),
   limUnder l (fun t => ((f t).row i).p),
   limUnder l (fun t => ((f t).row i).r),
   limUnder l (fun t => ((f t).row i).e)⟩,
   fun i => ⟨limUnder l (fun t => ((f t).turn i).k),
   limUnder l (fun t => ((f t).turn i).b),
   limUnder l (fun t => ((f t).turn i).r)⟩⟩

lemma compact_limit (U : Ultrafilter ι) {g : ι → ℝ} {a b : ℝ}
    (h : ∀ᶠ t in (U:Filter ι), g t∈Icc a b) :
    Tendsto g (U:Filter ι) (𝓝 (limUnder (U:Filter ι) g)) := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map g)
    (show Icc a b ∈ U.map g from Ultrafilter.mem_map.mpr h)
  rw [Ultrafilter.coe_map] at hx
  have ht : Tendsto g (U:Filter ι) (𝓝 x) := hx
  rw [ht.limUnder_eq]
  exact ht

theorem extract (hc : 0≤c) (U : Ultrafilter ι) (F : Net c U f) :
    Converges U f (collect U f) := by
  constructor
  · apply compact_limit U (a:=0) (b:=2+scaleT c)
    filter_upwards [F.ok ∅,F.live] with t ht hs
    exact (ht.size hc hs).1
  · apply compact_limit U (a:=0) (b:=scaleT c)
    filter_upwards [F.ok ∅,F.live] with t ht hs
    exact (ht.size hc hs).2.1
  · apply compact_limit U (a:=0) (b:=2*budget c)
    filter_upwards [F.ok ∅,F.live] with t ht hs
    exact (ht.size hc hs).2.2.1
  · apply compact_limit U (a:=0) (b:=budget c)
    filter_upwards [F.ok ∅,F.live] with t ht hs
    exact (ht.size hc hs).2.2.2.1
  · apply compact_limit U (a:=-c) (b:=c)
    filter_upwards [F.ok ∅,F.live] with t ht hs
    exact (ht.size hc hs).2.2.2.2.1
  · apply compact_limit U (a:=-c) (b:=c)
    filter_upwards [F.ok ∅,F.live] with t ht hs
    exact (ht.size hc hs).2.2.2.2.2
  · intro i hi
    apply compact_limit U (a:=0) (b:=slack c i)
    filter_upwards [F.ok {i},F.live] with t ht hs
    exact (ht.row_size hc hs (Or.inr (Finset.mem_singleton_self _)) hi).1
  · intro i hi
    apply compact_limit U (a:=-slack c i-β*rowCap c i) (b:=(1+(i:ℝ))*(2*budget c))
    filter_upwards [F.ok {i},F.live] with t ht hs
    exact (ht.row_size hc hs (Or.inr (Finset.mem_singleton_self _)) hi).2.1
  · intro i hi
    apply compact_limit U (a:=0) (b:=1+rowCap c i)
    filter_upwards [F.ok {i},F.live] with t ht hs
    exact (ht.row_size hc hs (Or.inr (Finset.mem_singleton_self _)) hi).2.2.1
  · intro i hi
    apply compact_limit U (a:=0) (b:=slack c i/(i:ℝ))
    filter_upwards [F.ok {i},F.live] with t ht hs
    exact (ht.row_size hc hs (Or.inr (Finset.mem_singleton_self _)) hi).2.2.2
  · intro i hi
    apply compact_limit U (a:=0) (b:=turnCap c)
    filter_upwards [F.ok {i},F.live] with t ht hs
    exact (ht.turn_size hc hs (Or.inr (Finset.mem_singleton_self _)) hi).1
  · intro i hi
    apply compact_limit U (a:=0) (b:=turnCap c/i)
    filter_upwards [F.ok {i},F.live] with t ht hs
    exact (ht.turn_size hc hs (Or.inr (Finset.mem_singleton_self _)) hi).2.1
  · intro i hi
    apply compact_limit U (a:=0) (b:=1+2*turnCap c)
    filter_upwards [F.ok {i},F.live] with t ht hs
    exact (ht.turn_size hc hs (Or.inr (Finset.mem_singleton_self _)) hi).2.2

end PL01.Family.Coin.Noise
