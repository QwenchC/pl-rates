import Papers.BerylEncode
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}
namespace Outer
variable {c : ℝ} {J : Finset ℚ} {i : ℚ} {A : Plan}

def width (p i : ℚ) : Pipe (ι:=ι) (fun _ => spread p i) :=
  let b := Pipe.lit (ι:=ι) (bank p)
  let u := Pipe.lit (ι:=ι) i
  let c := Pipe.lit (ι:=ι) p
  let w := ((Pipe.one.add u).mul (Pipe.two.mul b))
  let k := (Pipe.coef.mul Pipe.x).mul (((u.mul c).mul Pipe.x).add
    (c.mul (Pipe.y.sq.add (u.sq.mul Pipe.x.sq)).sqrt))
  (((Pipe.one.add w).add (u.mul b)).add k).mul
    ((((Pipe.lit (ι:=ι) 20).cast (g:=fun _ => 20) fun _ => by norm_num)).add
      (Pipe.four.mul (Pipe.lit (1/i))))

noncomputable def read (p : ℚ) (w : Sign J → ℝ) := model p (fun i => w (.inr i) : Bank J → ℝ)

def global_entry (p : ℚ) (J : Finset ℚ) (i : Fin 6) :
    Pipe (fun w : Sign J → ℝ => atBank p (fun i => w (.inr i) : Bank J → ℝ) i) :=
  (Pipe.lit (stride p)).mul ((Pipe.two.mul (Pipe.var (ι:=Sign J) (.inr (.inl i)))).sub Pipe.one)
def local_entry (p : ℚ) (J : Finset ℚ) (i : ℚ) (j : Fin 7) :
    Pipe (fun w : Sign J → ℝ => atIndex p (fun i => w (.inr i) : Bank J → ℝ) i j) := by
  by_cases h : i∈pick J
  · exact ((width p i).mul ((Pipe.two.mul (Pipe.var (ι:=Sign J) (.inr (.inr (⟨i,h⟩,j))))).sub
      Pipe.one)).cast (by intro;rw [atIndex,dite_eq_left h])
  exact Pipe.zero.cast (by intro;rw [atIndex,dite_eq_right h])

structure Record (s : (ι → ℝ) → Row) where
  l : Pipe (fun x => (s x).l)
  p : Pipe (fun x => (s x).p)
  r : Pipe (fun x => (s x).r)
  e : Pipe (fun x => (s x).e)

def ord (p : ℚ) (J : Finset ℚ) (i : ℚ) : Record (fun w : Sign J → ℝ => (read p w).row i) :=
  ⟨local_entry p J i 0,local_entry p J i 1,local_entry p J i 2,local_entry p J i 3⟩
def far (p : ℚ) (J : Finset ℚ) : Record (fun w : Sign J → ℝ => (read p w).far) :=
  ⟨global_entry p J 2,Pipe.zero,Pipe.zero,Pipe.zero⟩

def bend (p : ℚ) (J : Finset ℚ) (i : ℚ) : Record (fun w : Sign J → ℝ => (read p w).bend i) :=
  let r := local_entry p J i 6
  ⟨((global_entry p J 2).sub (local_entry p J i 4)).add (Pipe.coef.mul r.sq).half,
    Pipe.beta.neg.mul r.sq,r,Pipe.zero⟩

def revenue (p : ℚ) (J : Finset ℚ) : Pipe (fun w : Sign J → ℝ => score p (read p w)) :=
  let f := global_entry p J
  (((Pipe.ell.mul (f 0)).sub (f 2)).sub ((Pipe.two.mul Pipe.coef).mul (f 3))).add
    ((Pipe.em.mul ((f 4).add (Pipe.lit p))).add (Pipe.en.mul (f 5)))
end Outer

end PL01.Family.Coin.Noise.Compute
