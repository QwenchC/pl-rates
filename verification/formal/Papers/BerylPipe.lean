import Papers.BerylPoint
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}

def Near (n : ℕ) (q : ι → ℚ) (x : ι → ℝ) := ∀ i,|x i-(q i:ℝ)|≤(step n:ℝ)
def Tracks (q : ℕ → ι → ℚ) (x : ι → ℝ) :=
  ∀ i,Tendsto (fun n => (q n i:ℝ)) net (𝓝 (x i))

structure Pipe (f : (ι → ℝ) → ℝ) where
  run : ℕ → (ι → ℚ) → Window
  valid : ∀ n q x, Near n q x → (run n q).holds (f x)
  tends : ∀ q x, Tracks q x → Window.exactAt (fun n => run n (q n)) (f x)

variable {f g : (ι → ℝ) → ℝ} {P Q : (ι → ℝ) → Prop}

namespace Pipe
@[macro_inline] def var (i : ι) : Pipe (fun x => x i) where
  run n q := ⟨q i-step n,q i+step n⟩
  valid n q x hx := by
    simp only [Window.holds,Rat.cast_add,Rat.cast_sub]
    obtain ⟨h,k⟩ := abs_le.mp (hx i)
    constructor <;> linarith only [h,k]
  tends q x hx := by
    simp only [Window.exactAt,Rat.cast_add,Rat.cast_sub]
    exact ⟨by simpa only [sub_zero] using (hx i).sub step_lim,
      by simpa only [add_zero] using (hx i).add step_lim⟩

@[macro_inline] def lit (t : ℚ) : Pipe (ι:=ι) (fun _ => (t:ℝ)) where
  run _ _ := ⟨t,t⟩
  valid _ _ _ _ := ⟨le_rfl,le_rfl⟩
  tends _ _ _ := ⟨tendsto_const_nhds,tendsto_const_nhds⟩

@[macro_inline] def cast (p : Pipe f) (h : ∀ x,f x=g x) : Pipe g where
  run := p.run
  valid n q x hx := by rw [←h];exact p.valid n q x hx
  tends q x hx := by rw [←h];exact p.tends q x hx

@[macro_inline] def zero : Pipe (ι:=ι) (fun _ => 0) := (lit 0).cast (fun _ => by norm_num)
@[macro_inline] def one : Pipe (ι:=ι) (fun _ => 1) := (lit 1).cast (fun _ => by norm_num)
@[macro_inline] def two : Pipe (ι:=ι) (fun _ => 2) := (lit 2).cast (fun _ => by norm_num)
@[macro_inline] def sqrt (p : Pipe f) : Pipe (fun x => √(f x)) where
  run n q := (p.run n q).root n
  valid n q x hx := (p.valid n q x hx).root n
  tends q x hx := (p.tends q x hx).root

@[macro_inline] def add (p : Pipe f) (r : Pipe g) : Pipe (fun x => f x+g x) where
  run n q := (p.run n q).add (r.run n q)
  valid n q x hx := (p.valid n q x hx).add (r.valid n q x hx)
  tends q x hx := (p.tends q x hx).add (r.tends q x hx)

@[macro_inline] def sub (p : Pipe f) (r : Pipe g) : Pipe (fun x => f x-g x) where
  run n q := (p.run n q).sub (r.run n q)
  valid n q x hx := (p.valid n q x hx).sub (r.valid n q x hx)
  tends q x hx := (p.tends q x hx).sub (r.tends q x hx)

@[macro_inline] def mul (p : Pipe f) (r : Pipe g) : Pipe (fun x => f x*g x) where
  run n q := (p.run n q).mul (r.run n q)
  valid n q x hx := (p.valid n q x hx).mul (r.valid n q x hx)
  tends q x hx := (p.tends q x hx).mul (r.tends q x hx)

@[macro_inline] def bot (p : Pipe f) (r : Pipe g) : Pipe (fun x => min (f x) (g x)) where
  run n q := (p.run n q).bot (r.run n q)
  valid n q x hx := (p.valid n q x hx).bot (r.valid n q x hx)
  tends q x hx := (p.tends q x hx).bot (r.tends q x hx)

@[macro_inline] def top (p : Pipe f) (r : Pipe g) : Pipe (fun x => max (f x) (g x)) where
  run n q := (p.run n q).top (r.run n q)
  valid n q x hx := (p.valid n q x hx).top (r.valid n q x hx)
  tends q x hx := (p.tends q x hx).top (r.tends q x hx)

@[macro_inline] def sq (p : Pipe f) : Pipe (fun x => f x^2) :=
  (p.mul p).cast fun _ => (pow_two _).symm
def pow (p : Pipe f) : (n : ℕ) → Pipe (fun x => f x^n)
  | 0 => one.cast (fun _ => (pow_zero _).symm)
  | n+1 => ((p.pow n).mul p).cast (fun _ => (pow_succ _ _).symm)
@[macro_inline] def half (p : Pipe f) : Pipe (fun x => f x/2) :=
  (p.mul (lit (1/2))).cast fun _ => by push_cast;ring
@[macro_inline] def neg (p : Pipe f) : Pipe (fun x => -f x) := (zero.sub p).cast (fun _ => zero_sub _)
end Pipe

end PL01.Family.Coin.Noise.Compute
