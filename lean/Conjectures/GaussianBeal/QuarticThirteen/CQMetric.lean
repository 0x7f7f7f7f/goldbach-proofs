import Conjectures.GaussianBeal.QuarticThirteen.CQBaseGrid
namespace QuarticOdd.Geo

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem NZ (z : G) : (N z:ℤ) = z.re^2 + z.im^2 := by
  rw [N,GaussianInt.abs_natCast_norm,Zsqrtd.norm_def]; ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem Nstar (z : G) : N (star z)=N z := by rw [N,N,Zsqrtd.norm_conj]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem scale (z : G) (r : ℕ) (h : N z ≤ r^2) :
    z.re≤r ∧ z.im≤r ∧ -(r:ℤ)≤z.re ∧ -(r:ℤ)≤z.im := by
  have a : (N z:ℤ) ≤ (r:ℤ)^2 := by exact_mod_cast h
  rw [NZ] at a
  have f (x : ℤ) (h : x^2≤(r:ℤ)^2) : x≤r ∧ -(r:ℤ)≤x := by
    constructor <;> by_contra! b <;> nlinarith
  have x := f z.re (by linarith [sq_nonneg z.im])
  have y := f z.im (by linarith [sq_nonneg z.re])
  exact ⟨x.1,y.1,x.2,y.2⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem triangle (x y : G) {a b : ℕ} (hx : N x≤a^2) (hy : N y≤b^2) :
    N (x+y) ≤ (a+b)^2 := by
  have t : N (x*star y) ≤ (a*b)^2 := by
    rw [normMul,Nstar,mul_pow]
    exact Nat.mul_le_mul hx hy
  have e := (scale _ _ t).1
  rw [Zsqrtd.re_mul,Zsqrtd.re_star,Zsqrtd.im_star,Int.natCast_mul] at e
  have u : (N x:ℤ)≤(a:ℤ)^2 := by exact_mod_cast hx
  have v : (N y:ℤ)≤(b:ℤ)^2 := by exact_mod_cast hy
  suffices (N (x+y):ℤ) ≤ ((a:ℤ)+(b:ℤ))^2 by exact_mod_cast this
  rw [NZ] at u v
  rw [NZ,Zsqrtd.re_add,Zsqrtd.im_add]
  nlinarith only [e,u,v]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem para (x y : G) : N (x-y)+N (x+y)=2*(N x+N y) := by
  apply Nat.cast_injective (R:=ℤ)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,NZ,Zsqrtd.re_sub,Zsqrtd.im_sub,
    Zsqrtd.re_add,Zsqrtd.im_add]
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def mid : G := ⟨88,88⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem centerDisk {c : G} (hr : 0≤c.re) (hi : 0≤c.im) (hc : N c≤31066) :
    N (c-mid) ≤ 125^2 := by
  have h : (N c:ℤ)≤31066 := by exact_mod_cast hc
  rw [NZ] at h
  suffices (N (c-mid):ℤ) ≤ 125^2 by exact_mod_cast this
  rw [NZ,Zsqrtd.re_sub,Zsqrtd.im_sub]
  dsimp [mid]
  by_cases e : c.re+c.im≤176
  · nlinarith [mul_nonneg (add_nonneg hr hi) (sub_nonneg.mpr e),mul_nonneg hr hi]
  · linarith

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def coarse (E R : ℕ) := E^2 / max E R

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def radius (E R : ℕ) :=
  let L := coarse E R
  E^2 / max (max E R) (4*R-2*E-L)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem scalar {X Y P R E : ℕ} (he : 0<E) (ha : X*Y≤E^2)
    (h : X≤Y) (hs : X+Y=2*(P+R)) (ht : R≤P+E) :
    X≤radius E R := by
  have hd : X≤E := by nlinarith only [ha,Nat.mul_le_mul_left X h]
  have h1 : X * max E R ≤ E^2 := by
    rcases le_total R E with e|e
    · rw [max_eq_left e,sq]
      exact Nat.mul_le_mul_right E hd
    · rw [max_eq_right e]
      exact (Nat.mul_le_mul_left X (show R≤Y by omega)).trans ha
  have hc : X≤coarse E R := (Nat.le_div_iff_mul_le (show 0<max E R by omega)).mpr h1
  apply (Nat.le_div_iff_mul_le (show 0<max (max E R) (4*R-2*E-coarse E R) by omega)).mpr
  rcases le_total (4*R-2*E-coarse E R) (max E R) with e|e
  · rwa [max_eq_left e]
  · rw [max_eq_right e]
    exact (Nat.mul_le_mul_left X (show 4*R-2*E-coarse E R≤Y by omega)).trans ha

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem twoCenters {u g : G} {E : ℕ} (he : 0<E) (h : N (u^2-g^2)≤E^2) :
    N (u-g)≤radius E (N g) ∨ N (u+g)≤radius E (N g) := by
  have l : N g ≤ N u + E := by
    have hv := triangle (u^2) (-(u^2-g^2)) (a:=N u) (b:=E)
        (normPow _ 2).le (by rw [normNeg];exact h)
    rw [show u^2+ -(u^2-g^2) = g^2 by ring,normPow] at hv
    nlinarith
  rw [show u^2-g^2 = (u-g)*(u+g) by ring,normMul] at h
  rcases le_total (N (u-g)) (N (u+g)) with f|f
  · exact Or.inl (scalar he h f (para _ _) l)
  · rw [mul_comm] at h
    exact Or.inr (scalar he h f (by rw [add_comm,para]) l)
end QuarticOdd.Geo
