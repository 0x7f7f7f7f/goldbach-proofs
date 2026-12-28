import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesSheet

/-! Integer arithmetic for the charges of rational simplex cones.
The amplitude and reciprocal density are rounded upwards separately. -/
namespace AdjacentPair.Shares.Cone
open Finset Filter MeasureTheory
open scoped Classical Topology

variable {P H A : Type} {k : ℕ}

def scale : ℕ := 1000000000000

structure Grid (k : ℕ) (P : Type) where
  coord : P → Fin k → ℕ
  den : P → ℕ
  prod : P → ℕ
  det : List P → ℕ
  hcoord : ∀ p i, 0 < coord p i
  hden : ∀ p, den p = ∑ i, coord p i
  hpos : ∀ p, 0 < den p
  hprod : ∀ p, prod p = ∏ i, coord p i
  hdet : ∀ u : Fin k → P, (det (List.ofFn u) : ℝ) =
    |(Matrix.of fun i j => (coord (u j) i : ℝ)).det|

namespace Grid

variable (G : Grid k P)

def density (p : P) : ℕ := scale * (G.den p)^k / G.prod p + 1

def amp (a : P → ℕ) (p : P) : ℕ := scale * a p / (800 * G.den p) + 1

def fee (a : P → ℕ) (t : List P) : ℕ :=
  let d := (t.map G.den).prod
  let s := (t.map G.density).sum
  let m := (t.map (fun p => G.amp a p * (s + G.density p))).sum
  G.det t * m / d + 1

def good (t : List P) : Bool := decide (t.length = k ∧ 0 < G.det t)

noncomputable section

def vertex (p : P) (i : Fin k) : ℝ := (G.coord p i : ℝ) / G.den p

theorem vertex_pos (p : P) (i : Fin k) : 0 < G.vertex p i :=
  div_pos (by exact_mod_cast G.hcoord p i) (by exact_mod_cast G.hpos p)

theorem vertex_sum (p : P) : ∑ i, G.vertex p i = 1 := by
  simp only [vertex, ← Finset.sum_div, ← Nat.cast_sum, ← G.hden]
  exact div_self (by exact_mod_cast (G.hpos p).ne')

def mat (u : Fin k → P) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => G.vertex (u j) i

theorem det_eq (u : Fin k → P) : |(G.mat u).det| =
    (G.det (List.ofFn u):ℝ) / ∏ i, (G.den (u i):ℝ) := by
  rw [G.hdet]
  have he : (G.mat u).det =
      (∏ j, (G.den (u j):ℝ)⁻¹) * (Matrix.of fun i j => (G.coord (u j) i : ℝ)).det := by
    rw [← Matrix.det_mul_row]
    congr 1
    ext i j
    simp [mat,vertex,div_eq_mul_inv,mul_comm]
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ∏ j, (G.den (u j):ℝ)⁻¹),
    prod_inv_distrib,div_eq_mul_inv,mul_comm]

theorem ceil_div (x y : ℕ) (hy : 0 < y) :
    (x:ℝ)/y ≤ ((x/y+1:ℕ):ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hy : (0:ℝ) < y)).mpr
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self _)).le

theorem density_bound (p : P) :
    (∏ i, G.vertex p i)⁻¹ ≤ (G.density p:ℝ) / scale := by
  have hp : 0 < G.prod p := by rw [G.hprod]; exact prod_pos fun i _ => G.hcoord p i
  simp only [vertex,prod_div_distrib, ← Nat.cast_prod, ← G.hprod,
    prod_const,card_univ,Fintype.card_fin,inv_div]
  rw [le_div_iff₀ (by norm_num [scale] : (0:ℝ) < scale),mul_comm,← mul_div_assoc]
  simpa only [Nat.cast_mul,Nat.cast_pow,density] using ceil_div (scale * (G.den p)^k) _ hp

theorem amp_bound (a : P → ℕ) (p : P) :
    (a p:ℝ)/(800*G.den p) ≤ (G.amp a p:ℝ)/scale := by
  rw [le_div_iff₀ (by norm_num [scale] : (0:ℝ) < scale),mul_comm,← mul_div_assoc]
  simpa only [Nat.cast_mul,Nat.cast_ofNat,amp] using
    ceil_div (scale*a p) (800*G.den p) (Nat.mul_pos (by decide) (G.hpos p))

def patch (u : Fin k → P) (a : P → ℕ) (h : 0 < G.det (List.ofFn u)) : Patch k where
  shape := ⟨G.mat u,(G.mat u)⁻¹,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by
    rw [← abs_pos,G.det_eq]
    exact div_pos (by exact_mod_cast h) (prod_pos fun i _ => by exact_mod_cast G.hpos (u i)))),
    fun i => G.vertex_sum (u i)⟩
  a := fun i => (G.amp a (u i) : ℝ) / scale
  ha := fun _ => by positivity
  hv := fun i j => G.vertex_pos (u j) i

theorem patch_price (u : Fin k → P) (a : P → ℕ) (h : 0 < G.det (List.ofFn u)) :
    (G.patch u a h).price ≤ (G.fee a (List.ofFn u):ℝ) / ((scale^2:ℕ):ℝ) := by
  let T := G.patch u a h
  let D := G.det (List.ofFn u)
  let den := ∏ i, G.den (u i)
  let S := ∑ i, G.density (u i)
  let m := ∑ i, G.amp a (u i) * (S + G.density (u i))
  have hp : 0 < den := prod_pos fun i _ => G.hpos (u i)
  have he : G.fee a (List.ofFn u) = D*m/den + 1 := by
    simp [fee,List.map_ofFn,List.sum_ofFn,List.prod_ofFn,Function.comp_def,D,den,m,S]
  have hdet : |T.shape.v.det| = (D:ℝ) / den := by
    dsimp only [den]
    rw [Nat.cast_prod]
    exact G.det_eq u
  have hw (i) : T.shape.vertexWeight i ≤ (G.density (u i):ℝ) / scale :=
    G.density_bound _
  have hs : (∑ i, T.shape.vertexWeight i) ≤ (S:ℝ) / scale := by
    simpa [S,Finset.sum_div] using sum_le_sum (s := univ) (fun i _ => hw i)
  have hm : (∑ i, T.a i * ((∑ j, T.shape.vertexWeight j) + T.shape.vertexWeight i))
      ≤ (m:ℝ) / ((scale^2:ℕ):ℝ) := by
    simp only [m,Nat.cast_sum, Finset.sum_div,Nat.cast_mul,Nat.cast_add,Nat.cast_pow]
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add hs (hw i)) (T.ha i)).trans_eq ?_
    change (G.amp a (u i) : ℝ)/scale * _ = _
    ring
  change T.price ≤ _
  rw [Patch.price,hdet,he]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  have hx := div_le_div_of_nonneg_right (ceil_div (D*m) _ hp)
    (by positivity : (0:ℝ) ≤ ((scale^2:ℕ):ℝ))
  rw [Nat.cast_mul] at hx
  exact (le_of_eq (by ring)).trans hx

/-- The score is bounded by a linear combination of vertex amplitudes.
The weights in this statement may be unnormalized in the proof of coverage.
The row sum condition restores their normalization automatically. -/
theorem ratio_bound {B : (Fin k → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}
    {t : List P} {a : P → ℕ} (ht : G.good t = true)
    (hs : ∀ z, B z → ∑ i, z i = 1)
    (ha : ∀ (z : Fin k → ℝ), B z → ∀ u : Fin k → P, List.ofFn u = t →
      ∀ w : Fin k → ℝ, (∀ i, 0 ≤ w i) → z = ∑ i, w i • G.vertex (u i) →
      |F z| ≤ ∑ i, w i * ((a (u i):ℝ) / (800*G.den (u i)))) :
    RatioBound (fun z => B z ∧ Fan.span G.vertex t z)
      (fun z => |F z| / ∏ j, z j) (scale^2) (G.fee a t) := by
  obtain ⟨ht,h⟩ := of_decide_eq_true ht
  let u (i : Fin k) := t.get (i.cast ht.symm)
  have he : List.ofFn u = t := by
    apply List.ext_getElem
    · simp [ht]
    · intro i hi hi'
      simp [u]
  have hd : 0 < G.det (List.ofFn u) := he.symm ▸ h
  let T := G.patch u a hd
  refine ⟨T.bound,T.integrable,T.nonneg,T.integral.le.trans ?_,?_⟩
  · simpa only [he] using G.patch_price u a hd
  rintro z ⟨hb,hw⟩ r hr
  obtain ⟨w,hw,he'⟩ := hw
  let w' (i : Fin k) := w (i.cast ht.symm)
  have hn (i) : 0 ≤ w' i := hw _
  have hz : z = ∑ i, w' i • G.vertex (u i) := by
    refine he'.trans (Fintype.sum_equiv (finCongr ht) _ _ ?_)
    intro i
    simp [w',u]
  have hz' (j) : z j = ∑ i, w' i * T.shape.v j i := by
    rw [hz,Finset.sum_apply]
    rfl
  have h1 : ∑ i, w' i = 1 := by
    have hs' := hs z hb
    simp_rw [hz',Finset.sum_comm (s := univ) (t := univ) (f := fun j i => w' i * T.shape.v j i),
      ← Finset.mul_sum,T.shape.sums,mul_one] at hs'
    exact hs'
  refine T.shape.cap_bound T.hv T.ha hn h1 hz' ?_ hr
  exact (ha z hb u he w' hn hz).trans
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (G.amp_bound a (u i)) (hn i))

end
end Grid
end AdjacentPair.Shares.Cone
