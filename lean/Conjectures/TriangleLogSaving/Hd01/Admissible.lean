import Conjectures.TriangleLogSaving.Hd01.Factors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.TriangleLogSaving.Hd01.Profiles
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Conjectures.TriangleLogSaving.Hd01.Realization
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

-- CubeEdgeLog
section
noncomputable section
namespace HD01
variable {Y Z d P : ℕ}

theorem Cube.edge_top (s : Scale Y Z d P) {n : ℕ} (hn : n ≤ 75*Z*Y^2000) :
    n ≤ Y^2001 := by
  have h : 75*Z ≤ Y := (Nat.mul_le_mul_right Z (by decide : 75 ≤ 10000)).trans s.scaleZ
  refine hn.trans ((Nat.mul_le_mul_right _ h).trans ?_)
  rw [mul_comm Y, ← pow_succ]

private theorem lower_base {m n : ℕ} (h : Y^m ≤ n) (hm : m ≠ 0) : Y ≤ n :=
  (Nat.le_self_pow hm Y).trans h

theorem log_bounds (s : Scale Y Z d P) (n : ℕ) (hlo : Y^2000 ≤ n)
    (hn : n ≤ 75*Z*Y^2000) :
    Real.log Y ≤ 1 + Real.log n ∧ 1 + Real.log n ≤ 2002 * Real.log Y := by
  have hy : 0 < (Y : ℝ) := Nat.cast_pos.mpr s.ypos
  have hy' : Y ≤ n := lower_base hlo (by decide)
  have hln := Real.log_le_log hy (Nat.cast_le.mpr hy')
  have hnpos : 0 < (n : ℝ) := hy.trans_le (Nat.cast_le.mpr hy')
  have hln' := Real.log_le_log hnpos (Nat.cast_le.mpr (Cube.edge_top s hn))
  rw [Nat.cast_pow, Real.log_pow, show ((2001 : ℕ) : ℝ) = 2001 by norm_num] at hln'
  exact ⟨by linarith only [hln], by linarith only [hln', s.hlog]⟩

namespace Cube

theorem edge_exp (s : Scale Y Z d P) {n : ℕ} (hlo : Y^2000 ≤ n)
    (hn : n ≤ 75*Z*Y^2000) :
    Real.exp ((1 + Real.log n)^(3/50 : ℝ)) ≤ Y := by
  have hy : 0 < (Y : ℝ) := Nat.cast_pos.mpr s.ypos
  have hs : 2002 ≤ Real.log Y := by linarith only [s.logs, Nat.cast_nonneg (α := ℝ) Z]
  have hl := log_bounds s n hlo hn
  have h0 : 0 ≤ Real.log Y := zero_le_one.trans s.hlog
  rw [← Real.le_log_iff_exp_le hy]
  calc
    _ ≤ (1 + Real.log n)^(1/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (s.hlog.trans hl.1) (by norm_num)
    _ = Real.sqrt (1 + Real.log n) := (Real.sqrt_eq_rpow _).symm
    _ ≤ Real.sqrt ((Real.log Y)^2) := by
      apply Real.sqrt_le_sqrt
      rw [sq]
      exact hl.2.trans (mul_le_mul_of_nonneg_right hs h0)
    _ = Real.log Y := Real.sqrt_sq h0

theorem edge_floor (s : Scale Y Z d P) {n : ℕ} (hlo : Y^2000 ≤ n)
    (hn : n ≤ 75*Z*Y^2000) :
    ⌊(n : ℝ)/(1 + Real.log n)^12⌋₊ < Y^2000 := by
  have hl := (log_bounds s n hlo hn).1
  have h1 := s.hlog.trans hl
  have hL : 75 * (Z : ℝ) < (1 + Real.log n)^12 := by
    refine (show 75 * (Z : ℝ) < 1 + Real.log n by linarith only [s.logs, hl]).trans_le ?_
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 12)
  have hpow : 0 < ((Y^2000 : ℕ) : ℝ) := Nat.cast_pos.mpr (s.ypow 2000)
  have hcast : (n : ℝ) ≤ 75 * (Z : ℝ) * ((Y^2000 : ℕ) : ℝ) := by
    have he := (Nat.cast_le (α := ℝ)).mpr hn
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at he
    exact he
  have hpos : 0 < (1 + Real.log n)^12 := pow_pos (zero_lt_one.trans_le h1) _
  apply (Nat.floor_lt (div_nonneg (Nat.cast_nonneg _) hpos.le)).mpr
  rw [div_lt_iff₀ hpos, mul_comm _ ((1 + Real.log n)^12)]
  exact hcast.trans_lt (mul_lt_mul_of_pos_right hL hpow)

end Cube
end HD01
end
end

-- CubeEdgePower
section
noncomputable section
namespace HD01.Cube

variable {Y Z d P : ℕ}

theorem factor_low (s : Scale Y Z d P) {a p i j : ℕ}
    (ha : Y^2000 ≤ a*p) (hp : p ≤ Y^j) (hij : i+j = 2000) : Y^i ≤ a := by
  apply Nat.le_of_mul_le_mul_right _ (s.ypow j)
  rw [← pow_add, hij]
  exact ha.trans (Nat.mul_le_mul_left a hp)

theorem factor_high (s : Scale Y Z d P) {a p i j : ℕ}
    (ha : a*p ≤ Y^2001) (hp : Y^j < p) (hij : i+j = 2001) : a ≤ Y^i := by
  apply Nat.le_of_mul_le_mul_right _ (s.ypow j)
  rw [← pow_add, hij]
  exact (Nat.mul_le_mul_left a hp.le).trans ha

theorem large_power (s : Scale Y Z d P) {a i n j m : ℕ}
    (hn : n ≤ Y^m) (ha : Y^i ≤ a) (hij : m < i*j) : n < a^j := by
  have h1 : Y^m < Y^(i*j) := Nat.pow_lt_pow_right s.hy hij
  rw [pow_mul] at h1
  exact (hn.trans_lt h1).trans_le (Nat.pow_le_pow_left ha j)

theorem small_power (s : Scale Y Z d P) {b i n j m : ℕ}
    (hn : Y^m ≤ n) (hb : b ≤ Y^i) (hij : i*j ≤ m) : b^j ≤ n := by
  have h1 : Y^(i*j) ≤ Y^m := Nat.pow_le_pow_right s.ypos hij
  rw [pow_mul] at h1
  exact (Nat.pow_le_pow_left hb j).trans (h1.trans hn)

theorem factor_pos (s : Scale Y Z d P) {a u : ℕ} (ha : Y^u ≤ a) : 0 < a :=
  (s.ypow u).trans_le ha

theorem factor_gap (s : Scale Y Z d P) {a b n u v : ℕ}
    (hlo : Y^2000 ≤ n) (hn : n ≤ 75*Z*Y^2000) (ha : a ≤ Y^u) (hb : Y^v ≤ b)
    (huv : u+1 < v) :
    (a : ℝ) * Real.exp ((1 + Real.log n)^(3/50 : ℝ)) < b := by
  have hgap : a * Y < b := by
    refine (Nat.mul_le_mul_right Y ha).trans_lt ?_
    rw [← pow_succ]
    exact (Nat.pow_lt_pow_right s.hy huv).trans_le hb
  have hcast := (Nat.cast_lt (α := ℝ)).mpr hgap
  rw [Nat.cast_mul] at hcast
  exact (mul_le_mul_of_nonneg_left (edge_exp s hlo hn) (Nat.cast_nonneg _)).trans_lt hcast

end HD01.Cube
end
end

-- CubeEdge
section
open Finset
noncomputable section
namespace HD01

def edges (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (open scoped Classical in
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
E)

theorem edge_pass {Y Z d P : ℕ} (s : Scale Y Z d P) (n a b p q : ℕ)
    (h : a*p+b*q=n) (hna : Y^2000 ≤ a*p) (hnb : Y^2000 ≤ b*q)
    (hn : n ≤ 75*Z*Y^2000) (hpp : p.Prime) (hqp : q.Prime)
    (hplo : Y^1456 < p) (hphi : p ≤ Y^1460) (hqlo : Y^1376 < q) (hqhi : q ≤ Y^1380) :
    ((a,b),(p,q)) ∈ edges n := by
  have hap : a*p ≤ n := (Nat.le_add_right (a*p) (b*q)).trans h.le
  have hbq : b*q ≤ n := (Nat.le_add_left (b*q) (a*p)).trans h.le
  have hlo := hna.trans hap
  have htop := Cube.edge_top s hn
  have hal : Y^540 ≤ a := Cube.factor_low s hna hphi rfl
  have hau : a ≤ Y^545 := Cube.factor_high s (hap.trans htop) hplo rfl
  have hbl : Y^620 ≤ b := Cube.factor_low s hnb hqhi rfl
  have hbu : b ≤ Y^625 := Cube.factor_high s (hbq.trans htop) hqlo rfl
  have ha := Cube.factor_pos s hal
  have hb := Cube.factor_pos s hbl
  have hj1 : (a,b) ∈ Icc 1 n ×ˢ Icc 1 n :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right a hpp.pos).trans hap⟩,
      mem_Icc.mpr ⟨hb,(Nat.le_mul_of_pos_right b hqp.pos).trans hbq⟩⟩
  have hj2 : (p,q) ∈ Icc 1 n ×ˢ Icc 1 n :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨hpp.pos,(Nat.le_mul_of_pos_left p ha).trans hap⟩,
      mem_Icc.mpr ⟨hqp.pos,(Nat.le_mul_of_pos_left q hb).trans hbq⟩⟩
  have hpq : q < p := (powUp hqhi s.hy (by decide : 1380 ≤ 1456)).trans_lt hplo
  have hp2 : n < p^2 := Cube.large_power s htop hplo.le (by decide)
  have hq2 : n < q^2 := Cube.large_power s htop hqlo.le (by decide)
  have ha4 : n < a^4 := Cube.large_power s htop hal (by decide)
  have hb3 : b^3 ≤ n := Cube.small_power s hlo hbu (by decide)
  have hm := Cube.edge_floor s hlo hn
  have hleft := hm.trans_le hna
  have hright := lt_of_lt_of_eq (Nat.add_lt_add_left (hm.trans_le hnb) (a*p)) h
  unfold edges
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hj1,hj2⟩, h, hpq.ne', hpp, hqp, hp2, hq2,
    hleft, hright, ha4, hb3, Cube.factor_gap s hlo hn hau hbl (by decide)⟩

end HD01
end
end

-- Sites
section
open Finset
noncomputable section
namespace HD01

abbrev Edge := (ℕ × ℕ) × (ℕ × ℕ)

variable {Y Z z W d P i j a b u v n ℓ : ℕ} {D F : Finset ℕ}

namespace Part
def tag (A : Part Y D i j u) (k : ℕ) := k * A.seed

theorem tag_mul (A : Part Y D i j u) (k : ℕ) : A.tag k * A.p = k * u := by
  rw [tag, mul_assoc, A.seed_mul]

def link (A : Part Y D i 1456 u) (B : Part Y F j 1376 v) (a b : ℕ) : Edge :=
  ((A.tag a,B.tag b),(A.p,B.p))

theorem edge_mem (A : Part Y D i 1456 u) (B : Part Y F j 1376 v)
    (s : Scale Y W d P) (hn : n ≤ 75*W*Y^2000)
    (h : a*u + b*v = n) (hl : Y^2000 ≤ a*u) (hr : Y^2000 ≤ b*v) :
    A.link B a b ∈ edges n := by
  unfold link
  refine edge_pass s _ _ _ _ _ ?_ ?_ ?_ hn A.prime B.prime A.lower
    (powUp A.upper s.hy (by decide)) B.lower (powUp B.upper s.hy (by decide))
  · rwa [A.tag_mul,B.tag_mul]
  · rwa [A.tag_mul]
  · rwa [B.tag_mul]

end Part

namespace Cell

def sites (ℓ : ℕ) (x : Cell Y Z z D) : Rect Edge :=
  ⟨x.A.link x.B (ℓ*(9*(z+2))) (ℓ*(3*z*(z+2))),
   x.A.link x.E (ℓ*(3*(z+2))) (ℓ*(3*(z+2))),
   x.C.link x.B (ℓ*(3*(z+2))) (ℓ*(3*(z+2))),
   x.C.link x.E (ℓ*(3*z)) (ℓ*9)⟩

theorem ceiling (x : Cell Y Z z D) (hW : ℓ*Z ≤ W) :
    ℓ*x.n ≤ 75*W*Y^2000 := by
  calc
    _ ≤ ℓ*(75*Z*Y^2000) := Nat.mul_le_mul_left _ x.fr.normal.2
    _ = 75*(ℓ*Z)*Y^2000 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW)

set_option maxHeartbeats 800000 in
theorem sites_mem (x : Cell Y Z z D) (s : Scale Y W d P)
    (hW : ℓ*Z ≤ W) (hl : 0 < ℓ) :
    (sites ℓ x).In (edges (ℓ*x.n)) := by
  have f := x.fr
  have hn := x.ceiling hW
  have hz : 0 < z := f.zone
  have hm {i j : ℕ} (hi : 0 < i) (hj : Y^2000 ≤ j) :
      Y^2000 ≤ ℓ*i*j := hj.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hl hi))
  have hv : Y^2000 ≤ ℓ*(3*(z+2))*x.v :=
    f.vb.1.trans (Nat.mul_le_mul_right _ ((show z ≤ 3*(z+2) by omega).trans
      (Nat.le_mul_of_pos_left _ hl)))
  have hv' : Y^2000 ≤ ℓ*(3*z*(z+2))*x.v :=
    f.vb.1.trans (Nat.mul_le_mul_right _ (le_trans (by omega : z ≤ 3*z) <|
      (Nat.le_mul_of_pos_right _ (show 0 < z+2 by omega)).trans (Nat.le_mul_of_pos_left _ hl)))
  refine ⟨x.A.edge_mem x.B s hn ?_ (hm (by positivity) f.ub.1) hv',
    x.A.edge_mem x.E s hn ?_ (hm (by positivity) f.ub.1) (hm (by positivity) f.fourths.1),
    x.C.edge_mem x.B s hn ?_ (hm (by positivity) f.thirds.1) hv,
    x.C.edge_mem x.E s hn ?_ (hm (by positivity) f.thirds.1) (hm (by positivity) f.fourths.1)⟩
  · unfold n center; ring
  · unfold n center fourth; ring
  · rw [mul_assoc ℓ,mul_assoc ℓ,← mul_add]; exact congrArg (ℓ * ·) f.sum_other
  · rw [mul_assoc ℓ,mul_assoc ℓ,← mul_add]; exact congrArg (ℓ * ·) f.sum_last

theorem recover {x y : Cell Y Z z D} (h : x.n = y.n) :
    x.mid = y.mid := by
  rw [n_eq,n_eq] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

theorem via_u {x y : Cell Y Z z D} (h : x.n = y.n) (hu : x.u = y.u) :
    x.pt = y.pt := by
  have hm := recover h
  unfold mid at hm
  rw [hu] at hm
  have hv := Nat.eq_of_mul_eq_mul_left (show 0 < z from x.fr.zone) (Nat.add_left_cancel hm)
  exact Prod.ext hu hv

theorem via_third {x y : Cell Y Z z D} (h : x.n = y.n)
    (hu : third z x.u x.v = third z y.u y.v) : x.pt = y.pt := by
  have hm := recover h
  have huv : ∀ w : Cell Y Z z D, third z w.u w.v + w.v = w.mid := by
    intro w
    unfold third mid
    rw [add_assoc,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel w.fr.zone]
  have hv : x.v = y.v := Nat.add_left_cancel
    (show third z y.u y.v + x.v = third z y.u y.v + y.v by rw [← hu,huv,hm,hu,huv])
  unfold mid at hm
  rw [hv] at hm
  exact via_u h (Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel hm))

private theorem recover_link {u' v' i' j' : ℕ} {D' F' : Finset ℕ}
    {A : Part Y D i 1456 u} {B : Part Y F j 1376 v}
    {A' : Part Y D' i' 1456 u'} {B' : Part Y F' j' 1376 v'} (ha : 0 < a)
    (he : A.link B a b = A'.link B' a b) : u = u' := by
  have h := congrArg (fun e : Edge => e.1.1*e.2.1) he
  simp only [Part.link, Part.tag_mul] at h
  exact Nat.eq_of_mul_eq_mul_left ha h

theorem recover_site {x y : Cell Y Z z D} (hl : 0 < ℓ) (h : x.n = y.n)
    (he : (sites ℓ x).a = (sites ℓ y).a ∨ (sites ℓ x).b = (sites ℓ y).b ∨
      (sites ℓ x).c = (sites ℓ y).c ∨ (sites ℓ x).e = (sites ℓ y).e) : x.pt = y.pt := by
  have hz : 0 < z := x.fr.zone
  simp only [sites] at he
  rcases he with he | he | he | he
  · exact via_u h (recover_link (by positivity) he)
  · exact via_u h (recover_link (by positivity) he)
  · exact via_third h (recover_link (by positivity) he)
  · exact via_third h (recover_link (by positivity) he)

end Cell
end HD01
end
end

-- SWGrid
section
namespace HD01.SW

def Stable (b d t : ℕ) : Prop :=
  ∀ j : ℕ, 20*(j*t) ≤ (b+1)*d → 20*(j*t) ≤ b*d

private theorem unique_crossing {b d t i k : ℕ} (ht : d < 2*t)
    (hk : k ≤ 4) (hik : i < k)
    (hi' : ¬ Stable (b+i) d t) (hk' : ¬ Stable (b+k) d t) : False := by
  simp only [Stable, not_forall, not_le] at hi' hk'
  obtain ⟨j,ju,jl⟩ := hi'
  obtain ⟨l,lu,ll⟩ := hk'
  have h1 := Nat.mul_le_mul_right d (show b+i+1 ≤ b+k by omega)
  have h2 := Nat.mul_le_mul_right d (show b+k+1 ≤ b+i+5 by omega)
  have h3 : j < l := by
    by_contra! ge
    have h4 := Nat.mul_le_mul_right t ge
    omega
  have h4 := Nat.mul_le_mul_right t (show j+1 ≤ l by omega)
  rw [Nat.add_mul, Nat.one_mul] at h4
  rw [Nat.add_mul (b+i) 5 d] at h2
  omega

private theorem cover (b d t : ℕ) (ht : d < 2*t) :
    ∃ a : ℕ, ∀ i : ℕ, i ≤ 4 → i ≠ a → Stable (b+i) d t := by
  by_cases he : ∃ i : ℕ, i ≤ 4 ∧ ¬ Stable (b+i) d t
  · obtain ⟨a,ha,h⟩ := he
    refine ⟨a,fun i hi hia => ?_⟩
    by_contra h'
    rcases lt_or_gt_of_ne hia with hi'|hi'
    · exact unique_crossing ht ha hi' h' h
    · exact unique_crossing ht hi hi' h h'
  · exact ⟨5,fun i hi _ => by_contra fun h => he ⟨i,hi,h⟩⟩

private theorem escape (a b c d : ℕ) :
    ∃ i : ℕ, i ≤ 4 ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  by_contra! h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  omega

theorem grid {R d t t' s s' : ℕ} (hR : 5 ≤ R)
    (ht : d < 2*t) (htt : t < t') (hs : d < 2*s) (hss : s < s') :
    ∃ b : ℕ, 24*R ≤ b ∧ b+1 ≤ 25*R ∧
      Stable b d t ∧ Stable b d t' ∧ Stable b d s ∧ Stable b d s' := by
  obtain ⟨a,ha⟩ := cover (24*R) d t ht
  obtain ⟨a',ha'⟩ := cover (24*R) d t' (by omega)
  obtain ⟨c,hc⟩ := cover (24*R) d s hs
  obtain ⟨c',hc'⟩ := cover (24*R) d s' (by omega)
  obtain ⟨i,hi,ia,ia',ic,ic'⟩ := escape a a' c c'
  exact ⟨24*R+i,by omega,by omega,ha i hi ia,ha' i hi ia',hc i hi ic,hc' i hi ic'⟩

end HD01.SW
end

-- ArDefs
section
open Finset Real
open scoped Classical
noncomputable section
namespace HD01.Ar

variable {Y Z z : ℕ} {D : Finset ℕ}

/-- The four labels encode the small factors of the corresponding coefficients. -/
def lab (i : Fin 4) (x : Cell Y Z z D) : ℕ × ℕ :=
  ![(x.A.t,x.A.r*x.A.h), (x.B.t,x.B.r*x.B.h),
    (x.C.t,x.C.r*x.C.h), (x.E.t,x.E.r*x.E.h)] i

def edge (ℓ : ℕ) (x : Cell Y Z z D) : Fin 4 → Edge :=
  ![(x.sites ℓ).a, (x.sites ℓ).b, (x.sites ℓ).c, (x.sites ℓ).e]

/-- Uniform estimates for one fibre, with constants independent of α, ε, R and k. -/
structure Good (Y Z z R d b n₀ : ℕ) (D : Finset ℕ) (S : Finset (Cell Y Z z D))
    (μ : Fin 4 → ℕ × ℕ → ℝ) (α ε c C : ℝ) : Prop where
  ybig : 200 ≤ Y
  hlog : 1 ≤ log Y
  dlow : 2*Y^125 ≤ d
  thin : Thin Y d D
  zlo : Z ≤ z
  zhi : z ≤ 2*Z
  nlo : Z*Y^2000 ≤ n₀
  nhi : n₀ ≤ 75*Z*Y^2000
  div4 : 4 ∣ n₀
  blo : 24*R ≤ b
  bhi : b+1 ≤ 25*R
  same : ∀ x ∈ S, x.n = n₀
  stable : ∀ x ∈ S, SW.Stable b d x.row ∧ SW.Stable b d x.col
  avoid : ∀ x ∈ S, ∀ p : ℕ, p.Prime → R ≤ p → p ≤ 4*R → ¬p ∣ x.topL ∧ ¬p ∣ x.topR
  sep : ∀ ℓ : ℕ, 0 < ℓ → ∀ x ∈ S, ∀ y ∈ S, ∀ i j, edge ℓ x i = edge ℓ y j → x = y ∧ i = j
  lower : c*(Y:ℝ)^2000 ≤ (S.card:ℝ)*(log Y)^2
  upper : S.card ≤ Y^2001
  ne : S.Nonempty
  labels : ∀ i, (S.image (lab i)).card ≤ Y^626
  nonneg : ∀ i a, 0 ≤ μ i a
  total : ∀ i, ∑ a ∈ S.image (lab i), μ i a ≤ 1
  triple : ∀ (i : Fin 4) (a : Fin 4 → ℕ × ℕ),
    ((S.filter fun x => ∀ j ≠ i, lab j x = a j).card:ℝ) ≤
      C * S.card * ∏ j ∈ univ.erase i, μ j (a j)
  nearby : ∀ (i : Fin 4), i.val < 2 → ∀ t ∈ D, ∀ (a : Fin 4 → ℕ × ℕ),
    ((S.filter fun x => (∀ j ≠ i, lab j x = a j) ∧
      (lab i x).1 ∈ Grid.close D (ε*d) t).card:ℝ) ≤
      C * α^2 * S.card * ∏ j ∈ univ.erase i, μ j (a j)

end HD01.Ar
end
end
