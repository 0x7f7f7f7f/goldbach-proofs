import Conjectures.TriangleLogSaving.Hd03.Parameters
import Conjectures.TriangleLogSaving.Hd03.Arcs
import Conjectures.TriangleLogSaving.Hd03.Separation
import Conjectures.TriangleLogSaving.Hd03.Spectral
import Conjectures.TriangleLogSaving.Hd03.Geometry

-- GraphBudget
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

private theorem minor_of {x y p d z : ℝ} (hd : 0 < d) (hz : 0 < z) (he : d = z^2*y^300)
    (_hx : 0 ≤ x) (hy : 10000000000 ≤ y) (hp : 0 ≤ p) (hu : p ≤ 64*x^3) :
    p^2 * ((x^4/d)*(x^2*y^8)) ≤ (x^6/z)^2 := by
  have hy1 : 1 ≤ y := by linarith
  have h : 4096*y^8 ≤ y^300 := by
    refine (mul_le_mul_of_nonneg_right (by linarith : 4096 ≤ y) (by positivity : 0 ≤ y^8)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hy1 (by decide)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hu 2)
    (by positivity : 0 ≤ x^4/d * (x^2*y^8))).trans ?_
  apply (mul_le_mul_iff_of_pos_right hd).mp
  calc
    _ = x^12 * (4096*y^8) := by
      rw [mul_assoc, mul_right_comm (x^4/d),div_mul_cancel₀ _ hd.ne']
      ring
    _ ≤ x^12 * y^300 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [he, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hz 2).ne',← pow_mul]

private theorem minor_pow {x y p : ℝ} (n k : ℕ) (he : n = k*2+300)
    (hx : 0 ≤ x) (hy : 10000000000 ≤ y) (hp : 0 ≤ p) (hu : p ≤ 64*x^3) :
    p^2 * ((x^4/y^n)*(x^2*y^8)) ≤ (x^6/y^k)^2 := by
  have hy0 : 0 < y := by linarith
  exact minor_of (pow_pos hy0 n) (pow_pos hy0 k) (by rw [← pow_mul,← pow_add,he]) hx hy hp hu

theorem budget_minor {x y p : ℝ}
    (hx : 0 ≤ x) (hy : 10000000000 ≤ y) (hp : 0 ≤ p) (hu : p ≤ 64*x^3) :
    p^2 * ((x^4/y^2900)*(x^2*y^8)) ≤ (x^6/y^1300)^2 :=
  minor_pow 2900 1300 rfl hx hy hp hu

private theorem major_of {x y p s b m z : ℝ}
    (hz : 0 < z) (b0 : 0 < b) (m0 : 0 < m) (h : 98304*b^3*y^7*z ≤ m)
    (hx : 0 ≤ x) (hy : 10000000000 ≤ y) (_hp : 0 ≤ p) (hu : p ≤ 64*x^3)
    (hs : 0 ≤ s) (hs' : s ≤ y) :
    3*b^2*p*(s*((x^2*y^6)*(16*x*(32*b/m)))) ≤ x^6/z := by
  have hy0 : 0 < y := by linarith
  have hf : 3*b^2*p*(s*((x^2*y^6)*(16*x*(32*b/m)))) ≤
      3*b^2*(64*x^3)*(y*((x^2*y^6)*(16*x*(32*b/m)))) := by gcongr
  refine hf.trans ?_
  apply (le_div_iff₀ hz).mpr
  apply (mul_le_mul_iff_of_pos_right m0).mp
  calc
    _ = x^6*(98304*b^3*y^7*z) := by
      rw [mul_right_comm _ z,mul_assoc _ _ m, mul_assoc y, mul_assoc (x^2*y^6),mul_assoc (16*x),
        div_mul_cancel₀ _ m0.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private theorem major_pow {x y p s b m : ℝ} (i j k : ℕ) (he : i*3+7+k+1 ≤ j)
    (hx : 0 ≤ x) (hy : 10000000000 ≤ y) (hp : 0 ≤ p) (hu : p ≤ 64*x^3)
    (hs : 0 ≤ s) (hs' : s ≤ y) (hb : b = y^i) (hm : m = y^j) :
    3*b^2*p*(s*((x^2*y^6)*(16*x*(32*b/m)))) ≤ x^6/y^k := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  subst b m
  refine major_of (pow_pos hy0 k) (pow_pos hy0 i) (pow_pos hy0 j) ?_ hx hy hp hu hs hs'
  rw [← pow_mul, mul_assoc 98304, mul_assoc 98304,← pow_add,← pow_add]
  refine (mul_le_mul_of_nonneg_right (by linarith : 98304 ≤ y) (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hy1 he

theorem budget_major {x y p s b m : ℝ}
    (hx : 0 ≤ x) (hy : 10000000000 ≤ y) (hp : 0 ≤ p) (hu : p ≤ 64*x^3)
    (hs : 0 ≤ s) (hs' : s ≤ y) (hb : b = y^10000) (hm : m = y^100000) :
    3*b^2*p*(s*((x^2*y^6)*(16*x*(32*b/m)))) ≤ x^6/y^1300 :=
  major_pow 10000 100000 1300 (by decide) hx hy hp hu hs hs' hb hm

end HD03.Graph
end
end

-- GraphMajor
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

namespace Blocks
variable (b : Blocks Y X Z B M s e c)

open Arc
variable [Fact P.Prime]

theorem major_one (hp : 32*X^3 ≤ P) (hm : 0 < M)
    {i : ZMod P} (hi : Major B i) (j : Fin s) (p : ℕ) (h : p ∈ b.primes j) :
    ‖∑ a ∈ (b.aux j).S, (b.delta (p,a):ℂ)*wave i (val (p,a))‖ ≤
      16*(X:ℝ)*(32*B/M) := by
  obtain ⟨k,hk,hb,t,ht,hi⟩ := hi
  let : NeZero k := ⟨by omega⟩
  have hD : 0 ≤ b.D j := zero_le_one.trans (b.bot j)
  have hsc : (p:ℝ)*b.D j ≤ P := by
    have hh := (b.bounds _ p h).2.2.2.2.2.2
    have h1 : 32*(X:ℝ)^3 ≤ (P:ℝ) := by exact_mod_cast hp
    linarith [show (0:ℝ) ≤ (X:ℝ)^3 by positivity]
  have hh := (b.aux j).match_small k hb (fun a => wave i (p*a)) (32*(B:ℝ)/M)
    (by positivity) (local_match hk ht hi hm hD hsc (b.aux j).S)
  have he (a : ℕ) : b.delta (p,a) =
      if (b.aux j).h a = 1 then (b.aux j).w a else -(b.aux j).w a := by
    rw [delta,sign,b.tag_eq h,b.wt_eq h]
    split <;> simp
  simp only [he,val]
  exact hh

theorem global_major (hp : 32*X^3 ≤ P) (hm : 0 < M)
    {i : ZMod P} (hi : Major B i) :
    ‖amp b.points val b.delta i‖ ≤
      (s:ℝ) * (((X:ℝ)^2*Y^6)*(16*X*(32*B/M))) := by
  have hn (j) : ((b.primes j).card:ℝ) ≤ (X:ℝ)^2*Y^6 := by
    have ht : b.primes j ⊆ Icc 1 (X^2*Y^6) :=
      fun p h => mem_Icc.mpr ⟨(b.bounds _ p h).1.pos,(b.bounds _ p h).2.2.2.2.1⟩
    have h := card_le_card ht
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact_mod_cast h
  rw [amp,b.total]
  refine (norm_sum_le _ _).trans ?_
  have he : (s:ℝ) = ((univ : Finset (Fin s)).card:ℝ) := by simp
  rw [he,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j _ => (norm_sum_le _ _).trans ?_
  have h1 := sum_le_sum (s:=b.primes j) (fun p h => b.major_one hp hm hi j p h)
  rw [sum_const,nsmul_eq_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (hn _) (by positivity))

end Blocks

end HD03.Graph
end
end

-- GraphFibre
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

namespace Blocks
variable (b : Blocks Y X Z B M s e c)

open Arc
variable [Fact P.Prime]

def coeff (j : Fin s) (a : ℕ) :=
  if (b.aux j).h a = 1 then (b.aux j).w a else -(b.aux j).w a

theorem coeff_bound (j : Fin s) (a : ℕ) (ha : a ∈ (b.aux j).S) :
    |b.coeff j a| ≤ 1 := by
  have ⟨h0,h1⟩ := (b.aux j).bound a ha
  unfold coeff
  split <;> simpa [abs_of_nonneg h0] using h1

theorem coeff_size (j : Fin s) (a : ℕ) (ha : a ∈ (b.aux j).S) :
    1 ≤ a ∧ a ≤ 4*X ∧ (b.aux j).h a ∣ a := by
  obtain ⟨hl,hu⟩ := (b.aux j).rangeA a ha
  have h1 := (b.bot _).trans hl
  have h2 := hu.trans (mul_le_mul_of_nonneg_left (b.top _) (by norm_num))
  refine ⟨by exact_mod_cast h1,by exact_mod_cast h2,?_⟩
  rcases (b.aux j).shape a ha with h|⟨_,_,u,he,_⟩
  · rw [h.1]; exact one_dvd _
  · exact ⟨u,he⟩

theorem member {α ν : Type} {S : Finset α} {k : α → ν} {z : α} {j : ν} :
    z ∈ fibre S k j ↔ z ∈ S ∧ k z = j := mem_filter

theorem fibre_eq {i : ZMod P} {p : ℕ} {j : Fin s} (hp : p ∈ b.primes j) (h : ℕ) :
    amp (fibre b.points (code b.tag) (p,h)) val b.delta i =
      amp (part (b.aux j).S (b.aux j).h h) (p*·) (b.coeff j) i := by
  unfold amp
  symm
  refine sum_bij' (fun a _ => (p,a)) (fun x _ => x.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha',he⟩ := mem_filter.mp ha
    exact member.mpr ⟨b.mem_of hp ha',Prod.ext rfl ((b.tag_eq hp a).trans he)⟩
  · rintro ⟨r,a⟩ hx
    obtain ⟨hr,he⟩ := member.mp hx
    obtain ⟨rfl,he'⟩ := Prod.mk.inj he
    have hh := (b.mem hr).2
    change a ∈ (b.aux (b.choose r)).S at hh
    rw [b.idx hp] at hh
    exact mem_filter.mpr ⟨hh,(b.tag_eq hp a).symm.trans he'⟩
  · exact fun _ _ => rfl
  · exact fun x hx => Prod.ext (Prod.mk.inj (member.mp hx).2).1.symm rfl
  · intro a _
    simp only [delta,sign,b.wt_eq hp,b.tag_eq hp,coeff,val]
    split <;> simp

theorem empty_fibre (p h : ℕ) (hp : p ∉ univ.biUnion b.primes) :
    fibre b.points (code b.tag) (p,h) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨ha,he⟩ := member.mp hx
  apply hp
  have he' : x.1 = p := (Prod.mk.inj he).1
  rw [← he']
  exact mem_biUnion.mpr ⟨_,mem_univ _,(b.mem ha).1⟩

end Blocks

end HD03.Graph
end
end

-- GraphMinor
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

namespace Blocks
variable (b : Blocks Y X Z B M s e c)

open Arc
variable [Fact P.Prime]

omit [Fact P.Prime] in
theorem coded (a : Size Y X Z B M s P) (x) (h : x ∈ b.points) :
    code b.tag x ∈ keys X Y Z := by
  have hh := b.details h
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨hh.1.pos,hh.2.2.2.2.1⟩,
    (b.tag_rule a.zbig (by have := a.y; omega) h).1⟩

theorem in_primes : univ.biUnion b.primes ⊆ Icc 1 (X^2*Y^6) := by
  intro p hp
  obtain ⟨j,_,h⟩ := mem_biUnion.mp hp
  exact mem_Icc.mpr ⟨(b.bounds _ p h).1.pos,(b.bounds _ p h).2.2.2.2.1⟩

theorem block_energy (i : ZMod P) (j : Fin s) :
    (∑ p ∈ b.primes j, ∑ h ∈ Icc 1 Z,
      (h:ℝ)*‖amp (fibre b.points (code b.tag) (p,h)) val b.delta i‖^2) ≤
    ∑ h ∈ Icc 1 Z, (h:ℝ)*∑ p ∈ range (X^2*Y^6+1),
      ‖amp (part (b.aux j).S (b.aux j).h h) (p*·) (b.coeff j) i‖^2 := by
  have hs : b.primes j ⊆ range (X^2*Y^6+1) :=
    fun p hp => mem_range.mpr (Nat.lt_succ_of_le (b.bounds _ p hp).2.2.2.2.1)
  rw [sum_comm]
  refine sum_le_sum fun h _ => ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  exact le_of_eq (sum_congr rfl fun p hp => by rw [b.fibre_eq hp])

private theorem trim {x y a : ℝ} {n m : ℕ} (hy : 0 < y)
    (h : a*y^(n+m) ≤ x*y^m) : a ≤ x/y^n := by
  apply (le_div_iff₀ (pow_pos hy n)).mpr
  rw [pow_add,← mul_assoc] at h
  exact le_of_mul_le_mul_right h (pow_pos hy m)

theorem global_minor (a : Size Y X Z B M s P) {i : ZMod P} (hi : ¬ Major B i) :
    (∑ k ∈ keys X Y Z, size k*‖amp (fibre b.points (code b.tag) k) val b.delta i‖^2)
      ≤ (X:ℝ)^4/(Y:ℝ)^2900 := by
  have hy := a.y
  have hx := a.x
  have hy' : 1 ≤ Y := by omega
  have hy0 : (1:ℝ) ≤ Y := by exact_mod_cast hy'
  have hr : 0 < Y^3000 := by positivity
  have hl : X^2*Y^6+1 ≤ 2*X^2*Y^6 := by
    have h0 : 1 ≤ X^2*Y^6 := Nat.succ_le_of_lt (by positivity)
    rw [mul_assoc]
    omega
  have disj : (↑(univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint b.primes :=
    fun j _ k _ h => b.disj j k h
  rw [keys,sum_product,← sum_subset b.in_primes (by
    intro p _ hp
    exact sum_eq_zero (fun h _ => by rw [b.empty_fibre p h hp]; simp [amp])),
    sum_biUnion disj]
  have bound (j) :
      (∑ p ∈ b.primes j, ∑ h ∈ Icc 1 Z,
        size (p,h)*‖amp (fibre b.points (code b.tag) (p,h)) val b.delta i‖^2)*
          ((Y:ℝ)^3000) ≤ (X:ℝ)^4 * (Y:ℝ)^10 := by
    have h := minor (by omega : 0 < X) (by omega : 100 ≤ Y) hr a.r a.zr a.rb
      a.lower a.upper hi hl a.div (b.coeff_size j) (b.coeff_bound j)
    rw [Nat.cast_pow] at h
    exact (mul_le_mul_of_nonneg_right (b.block_energy i j) (by positivity)).trans h
  have full := sum_le_sum (s:=univ) (fun j _ => bound j)
  rw [← sum_mul,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at full
  have hypos := zero_lt_one.trans_le hy0
  refine trim (m:=100) hypos ?_
  refine full.trans ?_
  have su : (s:ℝ) ≤ Y := by exact_mod_cast a.shigh
  have hs : (s:ℝ)*(Y:ℝ)^10 ≤ (Y:ℝ)^100 :=
    (mul_le_mul_of_nonneg_right su (by positivity)).trans
      ((pow_succ' (Y:ℝ) 10).ge.trans (pow_le_pow_right₀ hy0 (by decide)))
  calc
    _ = (X:ℝ)^4 * ((s:ℝ)*Y^10) := by ring
    _ ≤ (X:ℝ)^4 * (Y:ℝ)^100 := mul_le_mul_of_nonneg_left hs (by positivity)


end Blocks

end HD03.Graph
end
end

-- GraphMix
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

namespace Blocks
variable (b : Blocks Y X Z B M s e c)

open Arc
variable [Fact P.Prime]

private theorem frac_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n m : ℕ) :
    0 ≤ x^n/y^m := by positivity

theorem mix {f : ℕ} (d : Blocks Y X Z B M s f c)
    (a : Size Y X Z B M s P) (v : ℕ → ℕ × ℕ → ℝ) (hv : ∀ n k, |v n k| ≤ 1) :
    |trilinear b.points d.points (centers X) val val b.delta d.delta (code b.tag) v| ≤
      2*((X:ℝ)^6/(Y:ℝ)^1300) := by
  have hx := a.x
  have hl := a.lower
  have hx' : 0 < X^3 := by positivity
  have hy : (10000000000:ℝ) ≤ Y := by exact_mod_cast a.y
  have hu : (P:ℝ) ≤ 64*(X:ℝ)^3 := by exact_mod_cast a.upper
  have hb : (B:ℝ) = (Y:ℝ)^10000 := by rw [a.b,Nat.cast_pow]
  have hm : (M:ℝ) = (Y:ℝ)^100000 := by rw [a.m,Nat.cast_pow]
  have hs : (s:ℝ) ≤ Y := by exact_mod_cast a.shigh
  have hmi := budget_minor (Nat.cast_nonneg X) hy (Nat.cast_nonneg P) hu
  have hma := budget_major (Nat.cast_nonneg X) hy (Nat.cast_nonneg P) hu
    (Nat.cast_nonneg s) hs hb hm
  refine mixing (P:=P) (b:=val) (d:=val) (k:=code b.tag) (h:=size) (V:=keys X Y Z)
    (w:=b.delta) (g:=d.delta) (v:=v) a.blow a.bsmall (C:=(s:ℝ) * (((X:ℝ)^2*Y^6)*(16*X*(32*B/M))))
    (by positivity) (frac_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg Y) 4 2900)
    (frac_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg Y) 6 1300)
    hmi hma key_pos (key_sum a) (fun _ => b.signed) ((b.count hx).trans (by omega))
    (fun _ => d.signed) (d.inj hx) ?_ ?_ ?_ (b.coded a) (fun n _ k _ => hv n k)
    (fun _ => b.global_minor a) (fun _ => d.global_major hl a.mlow)
  · intro y h
    have := (d.scale h).2
    omega
  · intro x h y h'
    have := (b.scale h).2
    have := (d.scale h').2
    omega
  · intro n hn
    have := (mem_Icc.mp (mem_filter.mp hn).1).2
    omega

end Blocks

end HD03.Graph
end
end
