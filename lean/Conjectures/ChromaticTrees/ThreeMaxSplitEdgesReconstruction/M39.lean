import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M36
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M37
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M38
import Mathlib.RingTheory.PowerSeries.WellKnown

noncomputable section

-- === StanleyM3.Shared.Upper ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S] {A' : RTree → S[X]} {f : RTree → S}

theorem board_cons (A f : RTree → S) (x : RTree) (l : Multiset RTree) (j r : ℕ) :
    ((board A f (x ::ₘ l)).coeff j).coeff r =
      A x * ((board A f l).coeff j).coeff r +
      (if 1 ≤ r then ((board A f l).coeff j).coeff (r-1) else 0) +
      (if 1 ≤ j then f x * ((board A f l).coeff (j-1)).coeff r else 0) := by
  rw [board,lin_cons,add_mul,coeff_add,coeff_C_mul,add_mul,mul_assoc,coeff_add,coeff_add,
    coeff_C_mul]
  cases j <;> cases r <;> simp [coeff_X_mul,board]

theorem board_high (ha : ∀ x ∈ l, (A' x).natDegree ≤ a)
    (hi : l.card*a < i+(j+r)*a) :
    (((board A' (C ∘ f) l).coeff j).coeff r).coeff i = 0 := by
  induction l using Multiset.induction_on generalizing i j r with
  | empty =>
    cases j <;> cases r <;> cases i <;> simp_all [board,lin,coeff_one]
  | cons x l ih =>
    rw [Multiset.card_cons,Nat.succ_mul] at hi
    have h₁ {i j r : ℕ} := ih (i:=i) (j:=j) (r:=r) (fun y hy => ha y (by simp [hy]))
    rw [board_cons,coeff_add,coeff_add]
    have hz : (A' x*((board A' (C ∘ f) l).coeff j).coeff r).coeff i = 0 := by
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨d,e⟩ he
      have h := Finset.mem_antidiagonal.mp he
      change d+e=i at h
      by_cases h' : a < d
      · rw [coeff_eq_zero_of_natDegree_lt ((ha x (by simp)).trans_lt h'),zero_mul]
      rw [h₁ (i:=e) (j:=j) (r:=r) (by omega),mul_zero]
    rw [hz,zero_add]
    have h₂ : (if 1 ≤ r then ((board A' (C ∘ f) l).coeff j).coeff (r-1) else 0).coeff i = 0 := by
      split
      · next h =>
          apply h₁
          rw [show j+r=j+(r-1)+1 by omega,Nat.succ_mul] at hi
          omega
      exact coeff_zero _
    rw [h₂,zero_add]
    split
    · next h =>
        rw [Function.comp_apply,coeff_C_mul]
        rw [show j+r=j-1+r+1 by omega,Nat.succ_mul] at hi
        rw [h₁ (i:=i) (j:=j-1) (r:=r) (by omega),mul_zero]
    exact coeff_zero _

theorem atom_degree (φ : Z →+* S) (x : RTree) : (atom φ x).natDegree ≤ x.order :=
  Polynomial.natDegree_map_le.trans (degree_Qz x)

theorem grid_high (φ : Z →+* S) (g : Data a m s k l h u) (hi : m*a < i+(j+r)*a) :
    (((grid φ g.beta l h).coeff i).coeff j).coeff r = 0 := by
  rw [grid_entry,coeff_sub,coeff_sub,coeff_sub,
    board_high (fun y hy => (atom_degree φ y).trans_eq (g.left y hy)) (by rwa [g.lenL]),
    board_high (fun y hy => (atom_degree φ y).trans_eq (g.right y hy)) (by rwa [g.lenR]),
    sub_self]

end StanleyM3.Shared
end

-- === StanleyM3.Shared.TwoMarks ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Direction Op Low label)
open StanleyM3.Path
open scoped Classical

theorem Loss.minus {D D' : Op} (h : Loss d D) (h' : Loss d D') : Loss d (D-D') := by
  intro n F hn
  rw [LinearMap.sub_apply]
  simpa only [sub_zero] using (h hn).sub (h' hn)

theorem loss_atom (ha : Agree i A 0) (hi : j ≤ d+i) : Loss d (A • Pairing.part j) := by
  intro n F hn
  rw [LinearMap.smul_apply,smul_eq_mul,Pairing.part_apply]
  have h := hn.pd j
  rw [map_zero] at h
  exact (ha.vanish_mul h).mono (by omega)

theorem low_slope (hx : x.order = a) (hi : i ≤ j) :
    Low j (slope (a-i) x) :=
  Pairing.low_degree ((slope_bound hx _).trans (by omega))

theorem short_slope (hx : x.order = a) (hh : 2*k < a)
    (hw : ∀ d, d ≤ k → Present x d → d ≤ b) :
    Agree (k-b) (slope (a-k) x) 0 := by
  rw [slope,← E_eq hx,marked_lower x (by omega)]
  refine Agree.vanish_add (fun i hi => (upper_low x (by omega : i < k)).trans
    (by simp [layer])) (agree_sum_zero fun i hi => ?_)
  rw [Path.piece]
  split
  · next h =>
      have hh := hw i (Finset.mem_Icc.mp hi).2 h
      apply Agree.vanish_right
      intro r hr
      exact (upper_low _ (by omega : r < k-i)).trans (by simp [layer])
  exact Agree.refl _ _

namespace Data
variable (g : Data a m s k l h u)
include g

theorem prior_window (hi : i < k) (hp : Present g.base i)
    (hh : Agree b (slope (a-k) g.base) 0) (he : i+b ≤ k) : Window g (k-(i+b)) := by
  have h₁ := g.short
  have h₂ := g.left _ g.mem
  let A := slope (a-i) g.base
  let B := slope (a-k) g.base
  let D : Op := A • Pairing.part (a-k)-B • Pairing.part (a-i)
  let w := g.stage le_rfl g.short g.upper
  refine ⟨k,Pairing.price a k 0,D,A,a-(i+b),?_,by omega,?_,by omega,?_,?_⟩
  · exact ((w.free le_rfl (.inr rfl)).scale (low_slope h₂ hi.le)).sub
      ((w.free hi.le (.inr rfl)).scale (low_slope h₂ le_rfl))
  · exact (loss_atom (A:=A) (i:=0) (fun _ hz => by omega) (by omega)).minus
      (loss_atom hh (by omega))
  · rw [show A = _ from rfl,Pairing.slope_at_zero h₂ (by omega),Pairing.bit,ite_eq_left hp]
    simp [Pairing.scalar]
  intro y hy
  have hx : g.base ∈ l+h := by simp [g.mem]
  have h₃ : slope (a-i) y = A := g.failure.before.marks i (by omega) y hy _ hx
  have h₄ := Pairing.slope_difference g.toPair g.failure g.common hx hy
  rw [show D = _ from rfl,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul]
  change A*slope (a-k) y-B*slope (a-i) y = _
  rw [h₃,← h₄,mul_sub,mul_comm B]

theorem window : Window g k := by
  simpa using g.prior_window (i:=0) (b:=0) g.positive (present_zero _)
    (fun _ hz => by omega) (by omega)

theorem missing (hn : ¬ Present g.base k) : Window g 0 := by
  let T := (Finset.range k).filter (Present g.base)
  have he : T.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr g.positive,present_zero _⟩⟩
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp (T.max'_mem he)
  have hlt := Finset.mem_range.mp hi
  have hh : ∀ d, d ≤ k → Present g.base d → d ≤ T.max' he := by
    intro d hd hd'
    exact T.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (hd.lt_of_ne (fun e => hn (e ▸ hd'))),hd'⟩)
  have hw := g.prior_window hlt hp (short_slope (g.left _ g.mem) g.short hh) (by omega)
  rwa [show k-(T.max' he+(k-T.max' he))=0 by omega] at hw

end Data

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Fibers ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {S : Type} {f : RTree → S} {T : Finset S} {b₀ : S}

def group (f : RTree → S) (l : Multiset RTree) (b : S) : Multiset RTree :=
  l.filter (fun y => f y = b)

def nodes (f : RTree → S) (l : Multiset RTree) := (l.map f).toFinset

theorem group_card (f : RTree → S) (l : Multiset RTree) (b : S) :
    (group f l b).card = (l.map f).count b := by
  rw [Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  congr 1
  apply filter_eq
  intro _ _;exact eq_comm

theorem group_mem {b : S} : x ∈ group f l b ↔ x ∈ l ∧ f x=b :=
  Multiset.mem_filter

theorem nodes_mem {b : S} : b ∈ nodes f l ↔ ∃ x ∈ l, f x=b :=
  Multiset.mem_toFinset.trans Multiset.mem_map

theorem group_pos {b : S} (hb : b ∈ nodes f l) : 0 < (group f l b).card := by
  rw [group_card]
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hb)

theorem collect (hf : ∀ x ∈ l, f x ∈ T) :
    ∑ b ∈ T, group f l b = l := by
  induction l using Multiset.induction_on with
  | empty => simp [group]
  | cons x l ih =>
    have he (b) : group f (x ::ₘ l) b = (if b=f x then {x} else 0) + group f l b := by
      simp [group,Multiset.filter_cons,eq_comm]
    rw [Finset.sum_congr rfl (fun b _ => he b),Finset.sum_add_distrib,Finset.sum_ite_eq',
      ite_eq_left (hf x (by simp)),ih (fun y hy => hf y (by simp [hy]))]
    simp

theorem size_sum (f : RTree → S) (l : Multiset RTree) :
    ∑ b ∈ nodes f l, (group f l b).card = l.card := by
  have hv : ∀ x ∈ l, f x ∈ nodes f l := fun x hx => nodes_mem.mpr ⟨_,hx,rfl⟩
  simpa using congrArg Multiset.card (collect hv)

variable [CommRing S]

def bundle (A : RTree → S[X]) (l : Multiset RTree) : S[X][X] :=
  (l.map fun x => (A x).map C + C (X-1)).prod

def line (b : S) : S[X][X] := 1 + C X + X*C (C b)
def along (b : S) : S[X] →+* S[X][X] := eval₂RingHom (C.comp C) (line b)

theorem along_X (b : S) : along b X = line b := eval₂_X _ _

theorem along_C (b t : S) : along b (C t) = C (C t) :=
  eval₂_C _ _

theorem map_bundle (A : RTree → S[X]) (he : ∀ x ∈ l, f x=b₀) :
    (bundle A l).map (along b₀) = sheet A f l := by
  rw [bundle,Polynomial.map_multiset_prod,Multiset.map_map,sheet]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro x hx
  change ((A x).map C + C (X-1)).map (along b₀) = _
  rw [Polynomial.map_add,Polynomial.map_map,Polynomial.map_C,
    map_sub,along_X,map_one,show (along b₀).comp C = C.comp C from RingHom.ext (along_C b₀),
    he x hx,line,add_sub_assoc,add_comm (1:_)]
  simp [map_add]

theorem sheet_sum (A : RTree → S[X]) (f : RTree → S) (T : Finset S) (g : S → Multiset RTree) :
    sheet A f (∑ b ∈ T, g b) = ∏ b ∈ T, sheet A f (g b) := by
  induction T using Finset.induction_on with
  | empty => simp [sheet]
  | @insert b T hb ih =>
    rw [Finset.sum_insert hb,Finset.prod_insert hb,← ih]
    simp [sheet]

theorem sheet_groups (A : RTree → S[X]) (hf : ∀ x ∈ l, f x ∈ T) :
    sheet A f l = ∏ b ∈ T, (bundle A (group f l b)).map (along b) := by
  conv_lhs => rw [← collect hf]
  rw [sheet_sum]
  exact Finset.prod_congr rfl fun b _ => (map_bundle _ fun _ hx => (group_mem.mp hx).2).symm

end StanleyM3.Shared
end

-- === StanleyM3.Shared.ProductTerm ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {S : Type} [CommRing S] {ι : Type} {T : Finset ι}

theorem mul_front {P Q : S[X]} (hh : X^n ∣ P) :
    (P*Q).coeff n = P.coeff n * Q.coeff 0 :=
  coeff_edge (X_pow_dvd_iff.mp hh)

theorem at_zero_prod (T : Finset ι) (f : ι → S[X]) :
    (∏ b ∈ T, f b).coeff 0 = ∏ b ∈ T, (f b).coeff 0 := by
  simp only [← constantCoeff_apply,map_prod]

theorem prod_front {P Q : ι → S[X]} {B : ι → S}
    (hp : ∀ b ∈ T, (P b).coeff 0 = B b) (hq : ∀ b ∈ T, (Q b).coeff 0 = B b)
    (h : ∀ b ∈ T, X^n ∣ P b-Q b) :
    X^n ∣ (∏ b ∈ T, P b)-(∏ b ∈ T, Q b) ∧
    ((∏ b ∈ T, P b)-(∏ b ∈ T, Q b)).coeff n =
      ∑ b ∈ T, (P b-Q b).coeff n * ∏ c ∈ T.erase b, B c := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert b T hb ih =>
    have hh := h b (by simp)
    have hp' := fun c (hc : c ∈ T) => hp c (by simp [hc])
    obtain ⟨hd,he⟩ := ih hp' (fun c hc => hq c (by simp [hc])) (fun c hc => h c (by simp [hc]))
    rw [Finset.prod_insert hb,Finset.prod_insert hb,show P b * (∏ b ∈ T, P b) - Q b * (∏ b ∈ T, Q b)
      = (P b-Q b)*(∏ b ∈ T, P b)+((∏ b ∈ T, P b)-(∏ b ∈ T, Q b))*Q b by ring]
    refine ⟨dvd_add (dvd_mul_of_dvd_left hh _) (dvd_mul_of_dvd_left hd _),?_⟩
    rw [coeff_add,mul_front hh,mul_front hd,he,hq b (by simp),
      at_zero_prod,Finset.prod_congr rfl hp',Finset.sum_insert hb,Finset.erase_insert hb,
      Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hn := ne_of_mem_of_not_mem hi hb
    rw [Finset.erase_insert_of_ne hn.symm,Finset.prod_insert
      (show b ∉ T.erase i from fun h => hb (Finset.mem_of_mem_erase h))]
    ring

theorem bundle_zero (φ : Z →+* S) (l : Multiset RTree) :
    (bundle (atom φ) l).coeff 0 = X^l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [bundle]
  | cons x l ih =>
    rw [Multiset.card_cons,pow_succ',← ih]
    unfold bundle
    rw [Multiset.map_cons,Multiset.prod_cons,mul_front (n:=0) (by simp),
      coeff_add,coeff_map,atom_unit,map_one,coeff_C_zero]
    ring

open Polynomial.Bivariate

theorem bundle_lin (A : RTree → S[X]) (l : Multiset RTree) :
    bundle A l = swap (lin (fun x => A x-1) (fun _ => 1) l) := by
  rw [bundle,lin,map_multiset_prod,Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_)
  simp only [Function.comp_def,map_one,mul_one,map_add,swap_C,swap_Y,
    map_sub]
  ring

theorem bundle_small (A : RTree → S[X]) (he : l.card = h.card) (n : ℕ) (hi : l.card ≤ i) :
    ((bundle A l-bundle A h).coeff n).coeff i = 0 := by
  rw [bundle_lin,bundle_lin,coeff_sub,coeff_sub,swap_entry,swap_entry]
  rcases hi.eq_or_lt with hi|hi
  · rw [← hi,lin_one,he,lin_one,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt ((lin_card ..).trans_lt hi),
    coeff_eq_zero_of_natDegree_lt ((lin_card ..).trans_lt (he.symm.trans_lt hi)),
    sub_self]

end StanleyM3.Shared
end

-- === StanleyM3.Shared.FirstBundle ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

theorem lin_at_base (A : RTree → K[X]) (x : RTree) (l : Multiset RTree) :
    (lin (fun y => A y-1) (fun _ => 1) l).eval (1-A x) =
      (l.map fun y => A y-A x).prod := by
  rw [lin_eval]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun y _ => ?_)
  ring

theorem bundle_test (A : RTree → K[X]) (hx : x ∈ l)
    (hd : X^n ∣ bundle A l - bundle A h) :
    X^n ∣ (h.map fun y => A y-A x).prod := by
  rw [bundle_lin,bundle_lin] at hd
  have he : X^n ∣ ((lin (fun y => A y-1) (fun _ => 1) l -
      lin (fun y => A y-1) (fun _ => 1) h).eval (1-A x)) := by
    apply dvd_eval
    intro j
    apply X_pow_dvd_iff.mpr
    intro i hi
    have e := congrArg (fun P : K[X] => P.coeff j) (X_pow_dvd_iff.mp hd i hi)
    simp only [coeff_sub,swap_entry,coeff_zero] at e
    rwa [coeff_sub,coeff_sub]
  rw [eval_sub,lin_at_base,lin_at_base,Multiset.prod_eq_zero
    (Multiset.mem_map.mpr ⟨x,hx,sub_self _⟩),zero_sub] at he
  exact dvd_neg.mp he

namespace Data
variable (g : Data a m s k l h u) (φ : Z →+* K)

def colors := nodes (φ ∘ g.beta) l
def partL := group (φ ∘ g.beta) l
def partR := group (φ ∘ g.beta) h
def count (b : K) := (g.partL φ b).card
def change (b : K) := bundle (atom φ) (g.partL φ b) - bundle (atom φ) (g.partR φ b)
def row (n : ℕ) (b : K) := (g.change φ b).coeff n

theorem map_eq : l.map (φ ∘ g.beta) = h.map (φ ∘ g.beta) := by
  rw [← Multiset.map_map,g.matched,Multiset.map_map]

theorem color_left (hx : x ∈ l) : φ (g.beta x) ∈ g.colors φ := nodes_mem.mpr ⟨_,hx,rfl⟩

theorem color_right (hx : x ∈ h) : φ (g.beta x) ∈ g.colors φ := by
  unfold colors nodes
  rw [g.map_eq]
  exact Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hx)

theorem size_eq (b : K) : (g.partL φ b).card = (g.partR φ b).card := by
  rw [partL,partR,group_card,group_card,g.map_eq]

theorem count_total : ∑ b ∈ g.colors φ, g.count φ b = m :=
  (size_sum _ _).trans g.lenL

theorem count_pos {b : K} (hb : b ∈ g.colors φ) : 0 < g.count φ b := group_pos hb

theorem row_small (b : K) (hi : g.count φ b ≤ i) : (g.row φ n b).coeff i = 0 :=
  bundle_small _ (g.size_eq φ b) n hi

end Data

structure First (g : Data a m s k l h u) (φ : Z →+* K) (n : ℕ) : Prop where
  low : ∀ b ∈ g.colors φ, X^n ∣ g.change φ b
  nonzero : ∃ b ∈ g.colors φ, g.row φ n b ≠ 0

theorem Collision.first (p : Collision g φ z) : ∃ n, First g φ n := by
  have hh : ∃ n, ∃ b ∈ g.colors φ, g.row φ n b ≠ 0 := by
    by_contra! hv
    let b := φ (g.beta g.base)
    have hb := g.color_left φ g.mem
    have hz : g.change φ b = 0 := by
      ext i : 2
      rw [coeff_zero];exact hv i b hb
    have hl : g.base ∈ g.partL φ b := group_mem.mpr ⟨g.mem,rfl⟩
    have he (n : ℕ) : X^n ∣ ((g.partR φ b).map fun y => atom φ y - atom φ g.base).prod :=
      bundle_test _ hl (by change _ ∣ g.change φ b;rw [hz];exact dvd_zero _)
    have h₀ : ((g.partR φ b).map fun y => atom φ y - atom φ g.base).prod = 0 := by
      ext i : 2
      rw [coeff_zero];exact X_pow_dvd_iff.mp (he (i+1)) i (by omega)
    obtain ⟨y,hy,hy'⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h₀)
    exact p.separate g g.mem (group_mem.mp hy).1 (by rw [← sub_eq_zero.mp hy',sub_self];exact dvd_zero _)
  refine ⟨Nat.find hh,fun b hb => X_pow_dvd_iff.mpr (fun i hi => ?_),Nat.find_spec hh⟩
  by_contra hn
  exact Nat.find_min hh hi ⟨b,hb,hn⟩

end StanleyM3.Shared
end

-- === StanleyM3.Shared.LayerFormula ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

theorem First.product (w : First g φ n) :
    X^n ∣ grid φ g.beta l h ∧
    (grid φ g.beta l h).coeff n =
    ∑ b ∈ g.colors φ, along b (g.row φ n b) *
      ∏ c ∈ (g.colors φ).erase b, line c ^ g.count φ c := by
  let A := atom φ
  let P := fun b => (bundle A (g.partL φ b)).map (along b)
  let Q := fun b => (bundle A (g.partR φ b)).map (along b)
  let B := fun b => line b ^ g.count φ b
  have hp (b) (_ : b ∈ g.colors φ) : (P b).coeff 0 = B b := by
    rw [show P b = _ from rfl,coeff_map,bundle_zero,map_pow,along_X];rfl
  have hq (b) (_ : b ∈ g.colors φ) : (Q b).coeff 0 = B b := by
    rw [show Q b = _ from rfl,coeff_map,bundle_zero,← g.size_eq,map_pow,along_X];rfl
  have he (b) : P b-Q b = (g.change φ b).map (along b) := (Polynomial.map_sub ..).symm
  have hv (b) (hb : b ∈ g.colors φ) : X^n ∣ P b-Q b := by
    rw [he]
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_map,X_pow_dvd_iff.mp (w.low b hb) i hi,map_zero]
  have h₁ : sheet A (φ ∘ g.beta) l = ∏ b ∈ g.colors φ, P b :=
    sheet_groups _ (fun _ hx => g.color_left φ hx)
  have h₂ : sheet A (φ ∘ g.beta) h = ∏ b ∈ g.colors φ, Q b :=
    sheet_groups _ (fun _ hx => g.color_right φ hx)
  unfold grid
  rw [h₁,h₂]
  obtain ⟨hs,ht⟩ := prod_front hp hq hv
  refine ⟨hs,ht.trans (Finset.sum_congr rfl fun b _ => ?_)⟩
  rw [he,coeff_map];rfl

theorem Collision.few (w : Collision g φ z) : (g.colors φ).card < m := by
  have hne : ¬ (l.map (φ ∘ g.beta)).Nodup := by
    obtain ⟨x,hx,y,hy,hn,he⟩ := w.repeat_label
    exact fun h => hn (Multiset.inj_on_of_nodup_map h _ hx _ hy he)
  have hm := Multiset.toFinset_card_le (m:=l.map (φ ∘ g.beta))
  unfold Data.colors nodes
  refine lt_of_lt_of_eq ?_ ((Multiset.card_map (φ ∘ g.beta) l).trans g.lenL)
  exact lt_of_le_of_ne hm (fun e => hne (Multiset.toFinset_card_eq_card_iff_nodup.mp e))

theorem Collision.many (w : Collision g φ z) : 2 ≤ (g.colors φ).card := by
  by_contra! hn
  have h := Finset.card_le_one.mp (show (g.colors φ).card ≤ 1 by omega)
  exact w.varies (fun x hx y hy => h _ (g.color_left φ hx) _ (g.color_left φ hy))

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Dilation ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S]

/-- Change (x,W) to (U-1,UW), with U the outer variable. -/
def liftBase : S[X] →+* S[X][X] :=
  (mapRingHom C).comp (taylorAlgHom (-1)).toRingHom

def dilate : S[X][X] →+* S[X][X] := eval₂RingHom liftBase (C X*X)

theorem dilate_C (A : S[X]) : dilate (C A) = (taylor (-1) A).map C := eval₂_C _ _

theorem dilate_X : dilate (X : S[X][X]) = C X*X := eval₂_X _ _

theorem dilate_entry (F : S[X][X]) (i j : ℕ) :
    ((dilate F).coeff i).coeff j =
      (taylor (-1) (F.coeff j)*X^j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [map_add,coeff_add,coeff_add,hp,hq,coeff_add,map_add,add_mul,coeff_add]
  | monomial n A =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,dilate_C,map_pow,dilate_X,mul_pow,
      ← map_pow,← mul_assoc,coeff_mul_X_pow',coeff_C_mul_X_pow]
    split
    · next h =>
      rw [coeff_mul_C,coeff_map,coeff_C_mul_X_pow]
      split <;> simp_all [coeff_mul_X_pow']
    next h =>
      rw [coeff_zero]
      split <;> simp_all [coeff_mul_X_pow']

def factor (b : S) : S[X] := 1+X*C b

theorem dilate_line (b : S) : dilate (line b) = C (factor b)*X := by
  rw [line,map_add,map_add,map_one,dilate_C,taylor_X,Polynomial.map_add,Polynomial.map_X,
    Polynomial.map_C,map_mul,dilate_X,dilate_C,taylor_C,Polynomial.map_C,factor,map_add,
    map_one,map_mul,map_neg,map_one,map_neg,map_one]
  ring

theorem dilate_along (b : S) (P : S[X]) (i : ℕ) :
    (dilate (along b P)).coeff i = C (P.coeff i)*factor b^i := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [map_add,map_add,coeff_add,hp,hq,coeff_add,map_add,add_mul]
  | monomial n u =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,along_C,map_pow,along_X,map_mul,
        dilate_C,taylor_C,Polynomial.map_C,map_pow,dilate_line,mul_pow,← map_pow,← mul_assoc,
        ← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Poles ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

namespace Data
variable (g : Data a m s k l h u) (φ : Z →+* K)

/-- Coefficient of the pole of order d in the row over b. -/
def pole (n d : ℕ) (b : K) :=
  if d ≤ g.count φ b then (g.row φ n b).coeff (g.count φ b-d) else 0

def cofac (d : ℕ) (b : K) := factor b^(g.count φ b-d) *
    ∏ c ∈ (g.colors φ).erase b, factor c ^ g.count φ c

def baseProd := ∏ c ∈ g.colors φ, factor c ^ g.count φ c

theorem base_unit : (g.baseProd φ).coeff 0 = 1 := by
  rw [baseProd,at_zero_prod]
  apply Finset.prod_eq_one
  intro b _
  rw [← constantCoeff_apply,map_pow,constantCoeff_apply,factor,coeff_add,coeff_X_mul_zero,
    coeff_one,ite_eq_left rfl,add_zero,one_pow]

theorem cofac_mul {b : K} (hb : b ∈ g.colors φ) (hd : d ≤ g.count φ b) :
    g.cofac φ d b * factor b ^ d = g.baseProd φ := by
  rw [cofac,mul_right_comm,← pow_add,Nat.sub_add_cancel hd,baseProd]
  exact Finset.mul_prod_erase _ (fun c => factor c ^ g.count φ c) hb

theorem count_le {b : K} (hb : b ∈ g.colors φ) : g.count φ b ≤ m :=
  (Finset.single_le_sum (f:=g.count φ) (fun _ _ => Nat.zero_le _) hb).trans_eq (g.count_total φ)

theorem pole_pos {b : K} (hn : g.pole φ n d b ≠ 0) : 0 < d ∧ d ≤ g.count φ b := by
  rw [pole] at hn
  split at hn
  · next h =>
      exact ⟨Nat.pos_of_ne_zero fun he => hn (g.row_small _ _ (by omega)),h⟩
  contradiction

theorem dilate_other {b : K} (hb : b ∈ g.colors φ) :
    ∏ c ∈ (g.colors φ).erase b, dilate (line c)^g.count φ c =
      C (∏ c ∈ (g.colors φ).erase b, factor c ^ g.count φ c) * X^(m-g.count φ b) := by
  have hs : ∑ c ∈ (g.colors φ).erase b, g.count φ c = m-g.count φ b :=
    Nat.eq_sub_of_add_eq ((Finset.sum_erase_add _ _ hb).trans (g.count_total φ))
  simp only [dilate_line,mul_pow,Finset.prod_mul_distrib,← map_pow,← map_prod,
    Finset.prod_pow_eq_pow_sum,hs]

theorem pole_term (n : ℕ) {b : K} (hb : b ∈ g.colors φ) (hd : d ≤ m) :
    (dilate (along b (g.row φ n b) * ∏ c ∈ (g.colors φ).erase b, line c ^ g.count φ c)).coeff
      (m-d) = C (g.pole φ n d b) * g.cofac φ d b := by
  rw [map_mul,map_prod]
  simp only [map_pow]
  rw [g.dilate_other φ hb,← mul_assoc,coeff_mul_X_pow',pole]
  have hh := g.count_le φ hb
  by_cases h : d ≤ g.count φ b
  · rw [ite_eq_left h,ite_eq_left (by omega),show m-d-(m-g.count φ b)=g.count φ b-d by omega,
      coeff_mul_C,dilate_along,cofac,mul_assoc]
  rw [ite_eq_right h,ite_eq_right (by omega),map_zero,zero_mul]

end Data

theorem First.dilated (w : First g φ n) (hd : d ≤ m) :
    (dilate ((grid φ g.beta l h).coeff n)).coeff (m-d) =
    ∑ b ∈ g.colors φ, C (g.pole φ n d b) * g.cofac φ d b := by
  rw [w.product.2,map_sum,finsetSum_coeff]
  exact Finset.sum_congr rfl fun _ hb => g.pole_term φ n hb hd

end StanleyM3.Shared
end

-- === StanleyM3.Shared.NegativeBinomial ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

def recip (b : K) (d : ℕ) : PowerSeries K :=
  PowerSeries.rescale (-b) (PowerSeries.invOneSubPow K d).val

theorem recip_mul (b : K) (d : ℕ) :
    recip b d * (↑(factor b ^ d) : PowerSeries K) = 1 := by
  have he : PowerSeries.rescale (-b) (PowerSeries.invOneSubPow K d).inv =
      (↑(factor b ^ d) : PowerSeries K) := by
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow,map_pow,map_sub,
      map_one,PowerSeries.rescale_X,map_neg,neg_mul,sub_neg_eq_add,Polynomial.coe_pow,
      factor,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_C,
      mul_comm (PowerSeries.C b)]
  rw [← he,recip,← map_mul,Units.val_inv,map_one]

theorem recip_coeff (b : K) (hd : 0 < d) (j : ℕ) :
    PowerSeries.coeff j (recip b d) =
      b^j*((-1:K)^j*((d-1+j).choose (d-1):K)) := by
  rw [recip,PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos K d hd,
    PowerSeries.coeff_mk,neg_eq_neg_one_mul b,mul_pow,mul_assoc,mul_left_comm]

theorem ps_front {P Q : PowerSeries K} (h : ∀ i < j, PowerSeries.coeff i P = 0) :
    PowerSeries.coeff j (P*Q) = PowerSeries.coeff j P * PowerSeries.coeff 0 Q := by
  rw [PowerSeries.coeff_mul,Finset.sum_eq_single_of_mem (j,0) (by simp)]
  rintro ⟨u,v⟩ huv hn
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at huv hn
  rw [h u (by omega),zero_mul]

theorem ps_cancel (P : PowerSeries K) (F : K[X]) (h : F.coeff 0 = 1) :
    (∀ i < j, PowerSeries.coeff i (P*(F:PowerSeries K)) = 0) ↔ (∀ i < j, PowerSeries.coeff i P = 0) := by
  constructor
  · intro hv i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have h₀ := hv i hi
      rwa [ps_front (fun d hd => ih d hd (by omega)),Polynomial.coeff_coe,h,mul_one] at h₀
  intro hv i hi
  rw [ps_front (fun d hd => hv d (by omega)),hv i hi,zero_mul]

theorem First.ps (w : First g φ n) (hd : d ≤ m) :
    (↑((dilate ((grid φ g.beta l h).coeff n)).coeff (m-d)) : PowerSeries K) =
    (∑ b ∈ g.colors φ, PowerSeries.C (g.pole φ n d b) * recip b d) *
      (g.baseProd φ : PowerSeries K) := by
  rw [w.dilated hd,Finset.sum_mul]
  have h (b) (hb : b ∈ g.colors φ) :
      (↑(C (g.pole φ n d b)*g.cofac φ d b) : PowerSeries K) =
        PowerSeries.C (g.pole φ n d b) * recip b d * (g.baseProd φ : PowerSeries K) := by
    by_cases he : g.pole φ n d b = 0
    · simp [he]
    rw [← g.cofac_mul φ hb (g.pole_pos φ he).2,Polynomial.coe_mul,Polynomial.coe_mul,
      Polynomial.coe_C,mul_comm (↑(g.cofac φ d b) : PowerSeries K),← mul_assoc,
      mul_assoc (PowerSeries.C _),recip_mul,mul_one]
  rw [← Finset.sum_congr rfl h]
  apply PowerSeries.ext
  intro i
  rw [Polynomial.coeff_coe,finsetSum_coeff,map_sum]
  exact Finset.sum_congr rfl fun _ _ => (Polynomial.coeff_coe ..).symm

end StanleyM3.Shared
end

-- === StanleyM3.Shared.PoleMoments ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

theorem vandermonde {T : Finset K} {f : K → K}
    (h : ∀ i < T.card, ∑ b ∈ T, f b * b^i = 0) : ∀ b ∈ T, f b = 0 := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x T hx ih =>
    rw [Finset.card_insert_of_notMem hx] at h
    have ht (i) (hi : i < T.card) : ∑ b ∈ T, (f b*(b-x))*b^i = 0 := by
      have hs := h (i+1) (by omega)
      have hr := h i (by omega)
      rw [Finset.sum_insert hx] at hs hr
      calc
        _ = (∑ b ∈ T, f b * b^(i+1)) - x*(∑ b ∈ T, f b * b^i) := by
          rw [Finset.mul_sum,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := by linear_combination hs - x*hr
    have hf (b) (hb : b ∈ T) : f b = 0 :=
      (mul_eq_zero.mp (ih ht b hb)).resolve_right (sub_ne_zero.mpr (ne_of_mem_of_not_mem hb hx))
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · have h₀ := h 0 (by omega)
      rwa [Finset.sum_insert hx,Finset.sum_eq_zero (fun y hy => by rw [hf y hy,zero_mul]),
        pow_zero,mul_one,add_zero] at h₀
    exact hf _ hb

def active (T : Finset K) (f : K → K) := T.filter (fun b => f b ≠ 0)

theorem min_support {T : Finset K} {f : K → K}
    (h : ∀ i < j, ∑ b ∈ T, f b * b^i = 0) {b : K} (hb : b ∈ T) (hn : f b ≠ 0) :
    j < (active T f).card := by
  by_contra! he
  apply hn
  refine vandermonde (T:=active T f) (f:=f) ?_ b (Finset.mem_filter.mpr ⟨hb,hn⟩)
  intro i hi
  rw [← h i (hi.trans_le he)]
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro y hy hy'
  rw [not_not.mp (fun hn => hy' (Finset.mem_filter.mpr ⟨hy,hn⟩)),zero_mul]

variable [CharZero K]

theorem First.moments (w : First g φ n) (hd : d ≤ m) (hp : 0 < d) :
    (∀ i < j, ((dilate ((grid φ g.beta l h).coeff n)).coeff (m-d)).coeff i = 0) ↔
    (∀ i < j, ∑ b ∈ g.colors φ, g.pole φ n d b * b^i = 0) := by
  let H := (dilate ((grid φ g.beta l h).coeff n)).coeff (m-d)
  have hcoeff (i : ℕ) : H.coeff i = PowerSeries.coeff i (H : PowerSeries K) :=
    (Polynomial.coeff_coe _ _).symm
  change (∀ i < j, H.coeff i = 0) ↔ _
  simp_rw [hcoeff]
  unfold H
  rw [w.ps hd,ps_cancel _ _ (g.base_unit φ)]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  simp only [map_sum,PowerSeries.coeff_C_mul,recip_coeff _ hp,← mul_assoc,← Finset.sum_mul]
  have hn : ((d-1+i).choose (d-1) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [mul_eq_zero,or_iff_left hn,mul_eq_zero,or_iff_left (pow_ne_zero i (neg_ne_zero.mpr one_ne_zero))]

theorem First.forces_support (w : First g φ n)
    (hzero : ∀ i < j, ((grid φ g.beta l h).coeff n).coeff i = 0) {b : K}
    (hb : b ∈ g.colors φ) (hn : g.pole φ n d b ≠ 0) :
    j < (active (g.colors φ) (g.pole φ n d)).card := by
  have hh := g.pole_pos φ hn
  apply min_support _ hb hn
  apply (w.moments (hh.2.trans (g.count_le φ hb)) hh.1).mp
  intro i hi
  rw [dilate_entry,hzero i hi,map_zero,zero_mul,coeff_zero]

end StanleyM3.Shared
end

-- === StanleyM3.Shared.FirstPower ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

def Data.leading (g : Data a m s k l h u) (φ : Z →+* K) (n j : ℕ) :=
  ((grid φ g.beta l h).coeff n).coeff j

structure Initial (g : Data a m s k l h u) (φ : Z →+* K) (z : Z) (n j : ℕ) : Prop
    extends First g φ n, Collision g φ z where
  vanishing : ∀ i < j, g.leading φ n i = 0
  initial : g.leading φ n j ≠ 0

omit [CharZero K] in
theorem First.some_pole (w : First g φ n) :
    ∃ (b : K) (d : ℕ), b ∈ g.colors φ ∧ g.pole φ n d b ≠ 0 := by
  obtain ⟨b,hb,hn⟩ := w.nonzero
  obtain ⟨i,hi⟩ : ∃ i, (g.row φ n b).coeff i ≠ 0 := by
    by_contra! h
    apply hn
    ext i : 2
    rw [h,coeff_zero]
  have h := lt_of_not_ge (fun e => hi (g.row_small _ _ e))
  refine ⟨b,g.count φ b-i,hb,?_⟩
  rwa [Data.pole,ite_eq_left (by omega),Nat.sub_sub_self h.le]

theorem Collision.initial_layer (p : Collision g φ z) : ∃ n j, Initial g φ z n j := by
  obtain ⟨n,w⟩ := p.first
  obtain ⟨b,d,hb,hn⟩ := w.some_pole
  have hex : ∃ j, g.leading φ n j ≠ 0 := by
    by_contra! he
    have hh := w.forces_support (j:=(g.colors φ).card) (fun i _ => he i) hb hn
    exact hh.not_ge (Finset.card_le_card (Finset.filter_subset ..))
  exact ⟨n,Nat.find hex,w,p,fun i hi => not_not.mp (Nat.find_min hex hi),Nat.find_spec hex⟩

namespace Initial
variable (w : Initial g φ z n j)
include w

theorem short_index : j < (g.colors φ).card := by
  obtain ⟨b,d,hb,hn⟩ := w.some_pole
  exact (w.forces_support w.vanishing hb hn).trans_le
    (Finset.card_le_card (Finset.filter_subset ..))

theorem upper_index : j ≤ m-2 := by
  have := w.short_index
  have := w.few
  omega

theorem pole_budget {b : K} (hb : b ∈ g.colors φ) (hn : g.pole φ n d b ≠ 0) :
    (g.colors φ).card + (j+1)*(d-1) ≤ m := by
  let T := g.colors φ
  let B := active T (g.pole φ n d)
  have hB : B ⊆ T := Finset.filter_subset ..
  have hc : (j+1)*(d-1) ≤ ∑ x ∈ T, (g.count φ x-1) := by
    calc
      _ ≤ B.card * (d-1) := Nat.mul_le_mul_right _ (w.forces_support w.vanishing hb hn)
      _ = ∑ _x ∈ B, (d-1) := by simp
      _ ≤ ∑ x ∈ B, (g.count φ x-1) := Finset.sum_le_sum (fun x hx =>
          Nat.sub_le_sub_right (g.pole_pos φ (Finset.mem_filter.mp hx).2).2 1)
      _ ≤ _ := Finset.sum_le_sum_of_subset hB
  calc
    _ ≤ T.card + ∑ x ∈ T, (g.count φ x-1) := Nat.add_le_add_left hc _
    _ = ∑ x ∈ T, g.count φ x := by
      rw [show T.card = ∑ _ ∈ T, 1 from by simp,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx => by have := g.count_pos φ hx;omega
    _ = m := g.count_total φ

theorem bound_pole {b : K} (hb : b ∈ g.colors φ) (hn : g.pole φ n d b ≠ 0) :
    j+d < m := by
  have hp := (g.pole_pos φ hn).1
  have ht := w.pole_budget hb hn
  have hf := w.few
  have hg := w.many
  have hl := w.short_index
  cases j with
  | zero => rw [zero_add,one_mul] at ht;omega
  | succ j =>
    by_cases he : d=1
    · omega
    rw [Nat.succ_mul] at ht
    have := Nat.mul_le_mul_left (j+1) (show 1 ≤ d-1 by omega)
    rw [Nat.mul_one] at this
    omega

omit [CharZero K] in
theorem vanished (hi : i ≤ m) (hh : ∀ b ∈ g.colors φ, g.pole φ n (m-i) b = 0) :
    (dilate ((grid φ g.beta l h).coeff n)).coeff i = 0 := by
  have he := w.dilated (show m-i ≤ m by omega)
  rw [Nat.sub_sub_self hi] at he
  exact he.trans (Finset.sum_eq_zero fun b hb => by rw [hh _ hb,map_zero,zero_mul])

theorem root : (taylor (-1) (g.leading φ n j)).coeff 0 = 0 := by
  have hv := w.vanished (show j ≤ m by have := w.upper_index;omega)
    (fun b hb => by_contra fun hn => by have := w.bound_pole hb hn;omega)
  have e := congrArg (fun P : K[X] => P.coeff j) hv
  simp only [dilate_entry,coeff_mul_X_pow',le_refl,ite_true,Nat.sub_self,coeff_zero] at e
  exact e

end Initial

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Narrow ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {K : Type} [Field K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

theorem adjacent {P : K[X]} (hn : P ≠ 0) (hr : (taylor (-1) P).coeff 0 = 0)
    (hw : ∀ r i, P.coeff r ≠ 0 → P.coeff i ≠ 0 → i ≤ r+1) :
    ∃ r, P.coeff r ≠ 0 ∧ P.coeff (r+1) ≠ 0 ∧ (taylor (-1) P).coeff 1 ≠ 0 ∧
      P = (1+X)*(C (P.coeff r)*X^r) := by
  let d := P.natTrailingDegree
  have h₀ : P.coeff d ≠ 0 := trailingCoeff_ne_zero.mpr hn
  have e : P = C (P.coeff d)*X^d + C (P.coeff (d+1))*X^(d+1) := by
    ext i : 2
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · next hi => rw [hi,ite_eq_right (by omega),add_zero]
    next h =>
      split
      · next hi => rw [hi,zero_add]
      next hi =>
        rw [zero_add]
        by_contra h'
        have := hw _ _ h₀ h'
        have hle : d ≤ i := natTrailingDegree_le_of_ne_zero h'
        omega
  have he : P.coeff (d+1) = P.coeff d := by
    have hh : P.eval (-1) = 0 := by
      rwa [coeff_zero_eq_eval_zero,taylor_eval,zero_add] at hr
    conv_lhs at hh => rw [e,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_mul,eval_C,eval_pow,eval_X]
    apply mul_right_cancel₀ (pow_ne_zero d (neg_ne_zero.mpr (one_ne_zero (α:=K))))
    linear_combination -hh
  have eq : P = (1+X)*(C (P.coeff d)*X^d) := by
    rw [he] at e
    exact e.trans (by ring)
  refine ⟨d,h₀,he ▸ h₀,?_,eq⟩
  rw [eq,taylor_mul,map_add,taylor_one,taylor_X,map_neg (C : K →+* K[X]),map_one (C : K →+* K[X]),
    show (1:K[X])+(X+-1)=X by ring,taylor_mul,taylor_C,taylor_X_pow,coeff_X_mul,
    coeff_C_mul,coeff_zero_eq_eval_zero,eval_pow,eval_add,eval_X,eval_C,zero_add]
  exact mul_ne_zero h₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

namespace Initial
variable [CharZero K] (w : Initial g φ z n j)
include w

theorem narrow : ∀ r i, (g.leading φ n j).coeff r ≠ 0 → (g.leading φ n j).coeff i ≠ 0 →
    i ≤ r+1 := by
  intro r i hr hi
  have hl : (m-1)*a+s < n+(j+r)*a+j*k := lt_of_not_ge (fun h => hr (g.window.low φ h))
  have hu : n+(j+i)*a ≤ m*a := le_of_not_gt (fun h => hi (grid_high φ g h))
  have hw := (Nat.mul_le_mul_right k (w.short_index.le.trans w.few.le)).trans_lt g.narrow
  have he : (m-1)*a+a=m*a := by rw [← Nat.succ_mul,show (m-1).succ=m by have := g.three;omega]
  by_contra! hn
  have hh := Nat.mul_le_mul_right a (show j+r+2 ≤ j+i by omega)
  rw [Nat.add_mul (j+r) 2] at hh
  omega

theorem two : ∃ r, (g.leading φ n j).coeff r ≠ 0 ∧
    (g.leading φ n j).coeff (r+1) ≠ 0 ∧ (taylor (-1) (g.leading φ n j)).coeff 1 ≠ 0 ∧
    g.leading φ n j = (1+X)*(C ((g.leading φ n j).coeff r)*X^r) :=
  adjacent w.initial w.root w.narrow

theorem strict_loss (hw : Window g e) : 0 < j*e := by
  obtain ⟨r,hr,hi,_⟩ := w.two
  have hl : (m-1)*a+s < n+(j+r)*a+j*e := lt_of_not_ge (fun h => hr (hw.low φ h))
  have hu : n+(j+(r+1))*a ≤ m*a := le_of_not_gt (fun h => hi (grid_high φ g h))
  rw [← add_assoc,Nat.succ_mul] at hu
  have he : (m-1)*a+a=m*a := by rw [← Nat.succ_mul,show (m-1).succ=m by have := g.three;omega]
  omega

theorem present : Path.Present g.base k := by
  by_contra hn
  have hh := w.strict_loss (g.missing hn)
  simp at hh

theorem positive : 0 < j := Nat.pos_of_ne_zero fun he => by
  have := w.strict_loss g.window
  simp [he] at this

theorem sharp : ∃ b ∈ g.colors φ, g.pole φ n (m-(j+1)) b ≠ 0 := by
  obtain ⟨r,_,_,hne,_⟩ := w.two
  by_contra! hz
  have hv := w.vanished (show j+1 ≤ m by have := w.upper_index;have := g.three;omega) hz
  apply hne
  have e := congrArg (fun P : K[X] => P.coeff j) hv
  simp only [dilate_entry,coeff_mul_X_pow',Nat.le_succ,ite_true,Nat.add_sub_cancel_left,coeff_zero] at e
  exact e

end Initial

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Sizes ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

omit [CharZero K] in
theorem First.positive (w : First g φ n) : 0 < n := by
  obtain ⟨b,_,hn⟩ := w.nonzero
  by_contra! h₀
  apply hn
  rw [Data.row,Data.change,Nat.eq_zero_of_le_zero h₀,coeff_sub,bundle_zero,bundle_zero,g.size_eq,sub_self]

theorem poles_arithmetic {t : ℕ} (hp : 0 < j) (h₁ : j < t) (h₂ : t < m)
    (hb : t + (j+1)*(m-(j+1)-1) ≤ m) :
    (j+2=m ∧ t+1=m) ∨ (j=1 ∧ t=2 ∧ m=4) := by
  by_cases h : j+2=m
  · exact .inl ⟨h,by omega⟩
  rw [Nat.succ_mul] at hb
  have hv := Nat.mul_le_mul_left j (show 1 ≤ m-(j+1)-1 by omega)
  rw [mul_one] at hv
  have hj : j=1 := by omega
  rw [hj,one_mul] at hb
  omega

namespace Initial
variable (w : Initial g φ z n j)
include w

theorem cases : (j+2=m ∧ (g.colors φ).card+1=m) ∨
    (j=1 ∧ (g.colors φ).card=2 ∧ m=4) := by
  obtain ⟨b,hb,hn⟩ := w.sharp
  exact poles_arithmetic w.positive w.short_index w.few (w.pole_budget hb hn)

omit [CharZero K] in
theorem width (hr : (g.leading φ n j).coeff (r+1) ≠ 0) : j+r+1 < m := by
  by_contra! h
  have hh := Nat.mul_le_mul_right a h
  apply hr
  apply grid_high φ g
  rw [← add_assoc]
  have := w.toFirst.positive
  omega

omit [CharZero K] w in
theorem bound (hr : (g.leading φ n j).coeff r ≠ 0) (hw : Window g e) :
    (m-1)*a+s < n+(j+r)*a+j*e := lt_of_not_ge (fun h => hr (hw.low φ h))

theorem single_lower (hj : j+2=m) (hw : Window g e) : a+s < n+j*e := by
  obtain ⟨r,hr,hh,_⟩ := w.two
  have := w.width hh
  have ht := bound hr hw
  rw [← hj,show j+2-1=j+1 by omega,show r=0 by omega,add_zero,Nat.succ_mul] at ht
  omega

theorem double_lower (hj : j=1) (hm : m=4) : a-k < n := by
  obtain ⟨r,hr,hh,_⟩ := w.two
  have := w.width hh
  have ht := bound hr g.window
  rw [hj,hm,one_mul] at ht
  have he := Nat.mul_le_mul_right a (show 1+r ≤ 2 by omega)
  norm_num at ht
  have := g.short
  omega

theorem double_pole (hj : j=1) (ht : (g.colors φ).card=2) (hm : m=4)
    {b : K} (hb : b ∈ g.colors φ) : g.pole φ n 2 b ≠ 0 := by
  obtain ⟨y,hy,hn⟩ := w.sharp
  rw [show m-(j+1)=2 by omega] at hn
  have hc := w.forces_support w.vanishing hy hn
  have he := Finset.eq_of_subset_of_card_le (show active (g.colors φ) (g.pole φ n 2) ⊆ g.colors φ from
    Finset.filter_subset ..) (by omega)
  exact (Finset.mem_filter.mp (he.symm ▸ hb : b ∈ active (g.colors φ) (g.pole φ n 2))).2

theorem double_count (hj : j=1) (ht : (g.colors φ).card=2) (hm : m=4)
    {b : K} (hb : b ∈ g.colors φ) : g.count φ b = 2 := by
  have hh (y) (hy : y ∈ g.colors φ) := (g.pole_pos φ (w.double_pole hj ht hm hy)).2
  have hv : ∑ x ∈ (g.colors φ).erase b, 2 ≤ ∑ x ∈ (g.colors φ).erase b, g.count φ x :=
    Finset.sum_le_sum (fun y hy => hh _ (Finset.mem_of_mem_erase hy))
  rw [Finset.sum_const,Finset.card_erase_of_mem hb,ht] at hv
  have := (Finset.sum_erase_add _ (g.count φ) hb).trans (g.count_total φ)
  norm_num at hv
  have := hh _ hb
  omega

end Initial

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Return ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open StanleyM3.Path
variable {K : Type} [Field K] [CharZero K] (φ : Z →+* K)

def extend : R →+* K := MvPolynomial.eval₂Hom (algebraMap ℚ K)
  (fun i => φ (MvPolynomial.X i))

theorem extend_embed : (extend φ).comp embed = φ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,embed,MvPolynomial.map_C,extend,MvPolynomial.eval₂Hom_C]
    simp
  intro i
  simp [extend,embed]

theorem extend_P (x : RTree) : extend φ x.P = φ (Pz x) := by
  rw [← embed_P,← RingHom.comp_apply,extend_embed]

theorem extend_Q (x : RTree) : (wt x.Q).map (extend φ) = atom φ x := by
  rw [← atom_embed,natural_atom,extend_embed]

variable {S : Type} [CommRing S] (ψ : R →+* S)

def readout : R →+* S[X] := (mapRingHom ψ).comp wt.toRingHom

theorem read_entry (F : R) (i : ℕ) : (readout ψ F).coeff i = ψ (layer F i) :=
  coeff_map ..

theorem read_one (F : R) : (readout ψ F).eval 1 = ψ F := by
  change ((wt F).map ψ).eval 1 = _
  conv_lhs => rw [← map_one ψ,eval_map_apply,wt_one]

theorem read_complete (he : readout ψ F = readout ψ G) (n : ℕ) :
    readout ψ (complete n F) = readout ψ (complete n G) := by
  have hh : ψ (complete n F) = ψ (complete n G) := by
    simp only [complete,map_sum,map_mul,← read_entry,he]
  change (wt _).map ψ = (wt _).map ψ
  rw [complete_pure,complete_pure,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_mul,Polynomial.map_C,hh]

theorem read_rebuild (he : readout ψ F = readout ψ G) (p : List RTree) (n : ℕ) :
    readout ψ (rebuild p n F) = readout ψ (rebuild p n G) := by
  induction p with
  | nil => exact he
  | cons w p ih =>
    rw [rebuild,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,raiseMap]
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_mul,map_add,read_complete ψ ih,ih]

theorem read_sum (hl : ∀ x ∈ l, x.order = a) (hh : ∀ x ∈ h, x.order = a)
    (he : readout ψ (l.map P).sum = readout ψ (h.map P).sum) :
    readout ψ (l.map Q).sum = readout ψ (h.map Q).sum := by
  simp only [show (Q : RTree → R) = fun x => x.P+x.U from funext Q_eq,Multiset.sum_map_add,
    Connected.sum_U hl,Connected.sum_U hh,map_add,read_complete ψ he,he]

theorem read_plug {t : Multiset RTree} (p : List RTree) (ht : ∀ x ∈ t, x.order = a) :
    ((t.map (plug p)).map P).sum = rebuild p a (t.map P).sum := by
  rw [map_multiset_sum,Multiset.map_map,Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
  simp only [Function.comp_def,← ht _ hx,rebuild_P]

omit [CommRing S] in
theorem sum_path_prefix (p : List RTree) (hl : ∀ x ∈ l, x.order = a) :
    Agree a (((l.map (plug p)).map Q).sum) (off p * (l.map P).sum) := by
  induction l using Multiset.induction_on with
  | empty => simp [Agree.refl]
  | cons x l ih =>
    have hx := hl x (by simp)
    have hh := (truncate_Q (plug p x)).mono (show a ≤ (plug p x).order by rw [order_plug];omega)
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,
      Multiset.sum_cons,mul_add]
    exact (hh.trans ((truncate_path p x).mono hx.ge)).add <|
      ih fun y hy => hl y (by simp [hy])


theorem atom_sum (t : Multiset RTree) :
    (t.map (atom φ)).sum = readout (extend φ) (t.map Q).sum := by
  rw [map_multiset_sum,Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => (extend_Q φ x).symm)

theorem down_sum (p : List RTree) (hp : 0 < a) (hl : ∀ x ∈ l, x.order = a)
    (hh : ∀ x ∈ h, x.order = a)
    (he : X^a ∣ ((l.map (plug p)).map (atom φ)).sum-((h.map (plug p)).map (atom φ)).sum) :
    readout (extend φ) (l.map P).sum = readout (extend φ) (h.map P).sum := by
  let ψ := extend φ
  let D := (l.map P).sum - (h.map P).sum
  have he' : X^a ∣ readout ψ (off p*D) := by
    have hw := (sum_path_prefix p hl).sub (sum_path_prefix p hh)
    rw [← mul_sub] at hw
    rw [atom_sum,atom_sum,← map_sub] at he
    apply X_pow_dvd_iff.mpr
    intro i hi
    have e := X_pow_dvd_iff.mp he i hi
    rw [read_entry,hw i hi] at e
    rw [read_entry]
    exact e
  rw [map_mul,mul_comm] at he'
  have hc := cancel_mod (show (readout ψ (off p)).coeff 0 ≠ 0 by
    rw [read_entry,off_zero,map_one];exact one_ne_zero) he'
  rw [← sub_eq_zero,← map_sub]
  change readout ψ D = 0
  ext i : 2
  rw [coeff_zero]
  by_cases hi : i < a
  · exact X_pow_dvd_iff.mp hc i hi
  have hs : (wt D).natDegree < a := by
    rw [show D = _ from rfl,map_sub]
    exact (natDegree_sub_le ..).trans_lt (max_lt (sum_P_degree hl hp) (sum_P_degree hh hp))
  rw [read_entry,layer,coeff_eq_zero_of_natDegree_lt (hs.trans_le (le_of_not_gt hi)),map_zero]

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Segment ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open StanleyM3.Path
variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

structure Segment (g : Data a m s k l h u) (d : ℕ) : Prop where
  half : 2*d < a
  common : CommonUpper (l+h) d
  present : Present g.base d

theorem Initial.start_segment (w : Initial g φ z n j) : Segment g k :=
  ⟨g.short,g.upper,w.present⟩

namespace Segment
variable (w : Segment g d)
include w

theorem shared (hx : x ∈ l+h) : SameThrough g.base x d :=
  w.common.same (by simp [g.mem]) hx ((g.left _ g.mem).trans (g.maximal x hx).symm)

theorem actual (hx : x ∈ l+h) : Present x d :=
  ((w.shared hx).present d le_rfl).mp w.present

theorem size (hx : x ∈ l+h) : (lower x d).order = a-d := by
  have := (w.actual hx).add_order
  have := g.maximal x hx
  omega

theorem lift (hx : x ∈ l+h) : plug (route g.base d) (lower x d) = x := by
  rw [(w.shared hx).route_eq le_rfl (by rw [g.left _ g.mem];exact w.half.le)]
  exact (w.actual hx).spec.2

theorem down (ht : ∀ x ∈ v, x ∈ l+h) :
    ∃ t : Multiset RTree, v = t.map (plug (route g.base d)) ∧ ∀ x ∈ t, x.order = a-d := by
  refine ⟨v.map (fun x => lower x d),?_,?_⟩
  · rw [Multiset.map_map]
    exact (Multiset.map_id _).symm.trans
      (Multiset.map_congr rfl (fun x hx => (w.lift (ht x hx)).symm))
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
  exact w.size (ht y hy)

theorem equality {t t' : Multiset RTree} (ht : ∀ x ∈ t, x ∈ l+h) (ht' : ∀ x ∈ t', x ∈ l+h)
    (he : X^(a-d) ∣ (t.map (atom φ)).sum - (t'.map (atom φ)).sum) :
    (t.map (atom φ)).sum = (t'.map (atom φ)).sum := by
  obtain ⟨l₁,rfl,h₁⟩ := w.down ht
  obtain ⟨l₂,rfl,h₂⟩ := w.down ht'
  have hd := down_sum φ _ (by have := w.half; omega) h₁ h₂ he
  rw [atom_sum,atom_sum]
  apply read_sum _ (a:=a) (fun _ hx => g.maximal _ (ht _ hx)) (fun _ hx => g.maximal _ (ht' _ hx))
  rw [read_plug _ h₁,read_plug _ h₂,read_rebuild _ hd]

theorem distance (p : Collision g φ z) (hx : x ∈ l) (hy : y ∈ h) :
    ¬ X^(a-d) ∣ atom φ y-atom φ x := by
  intro he
  have e := w.equality (φ:=φ) (t:={y}) (t':={x})
    (fun _ h => by rw [Multiset.mem_singleton.mp h];simp [hy])
    (fun _ h => by rw [Multiset.mem_singleton.mp h];simp [hx]) (by simpa using he)
  simp only [Multiset.map_singleton,Multiset.sum_singleton] at e
  exact p.separate g hx hy (by rw [e,sub_self];exact dvd_zero _)

end Segment

end StanleyM3.Shared
end

-- === StanleyM3.Shared.BundleBounds ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
open Polynomial.Bivariate
variable {K : Type} [Field K] {A' : RTree → K[X]} {P : K[X]}

theorem ord_at_least (hp : P ≠ 0) : X^n ∣ P ↔ n ≤ P.natTrailingDegree := by
  rw [X_pow_dvd_iff]
  exact ⟨fun h => le_of_not_gt fun e => (trailingCoeff_ne_zero.mpr hp) (h _ e),
    fun h _ hi => coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le h)⟩

theorem product_order (hn : ∀ x ∈ l, ¬ X^d ∣ A' x) :
    (l.map A').prod ≠ 0 ∧ (l.map A').prod.natTrailingDegree ≤ l.card*(d-1) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun y hy => hn _ (by simp [hy]))
    have hx := hn x (by simp)
    have hz : A' x ≠ 0 := fun h => hx (by rw [h];exact dvd_zero _)
    rw [ord_at_least hz] at hx
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,Nat.succ_mul,
      natTrailingDegree_mul hz h₁]
    exact ⟨mul_ne_zero hz h₁,by omega⟩

theorem sum_shift (A : RTree → K[X]) (l : Multiset RTree) :
    (l.map fun x => A x-1).sum = (l.map A).sum - l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,Multiset.sum_cons,
      Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem first_pole (A : RTree → K[X]) (he : l.card=h.card) (hp : 0 < l.card) (n : ℕ) :
    ((bundle A l-bundle A h).coeff n).coeff (l.card-1) =
      ((l.map A).sum-(h.map A).sum).coeff n := by
  rw [bundle_lin,bundle_lin,coeff_sub,coeff_sub,swap_entry,swap_entry,
    lin_second _ hp,he,lin_second _ (hp.trans_eq he),sum_shift,sum_shift,he,
    ← coeff_sub,sub_sub_sub_cancel_right]

variable [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

namespace Initial
variable (w : Initial g φ z n j)
include w

theorem limit (sg : Segment g d) {b : K} (hb : b ∈ g.colors φ) :
    n ≤ g.count φ b*(a-d-1) := by
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (g.count_pos φ hb)
  have hh (y) (hy : y ∈ g.partR φ b) := sg.distance w.toCollision
    (x:=x) (group_mem.mp hx).1 (y:=y) (group_mem.mp hy).1
  obtain ⟨hn,he⟩ := product_order hh
  have hd := bundle_test (atom φ) hx (w.low b hb)
  rw [ord_at_least hn] at hd
  rw [← g.size_eq] at he
  exact hd.trans he

theorem no_simple_poles (sg : Segment g d) (hv : a-d ≤ n) {b : K} (hb : b ∈ g.colors φ) :
    g.pole φ n 1 b = 0 := by
  have hp := g.count_pos φ hb
  have hd : X^(a-d) ∣ ((g.partL φ b).map (atom φ)).sum - ((g.partR φ b).map (atom φ)).sum := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [← first_pole _ (g.size_eq φ b) hp]
    have e := X_pow_dvd_iff.mp (w.low b hb) i (hi.trans_le hv)
    rw [Data.change] at e
    rw [e,coeff_zero]
  have he := sg.equality
    (fun _ h => Multiset.mem_add.mpr (.inl (group_mem.mp h).1))
    (fun _ h => Multiset.mem_add.mpr (.inr (group_mem.mp h).1)) hd
  change ((g.partL φ b).map (atom φ)).sum = ((g.partR φ b).map (atom φ)).sum at he
  rw [Data.pole,ite_eq_left (show 1 ≤ g.count φ b from hp),Data.row,Data.change,Data.count,first_pole _ (g.size_eq φ b) hp,
    he,sub_self,coeff_zero]

end Initial

end StanleyM3.Shared
end

-- === StanleyM3.Shared.OnePair ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

namespace Initial
variable (w : Initial g φ z n j)
include w

theorem no_two_doubles (hj : j=1) (ht : (g.colors φ).card=2) (hm : m=4) : False := by
  have hv := w.double_lower hj hm
  have hz := w.vanished (show 3 ≤ m by omega) (fun b hb => by
    rw [show m-3=1 by omega]
    exact w.no_simple_poles w.start_segment hv.le hb)
  obtain ⟨r,hr,hh,_,he⟩ := w.two
  have hle := w.width hh
  have he' : r=0 := by
    by_contra hn
    have er : r=1 := by omega
    have e := congrArg (fun P : K[X] => P.coeff j) hz
    simp only [dilate_entry,coeff_zero] at e
    change (taylor (-1) (g.leading φ n j)*X^j).coeff 3 = 0 at e
    rw [he,taylor_mul,map_add,taylor_one,taylor_X,map_neg (C : K →+* K[X]),
      map_one (C : K →+* K[X]),show (1:K[X])+(X+-1)=X by ring,
      taylor_mul,taylor_C,taylor_X_pow,er,show X^j=(X:K[X]) by rw [hj,pow_one],
      pow_one,coeff_mul_X,coeff_X_mul,coeff_C_mul,coeff_add,coeff_X_one,coeff_C,
      ite_eq_right (by decide),add_zero,mul_one] at e
    exact hr (er.symm ▸ e)
  have hl := bound hr g.window
  rw [he',add_zero,hm,hj,one_mul,one_mul] at hl
  obtain ⟨b,hb,hn⟩ := w.sharp
  have hu := w.limit w.start_segment hb
  rw [w.double_count hj ht hm hb] at hu
  norm_num at hl
  have := g.short
  omega

theorem one_pair : j+2=m ∧ (g.colors φ).card+1=m :=
  w.cases.resolve_right fun h => w.no_two_doubles h.1 h.2.1 h.2.2

theorem singleton : ∃ b ∈ g.colors φ, g.count φ b = 1 := by
  by_contra! h
  have hh : ∑ _b ∈ g.colors φ, 2 ≤ ∑ b ∈ g.colors φ, g.count φ b :=
    Finset.sum_le_sum (fun b hb => by have := h b hb;have := g.count_pos φ hb;omega)
  rw [Finset.sum_const,smul_eq_mul,g.count_total] at hh
  have := w.one_pair
  have := w.many
  omega

theorem single_upper (sg : Segment g d) : n < a-d := by
  obtain ⟨b,hb,he⟩ := w.singleton
  have ht := w.limit sg hb
  rw [he,one_mul] at ht
  have := sg.half
  omega

theorem four : 4 ≤ m := by
  have hm := g.three
  have hj := w.one_pair.1
  have ht := w.single_lower hj g.window
  have hu := w.single_upper w.start_segment
  by_contra! h
  rw [show j=1 by omega,one_mul] at ht
  omega

theorem endpoint : ¬ Segment g ((m-2)*k) := by
  intro sg
  have hj := w.one_pair.1
  have ht := w.single_lower hj g.window
  have hu := w.single_upper sg
  rw [show m-2=j by omega] at hu
  omega

theorem shape : ∃ c : K, c ≠ 0 ∧ g.leading φ n j = (1+X)*C c := by
  obtain ⟨r,hr,hh,_,he⟩ := w.two
  have := w.width hh
  have := w.one_pair.1
  simp only [show r=0 by omega,pow_zero,mul_one] at he hr
  exact ⟨_,hr,he⟩

end Initial

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Moving ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Polynomial.Bivariate
variable {S : Type} [CommRing S]

def incline (P Q : S[X]) : S[X][X] := P.map C + C X * Q.map C

def branch (P Q : S[X]) : S[X][X][X] :=
  P.map (C.comp C) + C (C X) + C X * Q.map (C.comp C)

def plane (A B : RTree → S[X]) (l : Multiset RTree) := (l.map fun y => branch (A y) (B y)).prod

theorem branch_cycle (P Q : S[X]) :
    cycle (C (C P + X) + X*C (C Q)) = branch P Q := by
  rw [cycle_eq,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,
    Polynomial.map_C,branch]
  simp only [AlgHom.toRingHom_eq_coe,AlgEquiv.coe_toAlgHom,AlgHom.coe_toRingHom,
    map_add,map_mul,swap_Y,swap_C,Polynomial.map_map,Polynomial.map_C]

theorem plane_eq (A B : RTree → S[X]) (l : Multiset RTree) :
    plane A B l = cycle (board A B l) := by
  rw [plane,board,lin,map_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => (branch_cycle _ _).symm)

def atLine (P : S[X][X]) : S[X][X][X] →+* S[X][X] :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom (C.comp C) P) (C X)) X

theorem atLine_t (P : S[X][X]) : atLine P X = X := eval₂_X _ _
theorem atLine_W (P : S[X][X]) : atLine P (C X) = C X := (eval₂_C _ _).trans (eval₂_X _ _)
theorem atLine_x (P : S[X][X]) : atLine P (C (C X)) = P :=
  (eval₂_C _ _).trans ((eval₂_C _ _).trans (eval₂_X _ _))

theorem atLine_const (P : S[X][X]) (c : S) :
    atLine P (C (C (C c))) = C (C c) :=
  (eval₂_C _ _).trans ((eval₂_C _ _).trans (eval₂_C _ _))

theorem atLine_series (P : S[X][X]) (F : S[X]) :
    atLine P (F.map (C.comp C)) = F.map C := by
  induction F using Polynomial.induction_on' with
  | add A B ha hb => rw [Polynomial.map_add,map_add,ha,hb,Polynomial.map_add]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,RingHom.comp_apply,map_mul,map_pow,atLine_t,atLine_const,
      Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]

theorem atLine_branch (P : S[X][X]) (A B : S[X]) :
    atLine P (branch A B) = incline A B + P := by
  rw [branch,map_add,map_add,map_mul,atLine_series,atLine_x,atLine_W,atLine_series,
    incline,add_right_comm]

theorem atLine_plane (P : S[X][X]) (A B : RTree → S[X]) (l : Multiset RTree) :
    atLine P (plane A B l) = (l.map fun x => incline (A x) (B x)+P).prod := by
  rw [plane,map_multiset_prod,Multiset.map_map]
  simp only [Function.comp_def,atLine_branch]

def atRoot (p : S[X]) : S[X][X] →+* S[X] := eval₂RingHom (eval₂RingHom C p) X
theorem root_X (p : S[X]) : atRoot p X = X := eval₂_X _ _
theorem root_C (p F : S[X]) : atRoot p (C F) = eval₂ C p F := eval₂_C _ _

theorem atLine_zero (P : S[X][X]) (F : S[X][X]) :
    (atLine P (C F)).coeff 0 = atRoot (P.coeff 0) F := by
  have hc (G : S[X]) : (atLine P (C (C G))).coeff 0 = eval₂ C (P.coeff 0) G := by
    induction G using Polynomial.induction_on' with
    | add A B ha hb =>
      rw [map_add,map_add,map_add,coeff_add,ha,hb,eval₂_add]
    | monomial i c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
        atLine_x,atLine_const,← constantCoeff_apply,map_mul,map_pow,constantCoeff_apply,
        constantCoeff_apply,coeff_C_zero,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
  induction F using Polynomial.induction_on' with
  | add A B ha hb => rw [map_add,map_add,coeff_add,ha,hb,map_add]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,atLine_W,
      ← constantCoeff_apply,map_mul,map_pow,constantCoeff_apply,constantCoeff_apply,
      coeff_C_zero,hc,map_mul,map_pow,root_X,root_C]

theorem atLine_lead (P : S[X][X]) {F : S[X][X][X]} (h : X^i ∣ F) :
    (atLine P F).coeff i = atRoot (P.coeff 0) (F.coeff i) := by
  obtain ⟨G,rfl⟩ := h
  rw [map_mul,map_pow,atLine_t,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]
  have e : X ∣ G-C (G.coeff 0) := X_dvd_iff.mpr (by rw [coeff_sub,coeff_C_zero,sub_self])
  have he := map_dvd (atLine P) e
  rw [atLine_t,map_sub,X_dvd_iff,coeff_sub,atLine_zero,sub_eq_zero] at he
  exact he

end StanleyM3.Shared
end

-- === StanleyM3.Shared.LineInjective ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S]

theorem atRoot_zero (p : S[X]) (F : S[X][X]) :
    (atRoot p F).coeff 0 = (F.coeff 0).eval (p.coeff 0) := by
  have hc (G : S[X]) : (atRoot p (C G)).coeff 0 = G.eval (p.coeff 0) := by
    rw [root_C]
    induction G using Polynomial.induction_on' with
    | add A B ha hb => rw [eval₂_add,coeff_add,ha,hb,eval_add]
    | monomial i c =>
      rw [eval₂_monomial,coeff_C_mul,← constantCoeff_apply,map_pow,constantCoeff_apply,eval_monomial]
  have e : X ∣ F-C (F.coeff 0) := X_dvd_iff.mpr (by rw [coeff_sub,coeff_C_zero,sub_self])
  have he := map_dvd (atRoot p) e
  rw [root_X,map_sub,X_dvd_iff,coeff_sub,hc,sub_eq_zero] at he
  exact he

theorem atRoot_lead (p : S[X]) {F : S[X][X]} (h : X^i ∣ F) :
    (atRoot p F).coeff i = (F.coeff i).eval (p.coeff 0) := by
  obtain ⟨G,rfl⟩ := h
  rw [map_mul,map_pow,root_X,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,atRoot_zero]

def Thin (P : S[X][X]) : Prop := ∀ j r i, (P.coeff j).coeff r ≠ 0 →
    (P.coeff j).coeff i ≠ 0 → i ≤ r

variable [IsDomain S]

theorem Thin.unique {P : S[X][X]} (t : Thin P) {p : S[X]} (hp : p.coeff 0 ≠ 0)
    (he : atRoot p P = 0) : P = 0 := by
  suffices ∀ j, P.coeff j = 0 from by ext j : 2; rw [this,coeff_zero]
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hh := atRoot_lead p (X_pow_dvd_iff.mpr ih)
    rw [he,coeff_zero] at hh
    by_contra hv
    let d := (P.coeff j).natTrailingDegree
    have hd : (P.coeff j).coeff d ≠ 0 := trailingCoeff_ne_zero.mpr hv
    have hm : P.coeff j = C ((P.coeff j).coeff d)*X^d := by
      ext i : 2
      rw [coeff_C_mul_X_pow]
      split
      · next e => rw [e]
      next e =>
        by_contra h₀
        exact e (le_antisymm (t j _ _ hd h₀) (t j _ _ h₀ hd))
    rw [hm,eval_mul,eval_C,eval_pow,eval_X] at hh
    exact (mul_ne_zero hd (pow_ne_zero d hp)) hh.symm

theorem atLine_injective {F : S[X][X][X]} {P : S[X][X]} (hp : (P.coeff 0).coeff 0 ≠ 0)
    (hh : ∀ i < n, Thin (F.coeff i)) (h : X^n ∣ atLine P F) : X^n ∣ F := by
  apply X_pow_dvd_iff.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hx := X_pow_dvd_iff.mp h i hi
    rw [atLine_lead P (X_pow_dvd_iff.mpr (fun r hr => ih r hr (hr.trans hi)))] at hx
    exact (hh i hi).unique hp hx

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Raw ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S] {A' B' : RTree → S[X]}

theorem mul_budget {P Q : S[X]} (h : P.natDegree ≤ a)
    (hh : ∀ d, d+a ≥ i → Q.coeff d = 0) : (P*Q).coeff i = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨d,e⟩ he
  have hv := Finset.mem_antidiagonal.mp he
  change d+e=i at hv
  by_cases h' : a < d
  · rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt h'),zero_mul]
  rw [hh e (by omega),mul_zero]

theorem raw_high (ha : ∀ x ∈ l, (A' x).natDegree ≤ a)
    (hb : ∀ x ∈ l, (B' x).natDegree ≤ k)
    (hi : l.card*a < j*(a-k)+(i+a*r)) (hk : k ≤ a) :
    (((board A' B' l).coeff j).coeff r).coeff i = 0 := by
  induction l using Multiset.induction_on generalizing i j r with
  | empty => cases j <;> cases r <;> cases i <;> simp_all [board,lin,coeff_one]
  | cons x l ih =>
    rw [Multiset.card_cons,Nat.succ_mul] at hi
    have h₁ {i j r : ℕ} := ih (i:=i) (j:=j) (r:=r)
      (fun y hy => ha y (by simp [hy])) (fun y hy => hb y (by simp [hy]))
    rw [board_cons,coeff_add,coeff_add,mul_budget (ha x (by simp))
      (fun d hd => h₁ (i:=d) (j:=j) (r:=r) (by omega)),zero_add]
    have h₂ : (if 1 ≤ r then ((board A' B' l).coeff j).coeff (r-1) else 0).coeff i = 0 := by
      split
      · next h =>
          apply h₁
          rw [show a*r=a*(r-1)+a by rw [← Nat.mul_succ]; congr 1;omega] at hi
          omega
      exact coeff_zero _
    rw [h₂,zero_add]
    split
    · next h =>
        have h' : j*(a-k)=(j-1)*(a-k)+(a-k) := by rw [← Nat.succ_mul];congr 1;omega
        rw [h'] at hi
        exact mul_budget (hb x (by simp)) (fun d hd => h₁ (i:=d) (j:=j-1) (r:=r) (by omega))
    exact coeff_zero _

def raw (ψ : R →+* S) (a k : ℕ) (l h : Multiset RTree) :=
  plane (readout ψ ∘ Q) (readout ψ ∘ slope (a-k)) l -
  plane (readout ψ ∘ Q) (readout ψ ∘ slope (a-k)) h

theorem raw_entry (ψ : R →+* S) (a k i j r : ℕ) (l h : Multiset RTree) :
    (((raw ψ a k l h).coeff i).coeff j).coeff r =
      (readout ψ (cell Q (slope (a-k)) l h j r)).coeff i := by
  rw [raw,plane_eq,plane_eq,← map_sub cycle,cycle_entry]
  have h₀ := cell_map Q (slope (a-k)) l h j r
  rw [readout,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,h₀]
  change (cell (readout ψ ∘ Q) (readout ψ ∘ slope (a-k)) l h j r).coeff i = _
  have hh (f : RTree → R) : (mapRingHom ψ) ∘ wt ∘ f = readout ψ ∘ f := rfl
  have h₁ (P : R[X][X][X]) :
      mapRingHom ψ ((P.coeff j).coeff r) =
        ((P.map (mapRingHom (mapRingHom ψ))).coeff j).coeff r := by
    rw [coeff_map]
    exact (coeff_map _ _).symm
  have h₂ (t : Multiset RTree) :
      mapRingHom ψ (((board (wt ∘ Q) (wt ∘ slope (a-k)) t).coeff j).coeff r) =
      ((board (readout ψ ∘ Q) (readout ψ ∘ slope (a-k)) t).coeff j).coeff r := by
    rw [h₁,board_map,hh,hh]
  simp only [cell,coeff_sub,map_sub,h₂]


theorem raw_bounds (ψ : R →+* S) (g : Pairing.Gamma a m s k l h u)
    (hne : (((raw ψ a k l h).coeff i).coeff j).coeff r ≠ 0) :
    (m-1)*a+s < j*(a-k)+(i+a*r) ∧ j*(a-k)+(i+a*r) ≤ m*a := by
  have hh := g.short
  constructor
  · by_contra! hi
    have w := g.stage le_rfl g.short g.upper
    have hv : Loss (a-k) (Pairing.part (a-k)) := by
      simpa only [one_smul] using loss_atom (i:=0) (j:=a-k) (d:=a-k) (A:=1)
        (fun _ h => by omega) (by omega)
    have he := board_low g (w.free (j:=k) le_rfl (.inr rfl)) (by omega) hv
      (f:=slope (a-k)) (fun _ _ => rfl) (j:=j) (n:=i+1) (r:=r) (by omega)
    apply hne
    rw [raw_entry,read_entry,cell,layers_agree he (Nat.lt_succ_self _),map_zero]
  by_contra! hi
  have e (t : Multiset RTree) (ht : t.card=m) (ho : ∀ x ∈ t, x.order=a) :
      (((plane (readout ψ ∘ Q) (readout ψ ∘ slope (a-k)) t).coeff i).coeff j).coeff r = 0 := by
    rw [plane_eq,cycle_entry]
    apply raw_high (a:=a) (k:=k) _ _ (by rwa [ht]) (by omega)
    · intro x hx
      exact Polynomial.natDegree_map_le.trans ((bounds x).1.trans_eq (ho x hx))
    intro x hx
    exact Polynomial.natDegree_map_le.trans ((slope_bound (ho x hx) _).trans (by omega))
  apply hne
  rw [raw,coeff_sub,coeff_sub,coeff_sub,e _ g.lenL g.left,e _ g.lenR g.right,sub_self]

theorem raw_thin (ψ : R →+* S) (g : Pairing.Gamma a m s k l h u) (i : ℕ) :
    Thin ((raw ψ a k l h).coeff i) := by
  intro j r d hr hd
  have hl := (raw_bounds ψ g hr).1
  have hu := (raw_bounds ψ g hd).2
  by_contra! hh
  have hn := Nat.mul_le_mul_left a (show r+1 ≤ d by omega)
  rw [Nat.mul_succ] at hn
  have hm : (m-1)*a+a=m*a := by rw [← Nat.succ_mul,show (m-1).succ=m by have := g.three;omega]
  omega

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Projected ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Polynomial.Bivariate
variable {S : Type} [CommRing S]

theorem board_base (A f : RTree → S) (l : Multiset RTree) (j : ℕ) :
    ((board A f l).coeff j).coeff 0 = (lin A f l).coeff j := by
  rw [← constantCoeff_apply,← coeff_map,board,lin_map]
  have e : constantCoeff ∘ (fun x => C (A x)+X) = A := by
    funext x
    simp only [Function.comp_def,constantCoeff_apply,coeff_add,coeff_C_zero,coeff_X_zero,add_zero]
  rw [e,show constantCoeff ∘ (fun x => C (f x)) = f from funext fun x => coeff_C_zero]

theorem grid_base (φ : Z →+* S) (f : RTree → Z) (l h : Multiset RTree) (i j : ℕ) :
    (((grid φ f l h).coeff i).coeff j).coeff 0 = (residual φ f l h j).coeff i := by
  rw [grid_entry,coeff_sub,coeff_sub,board_base,board_base,residual,coeff_sub];rfl

theorem lin_swap (A f : RTree → S[X]) (l : Multiset RTree) :
    swap (lin A f l) = (l.map fun x => incline (A x) (f x)).prod := by
  rw [lin,map_multiset_prod,Multiset.map_map]
  simp only [Function.comp_def,map_add,map_mul,swap_C,swap_Y,incline]

theorem incline_sub (A B F G : S[X]) : incline A B-incline F G = incline (A-F) (B-G) := by
  rw [incline,incline,incline,Polynomial.map_sub,Polynomial.map_sub];ring

theorem incline_sub_zero (A B G : S[X]) :
    incline A B - C X*G.map C = incline A (B-G) := by
  rw [incline,incline,Polynomial.map_sub];ring

theorem incline_zero (A B : S[X]) : (incline A B).coeff 0 = C (A.coeff 0) + X*C (B.coeff 0) := by
  rw [incline,coeff_add,coeff_C_mul,coeff_map,coeff_map]

theorem incline_dvd {A B : S[X]} (ha : X^n ∣ A) (hb : X^n ∣ B) :
    X^n ∣ incline A B := by
  apply dvd_add
  · rcases ha with ⟨q, hq⟩
    exact ⟨q.map C, by rw [hq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]⟩
  apply dvd_mul_of_dvd_right
  rcases hb with ⟨q, hq⟩
  exact ⟨q.map C, by rw [hq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]⟩

variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}
def colB (ψ : R →+* K) (a k : ℕ) := readout ψ ∘ slope (a-k)

theorem colB_diff (g : Data a m s k l h u) (φ : Z →+* K) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    colB (extend φ) a k x-colB (extend φ) a k y =
    (C (φ g.G)*X^k)*C (φ (g.beta x)-φ (g.beta y)) := by
  have he := Pairing.slope_difference g.toPair g.failure g.common hy hx
  have hb := congrArg embed (g.difference hx hy)
  rw [map_sub,embed_θ,embed_θ,map_mul] at hb
  simp only [colB,Function.comp_def,← map_sub]
  rw [he,readout,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    map_sub,show Pure k (Pairing.label k x) from layer_pure ..,
    show Pure k (Pairing.label k y) from layer_pure ..,← sub_mul,← map_sub,hb]
  change ((C (embed g.G * embed (g.beta x-g.beta y))*X^k).map (extend φ)) = _
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,map_mul,
    ← RingHom.comp_apply,extend_embed,← RingHom.comp_apply,extend_embed,map_mul,mul_right_comm]

end StanleyM3.Shared
end

-- === StanleyM3.Shared.Singleton ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

theorem Initial.single_match (w : Initial g φ z n j) :
    ∃ x ∈ l, ∃ y ∈ h, φ (g.beta x) = φ (g.beta y) ∧ X^n ∣ atom φ y-atom φ x := by
  obtain ⟨b,hb,he⟩ := w.singleton
  obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp he
  obtain ⟨y,hy⟩ := Multiset.card_eq_one.mp ((g.size_eq φ b).symm.trans he)
  have hx' : x ∈ g.partL φ b := by rw [hx];simp
  have hy' : y ∈ g.partR φ b := by rw [hy];simp
  refine ⟨x,(group_mem.mp hx').1,y,(group_mem.mp hy').1,
    (group_mem.mp hx').2.trans (group_mem.mp hy').2.symm,?_⟩
  have hv := bundle_test _ hx' (w.low b hb)
  rw [hy,Multiset.map_singleton,Multiset.prod_singleton] at hv
  exact hv

theorem pow_prod {S : Type} [CommRing S] {P : S} {f : RTree → S}
    (hv : ∀ x ∈ l, P^k ∣ f x) : P^(l.card*k) ∣ (l.map f).prod := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,Nat.succ_mul,add_comm,pow_add]
    exact mul_dvd_mul (hv _ (by simp)) (ih fun y hy => hv _ (by simp [hy]))

def sol (φ : Z →+* K) (a k : ℕ) (x : RTree) :=
  incline (atom φ x) (colB (extend φ) a k x)

theorem raw_root (φ : Z →+* K) (hx : x ∈ l) (a k : ℕ) :
    atLine (-sol φ a k x) (raw (extend φ) a k l h) =
    -(h.map fun y => sol φ a k y - sol φ a k x).prod := by
  have he : readout (extend φ) ∘ Q = atom φ := funext (extend_Q φ)
  rw [raw,map_sub,atLine_plane,atLine_plane,he,Multiset.prod_eq_zero
    (Multiset.mem_map.mpr ⟨x,hx,add_neg_cancel _⟩),zero_sub]
  simp only [sol,colB,sub_eq_add_neg]

theorem root_constant (φ : Z →+* K) (a k : ℕ) (x : RTree) :
    ((-sol φ a k x).coeff 0).coeff 0 ≠ 0 := by
  rw [sol,coeff_neg,incline_zero,coeff_neg,coeff_add,coeff_C_zero,atom_unit,coeff_X_mul_zero, add_zero]
  exact neg_ne_zero.mpr one_ne_zero

theorem Initial.raw_low (w : Initial g φ z n j) :
    X^(n+(m-1)*k) ∣ raw (extend φ) a k l h := by
  obtain ⟨x,hx,y,hy,he,hd⟩ := w.single_match
  have hl : x ∈ l+h := by simp [hx]
  have low (z) (hz : z ∈ h) : X^k ∣ sol φ a k z-sol φ a k x := by
    rw [sol,sol,incline_sub,colB_diff g φ (by simp [hz]) hl]
    have ha := g.short
    refine incline_dvd (atom_low φ (g.right _ hz) (g.left _ hx) (by omega)
      (fun i hi => g.failure.pref i hi z (by simp [hz]) x hl)) ?_
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have high : X^n ∣ sol φ a k y-sol φ a k x := by
    rw [sol,sol,incline_sub,colB_diff g φ (by simp [hy]) hl,he,sub_self,map_zero,mul_zero]
    exact incline_dvd hd (dvd_zero _)
  apply atLine_injective (root_constant φ a k x) (fun i _ => raw_thin _ g.toGamma i)
  rw [raw_root φ hx]
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hy
  have hm : t.card = m-1 := by
    have hh := g.lenR
    rw [ht,Multiset.card_cons] at hh
    omega
  have hv := pow_prod (l:=t) (fun z hz => low z (by rw [ht];simp [hz]))
  rw [hm] at hv
  rw [ht,Multiset.map_cons,Multiset.prod_cons,pow_add]
  exact dvd_neg.mpr (mul_dvd_mul high hv)

end StanleyM3.Shared
end

-- === StanleyM3.Shared.CommonFactor ===
section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
open Polynomial.Bivariate
variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

def shear (g : Data a m s k l h u) (φ : Z →+* K) :=
  -(C X * (colB (extend φ) a k g.base).map C)
def corrected (g : Data a m s k l h u) (φ : Z →+* K) (x : RTree) :=
  colB (extend φ) a k x-colB (extend φ) a k g.base

theorem shear_product (g : Data a m s k l h u) (φ : Z →+* K) (t : Multiset RTree) :
    atLine (shear g φ) (plane (readout (extend φ) ∘ Q)
      (readout (extend φ) ∘ slope (a-k)) t) = swap (lin (atom φ) (corrected g φ) t) := by
  rw [atLine_plane,lin_swap,show readout (extend φ) ∘ Q = atom φ from funext (extend_Q φ)]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun y _ => ?_)
  rw [shear,← sub_eq_add_neg,incline_sub_zero];rfl

theorem corrected_entry (g : Data a m s k l h u) (φ : Z →+* K) (t : Multiset RTree)
    (ht : ∀ x ∈ t, x ∈ l+h) (j : ℕ) :
    (lin (atom φ) (corrected g φ) t).coeff j =
      (C (φ g.G)*X^k)^j*(pencil φ g.beta t).coeff j := by
  have hv (x) (hx : x ∈ t) : (1:K[X])*corrected g φ x =
      C (φ g.G)*X^k*C (φ (g.beta x)) := by
    rw [one_mul,corrected,colB_diff g φ (ht x hx) (by simp [g.mem]),g.base_zero,map_zero,sub_zero]
  simpa only [pencil,one_pow,one_mul] using lin_scale (atom φ) hv j

theorem shear_entry (g : Data a m s k l h u) (φ : Z →+* K) (n j : ℕ) :
    ((atLine (shear g φ) (raw (extend φ) a k l h)).coeff (n+k*j)).coeff j =
      (φ g.G)^j*((grid φ g.beta l h).coeff n |>.coeff j).coeff 0 := by
  rw [raw,map_sub,shear_product,shear_product,coeff_sub,coeff_sub,swap_entry,swap_entry,
    corrected_entry _ _ _ (fun _ h => by simp [h]),corrected_entry _ _ _ (fun _ h => by simp [h]),
    ← coeff_sub,← mul_sub,mul_pow,← map_pow,← pow_mul,mul_right_comm,
    coeff_mul_X_pow,coeff_C_mul,grid_base,residual,coeff_sub,coeff_sub,coeff_sub]

theorem Collision.common_factor (p : Collision g φ z) : z ∣ g.G := by
  obtain ⟨n,j,w⟩ := p.initial_layer
  have hd := map_dvd (atLine (shear g φ)) w.raw_low
  rw [map_pow,atLine_t] at hd
  have hi : n+k*j < n+(m-1)*k := by
    rw [mul_comm k]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by have := w.one_pair.1;omega) g.positive) _
  have hz := congrArg (fun P : K[X] => P.coeff j) (X_pow_dvd_iff.mp hd _ hi)
  obtain ⟨c,hc,he⟩ := w.shape
  change ((atLine (shear g φ) (raw (extend φ) a k l h)).coeff (n+k*j)).coeff j = _ at hz
  rw [shear_entry] at hz
  change (φ g.G)^j*(g.leading φ n j).coeff 0 = (0:K[X]).coeff j at hz
  rw [he,coeff_mul_C,coeff_add,coeff_X_zero,add_zero,coeff_one,ite_eq_left rfl,one_mul,coeff_zero] at hz
  rw [← p.zero_iff]
  exact by_contra fun h => mul_ne_zero (pow_ne_zero j h) hc hz


theorem Data.onepair (g : Data a m s k l h u) :
    4 ≤ m ∧ Segment g k ∧ ¬ Segment g ((m-2)*k) ∧ ¬ Window g 0 := by
  obtain ⟨K,hK,h0,φ,z,p⟩ := g.collision
  obtain ⟨n,j,w⟩ := p.initial_layer
  exact ⟨w.four,w.start_segment,w.endpoint,fun h => by simpa using w.strict_loss h⟩

theorem Data.parity_factor (g : Data a m s k l h u) :
    ∃ z, EvenPrime z ∧ z ∣ g.G ∧ ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ z ∣ g.beta x-g.beta y := by
  obtain ⟨K,hK,h0,φ,z,p⟩ := g.collision
  obtain ⟨x,hx,y,hy,hne,he⟩ := p.repeat_label
  exact ⟨z,p.toEvenPrime,p.common_factor,x,hx,y,hy,hne,(p.zero_iff _).mp (by rw [map_sub,he,sub_self])⟩

end StanleyM3.Shared
end

-- === StanleyM3.Gamma.Frame ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

structure Matching (g : Data a m s k l h u) (x y : Fin m → RTree) : Prop where
  left : univ.val.map x = l
  right : univ.val.map y = h
  same : ∀ i, label k (y i) = label k (x i)
  unique : Function.Injective (label k ∘ x)

theorem mates {α β : Type} {L H : Multiset α} {f : α → β} (he : L.map f=H.map f) :
    ∃ t : Multiset (α × α), t.map Prod.fst=L ∧ t.map Prod.snd=H ∧ ∀ z ∈ t, f z.1=f z.2 := by
  induction L using Multiset.induction_on generalizing H with
  | empty =>
    have := congrArg Multiset.card he
    simp only [Multiset.card_map,Multiset.card_zero] at this
    exact ⟨0,by simp, by rw [Multiset.map_zero,Multiset.card_eq_zero.mp this.symm],by simp⟩
  | cons x L ih =>
    obtain ⟨y,hy,e⟩ := Multiset.mem_map.mp (show f x ∈ H.map f by rw [← he];simp)
    obtain ⟨H,rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons,Multiset.map_cons,e,Multiset.cons_inj_right] at he
    obtain ⟨t,ht,ht',h⟩ := ih he
    refine ⟨(x,y) ::ₘ t,by simp [ht],by simp [ht'],fun z hz => ?_⟩
    rcases Multiset.mem_cons.mp hz with rfl|hz
    · exact e.symm
    exact h _ hz

theorem index (g : Data a m s k l h u) : ∃ x y, Matching g x y := by
  obtain ⟨t,hl,hr,ht⟩ := mates g.paired
  have hc : t.toList.length=m := by
    rw [Multiset.length_toList,← Multiset.card_map Prod.fst,hl,g.lenL]
  let z := fun i : Fin m => t.toList.get (Fin.cast hc.symm i)
  have hz : univ.val.map z = t := by
    unfold z
    have aux (m) (h : t.toList.length=m) :
        univ.val.map (fun i : Fin m => t.toList.get (Fin.cast h.symm i)) = t := by
      subst m
      rw [Fin.univ_val_map]
      change (↑(List.ofFn t.toList.get) : Multiset _) = t
      rw [List.ofFn_get,Multiset.coe_toList]
    exact aux m hc
  have he : univ.val.map (Prod.fst ∘ z)=l := by rw [← Multiset.map_map,hz,hl]
  refine ⟨Prod.fst ∘ z,Prod.snd ∘ z,he,by rw [← Multiset.map_map,hz,hr],?_,?_⟩
  · intro i
    exact (ht _ (by rw [← hz];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i)))).symm
  have hv := g.simple
  have ha : (univ.val.map (label k ∘ Prod.fst ∘ z)).Nodup := by
    rw [← Multiset.map_map,he];exact hv
  exact fun i j h => Multiset.inj_on_of_nodup_map ha i (mem_val.mpr (mem_univ _))
    j (mem_val.mpr (mem_univ _)) h

namespace Matching
variable (p : Matching g x y)
include p

theorem memL (i : Fin m) : x i ∈ l := by
  rw [← p.left];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _))

theorem memR (i : Fin m) : y i ∈ h := by
  rw [← p.right];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _))

theorem inL (i : Fin m) : x i ∈ l+h := Multiset.mem_add.mpr (.inl (p.memL i))
theorem inR (i : Fin m) : y i ∈ l+h := Multiset.mem_add.mpr (.inr (p.memR i))

theorem all {t : RTree} (ht : t ∈ l+h) : ∃ i, x i=t ∨ y i=t := by
  rcases Multiset.mem_add.mp ht with ht|ht
  · rw [← p.left] at ht
    obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp ht
    exact ⟨i,.inl hi⟩
  rw [← p.right] at ht
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp ht
  exact ⟨i,.inr hi⟩

theorem off {i j : Fin m} (hn : j ≠ i) : M3.rho (x i) (y j) = k :=
  g.labels_ne (p.memL i) (p.memR j) (by rw [p.same];exact p.unique.ne hn.symm)

theorem step (i : Fin m) : M3.rho (x i) (y i) + (m-1)*k = gap l h u u := by
  have he := g.row_sum (p.memL i)
  rw [← p.right,Multiset.map_map] at he
  change ∑ j, M3.rho (x i) (y j) = _ at he
  rw [← add_sum_erase _ _ (mem_univ i),sum_congr rfl
    (fun j hj => p.off (i:=i) (j:=j) (mem_erase.mp hj).1),
    sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,smul_eq_mul] at he
  rwa [p.right] at he

theorem later (i : Fin m) : k < M3.rho (x i) (y i) := by
  have hh := g.row_min (p.memL i) (p.memR i) g.failure.pref
  apply hh.lt_of_ne
  intro he
  have hz : (y i).P - (x i).P ≠ 0 :=
    sub_ne_zero.mpr fun e => g.separate (p.memL i) (p.memR i) (P_injective e.symm)
  have hn := (starts hz).2
  change layer _ (M3.rho _ _) ≠ 0 at hn
  rw [← he,Path.layer_sub] at hn
  exact hn (sub_eq_zero.mpr (p.same i))

end Matching

structure Frame (g : Data a m s k l h u) (x y : Fin m → RTree) (q w : ℕ) : Prop
    extends Matching g x y where
  above : k < q
  diag : ∀ i, M3.rho (x i) (y i) = q
  order : q+(m-1)*k=w
  value : gap l h u u=w
  table : Path.Table (l+h) a

theorem frame (g : Data a m s k l h u) (ht : Path.Table (l+h) a) : ∃ x y q w, Frame g x y q w := by
  obtain ⟨x,y,p⟩ := index g
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  exact ⟨x,y,_,_,p,p.later i,fun j => Nat.add_right_cancel ((p.step j).trans (p.step i).symm),
    p.step i,rfl,ht⟩

end StanleyM3.Gamma
end

-- === StanleyM3.Gamma.Order ===
section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open HFT.IntegralTree (Pz embed)
namespace Frame
variable (f : Frame g x y q w)
include f

theorem small : w < a := f.value ▸ g.gap_lt

theorem before : q < w := by
  have hv := Nat.mul_pos (show 0 < m-1 by have := g.three;omega) g.positive
  have := f.order
  omega

theorem high : k < q ∧ q < a := ⟨f.above,f.before.trans f.small⟩

theorem diagP (i : Fin m) : Starts q ((y i).P-(x i).P) := by
  rw [← f.diag i]
  exact starts (sub_ne_zero.mpr fun e => g.separate (f.memL i) (f.memR i) (P_injective e.symm))

theorem diagQ (i : Fin m) : Starts q ((y i).Q-(x i).Q) :=
  (f.diagP i).congr (((Path.truncate_Q _).sub
    (show Agree (y i).order (x i).Q (x i).P by
      rw [g.right _ (f.memR i),← g.left _ (f.memL i)]
      exact Path.truncate_Q _)).symm.mono (by rw [g.right _ (f.memR i)];have := f.high;omega))

theorem total : Starts w ((l.map P).sum-(h.map P).sum) := by
  rw [← f.value,gap,discrepancy,ite_eq_left rfl]
  exact starts (sub_ne_zero.mpr (g.big_first rfl).1)

omit f in
theorem layer_sum_P (t : Multiset RTree) (i : ℕ) :
    emb (embed ((weight (t.map Pz).sum).coeff i)) = emb (layer (t.map P).sum i) := by
  rw [← coeff_map,weight_embed,sum_P_cast];rfl

theorem clearance (sg : Segment g d) : w < a-d := by
  by_contra! hd
  let φ := emb.comp HFT.IntegralTree.embed
  have hp (t : Multiset RTree) (ht : ∀ x ∈ t, x.order=a) (i : ℕ) (hi : i < a) :
      (t.map (atom φ)).sum.coeff i = emb (layer (t.map P).sum i) := by
    rw [lower_coeff φ ht hi];exact layer_sum_P t i
  have hv : X^(a-d) ∣ (l.map (atom φ)).sum-(h.map (atom φ)).sum := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,hp _ g.left _ (by omega),hp _ g.right _ (by omega),← map_sub,
      ← Path.layer_sub,layers_agree f.total.1 (hi.trans_le hd),map_zero]
  have he := sg.equality (fun _ h => Multiset.mem_add.mpr (.inl h))
    (fun _ h => Multiset.mem_add.mpr (.inr h)) hv
  have hh := congrArg (fun P : Fr[X] => P.coeff w) he
  simp only [hp _ g.left _ f.small,hp _ g.right _ f.small] at hh
  apply f.total.2
  rw [Path.layer_sub,sub_eq_zero]
  exact emb_injective hh

theorem common_cut (sg : Segment g d) (hj : j ≤ d+k) (hu : j ≤ (m-2)*k) :
    2*j < a ∧ q+j < a := by
  have h₁ : (m-1)*k=(m-2)*k+k := by rw [← Nat.succ_mul,show (m-2).succ=m-1 by have := g.three;omega]
  have := f.order
  have := f.clearance sg
  omega

end Frame

end StanleyM3.Gamma
end

end
