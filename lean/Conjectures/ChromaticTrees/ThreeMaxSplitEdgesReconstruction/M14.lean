import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M03
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M04
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M07
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M13
import Mathlib.Data.Finsupp.Weight

noncomputable section

-- === StanleyM3.GeoRows.GroupSign ===
section
/-! The least residue gives a positive coefficient gap.  After
orienting the outside factors, all first coefficients have the sign of
the same boundary value, with a strict inequality for the empty set. -/
namespace StanleyM3.GeoRows.Group
open Polynomial Finset Many
open scoped Classical
variable {m n k : ℕ} {x V Z J : Fin m → T} {G A : Finset (Fin m)} {l j : Fin m} {P : T}


def live (G A : Finset (Fin m)) :=
  ¬G ⊆ A ∧ (¬Gᶜ ⊆ A ∨ A.card+1=m)

theorem live_step (hl : l∈G) (hj : j∉G) (hl' : l∉A) (hj' : j∉A) :
    live G (insert l A) ∨ live G (insert j A) := by
  have hn : j ≠ l := by rintro rfl;exact hj hl
  have h₁ : ¬G ⊆ insert j A :=
    not_subset.mpr ⟨l,hl,by simp [hn.symm,hl']⟩
  have h₂ : ¬Gᶜ ⊆ insert l A :=
    not_subset.mpr ⟨j,mem_compl.mpr hj,by simp [hn,hj']⟩
  by_cases hi : G ⊆ insert l A
  · by_cases he : Gᶜ ⊆ insert j A
    · have ht : insert l (insert j A)=univ := by
        apply eq_univ_of_forall
        intro i
        by_cases h : i∈G
        · exact insert_subset_insert l (subset_insert j A) (hi h)
        exact mem_insert_of_mem (he (mem_compl.mpr h))
      refine .inr ⟨h₁,.inr ?_⟩
      rw [← card_insert_of_notMem (by simp [hn.symm,hl'] : l ∉ insert j A),ht,
        card_univ,Fintype.card_fin]
    exact .inr ⟨h₁,.inl he⟩
  exact .inl ⟨hi,.inl h₂⟩

structure Signed (x V : Fin m → T) (n : ℕ) (G A : Finset (Fin m)) : Prop where
  low : Van n (part x V G A)
  weak : 0 ≤ (part x V G A).coeff n*front x V n G
  strict : live G A → 0 < (part x V G A).coeff n*front x V n G

theorem signed_boundary (ht : Tests x V n 1 1) (hβ : edge x V n 1≠0)
    (h : ¬G ⊆ A) (he : Gᶜ ⊆ A) : Signed x V n G A := by
  have hl : Van n (part x V G A) := by
    rw [part_full x V he]
    exact (ht.erase_all ..).left _
  have hc := part_small h
  by_cases hf : A.card+1=m
  · have hp : 0 < (part x V G A).coeff n*front x V n G := by
      rw [part_full _ _ he,coeff_low_mul (ht.erase_all ..),coeff_C_zero,
        ht.erase_front (by decide) (by omega)]
      exact mul_self_pos.mpr (front_ne G hβ)
    exact ⟨hl,hp.le,fun _ => hp⟩
  have hv : Van (n+1) (part x V G A) := by
    rw [part_full x V he]
    exact (ht.erase_low (by omega)).left _
  exact ⟨hl,by rw [hv.at_zero (Nat.lt_succ_self _),zero_mul],fun hy =>
    (hf (hy.2.resolve_left (not_not.mpr he))).elim⟩

theorem signed_step (hl : l∈G) (hj : j∉G) (hl' : l∉A) (hj' : j∉A)
    (hp : value x l < value x j)
    (hi : Signed x V n G (insert l A)) (ho : Signed x V n G (insert j A)) :
    Signed x V n G A := by
  have hh := part_add x V hl hj hl' hj'
  have hx : 0 < (x j-x l).coeff 0 := by rw [coeff_sub];exact sub_pos.mpr hp
  have hv : Van n (part x V G A) := by
    apply Van.cancel_unit (p:=x j-x l) _ hx.ne'
    rw [hh];exact hi.low.add ho.low
  have hc : 0 < (part x V G A).coeff n*front x V n G := by
    apply pos_of_mul_pos_right _ hx.le
    rw [← mul_assoc,← coeff_low_mul hv,hh,coeff_add,add_mul]
    rcases live_step hl hj hl' hj' with h|h
    · exact add_pos_of_pos_of_nonneg (hi.strict h) ho.weak
    exact add_pos_of_nonneg_of_pos hi.weak (ho.strict h)
  exact ⟨hv,hc.le,fun _ => hc⟩

theorem signed (ht : Tests x V n 1 1) (hβ : edge x V n 1≠0)
    (hmin : ∀ l∈G, ∀ j∉G,value x l<value x j) (A : Finset (Fin m)) :
    Signed x V n G A := by
  refine A.strongDownwardInductionOn ?_ (part_bound A)
  intro A ih _
  by_cases hi : G ⊆ A
  · exact ⟨by rw [part_zero x V hi];exact Van.zero _,
      by rw [part_zero x V hi,coeff_zero,zero_mul],fun h => (h.1 hi).elim⟩
  by_cases ho : Gᶜ ⊆ A
  · exact signed_boundary ht hβ hi ho
  obtain ⟨l,hl,hl'⟩ := not_subset.mp hi
  obtain ⟨j,hj,hj'⟩ := not_subset.mp ho
  exact signed_step hl (mem_compl.mp hj) hl' hj' (hmin l hl j (mem_compl.mp hj))
    (ih (part_bound _) (ssubset_insert hl')) (ih (part_bound _) (ssubset_insert hj'))

end StanleyM3.GeoRows.Group
end

-- === StanleyM3.GeoRows.GroupZero ===
section
/-! Repeated residues allow one factor to be discarded in the
polynomial isolating a fixed residue. Hence the low moments force
the sum on each residue group to vanish identically. -/
namespace StanleyM3.GeoRows.Group
open Polynomial Finset Many
open scoped Classical
variable {m n k : ℕ} {x V Z J : Fin m → T} {G A : Finset (Fin m)} {l j : Fin m} {P : T}

variable {γ : Fin m → ℚ} {a b : Fin m}

theorem erase_eq_zero (hJ : ∀ r,r+1<m → (∑ i,J i*C (γ i)^r)=0)
    (h : k+A.card+1<m) :
    eraseSum (fun i => C (γ i)) J A k=0 := by
  induction A using Finset.induction_on generalizing k with
  | empty => rw [erase_empty];exact hJ k (by simpa using h)
  | @insert t A ht ih =>
    rw [card_insert_of_notMem ht] at h
    rw [erase_step _ _ _ ht,ih (by omega),ih (by omega),mul_zero,sub_zero]

theorem group_zero (hJ : ∀ r,r+1<m → (∑ i,J i*C (γ i)^r)=0)
    (hG : ∀ i, i ∈ G ↔ γ i=γ l)
    (hab : a≠b) (he : γ a=γ b) : (∑ i ∈ G,J i)=0 := by
  let A := Gᶜ.erase a
  have hl := (hG l).mpr rfl
  have ht : ∃ t ∈ G,a≠t := by
    by_cases h : a=l
    · exact ⟨b,(hG b).mpr (he.symm.trans (congrArg γ h)),hab⟩
    exact ⟨l,hl,h⟩
  obtain ⟨t,ht,hn⟩ := ht
  have ha : A ⊆ omitTwo a t := by
    intro i hi
    obtain ⟨hi,hg⟩ := mem_erase.mp hi
    exact mem_erase.mpr ⟨fun h => mem_compl.mp hg (h.symm ▸ ht),
      mem_erase.mpr ⟨hi,mem_univ _⟩⟩
  have hz := erase_eq_zero hJ (by have := card_le_card ha;have := card_omit hn;omega :
    0+A.card+1<m)
  let f (i : Fin m) : T := ∏ j ∈ A,(C (γ i)-C (γ j))
  have hv (i) (hi : i∉G) : f i=0 := by
    by_cases h : i=a
    · subst i
      have hb : b ∈ A := mem_erase.mpr ⟨hab.symm,
        mem_compl.mpr (fun hb => hi ((hG a).mpr (he.trans ((hG b).mp hb))))⟩
      exact prod_eq_zero hb (by rw [he,sub_self])
    exact prod_eq_zero (mem_erase.mpr ⟨h,mem_compl.mpr hi⟩) (sub_self _)
  have hnz : f l≠0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    exact C_injective.ne (fun h => mem_compl.mp (mem_erase.mp hj).2 ((hG j).mpr h.symm))
  apply mul_right_cancel₀ hnz
  rw [zero_mul,sum_mul,← hz,eraseSum]
  simp only [pow_zero,mul_one]
  refine Eq.trans (sum_congr rfl ?_) (sum_subset (subset_univ G) ?_)
  · intro i hi
    rw [(hG i).mp hi]
  intro i _ hi
  exact mul_eq_zero_of_right _ (hv i hi)

end StanleyM3.GeoRows.Group
end

-- === StanleyM3.GeoRows.Repeated ===
section
/-! Remove the affine factor on the least residue group. Its
nonconstant part raises the order, so the group sum cannot vanish
if the leading weighted moment is nonzero. -/
namespace StanleyM3.GeoRows.Group
open Polynomial Finset Many
open scoped Classical
variable {m n k : ℕ} {x V Z J : Fin m → T} {G A : Finset (Fin m)} {l j : Fin m} {P : T}


theorem unmark (hu : ∀ i,(Z i).coeff 0≠0)
    (hz : ∀ i∈G,∀ j∈G, Z i-Z j=P*(x i-x j))
    (hl : ∀ A,Van n (part x (fun i => Z i*J i) G A)) (A : Finset (Fin m)) :
    Van n (part x J G A) := by
  refine A.strongDownwardInductionOn ?_ (part_bound A)
  intro A ih _
  by_cases h : G⊆A
  · rw [part_zero _ _ h];exact Van.zero _
  obtain ⟨l,hl₁,hl₂⟩ := not_subset.mp h
  have he := (hl A).sub ((ih (part_bound _) (ssubset_insert hl₂)).left P)
  rw [part_mark hl₁ hl₂ (fun i hi => hz i hi l hl₁),add_sub_cancel_right] at he
  exact he.cancel_unit (hu _)

theorem group_ne (hu : ∀ i,(Z i).coeff 0≠0) (hp : P.coeff 0=0)
    (hz : ∀ i∈G,∀ j∈G, Z i-Z j=P*(x i-x j))
    (ht : Tests x (fun i => Z i*J i) n 1 1)
    (hβ : edge x (fun i => Z i*J i) n 1≠0)
    (hmin : ∀ l∈G,∀ j∉G,value x l<value x j)
    (hl : l∈G) (hj : j∉G) : (∑ i ∈ G,J i)≠0 := by
  intro he
  have hs (A) := signed ht hβ hmin A
  have hv := unmark hu hz (fun A => (hs A).low) (insert l ∅)
  have hf : live G ∅ :=
    ⟨not_subset.mpr ⟨l,hl,notMem_empty _⟩,
      .inl (not_subset.mpr ⟨j,mem_compl.mpr hj,notMem_empty _⟩)⟩
  have hh := (hs ∅).strict hf
  rw [part_mark hl (notMem_empty _) (fun i hi => hz i hi l hl),part_empty,he,mul_zero,
    zero_add,coeff_low_mul hv,hp,zero_mul,zero_mul] at hh
  exact lt_irrefl _ hh

end StanleyM3.GeoRows.Group

namespace StanleyM3.GeoRows
open Polynomial Finset Many
open scoped Classical
variable {m n : ℕ} {x Z J : Fin m → T}

theorem repeated (hm : 4≤m) (hvar : ∃ i j,value x i≠value x j)
    (unit : ∀ i,(Z i).coeff 0≠0)
    (hZ : ∃ P : T,P.coeff 0=0 ∧ ∀ i j,value x i=value x j → Z i-Z j=P*(x i-x j))
    (hJ : ∀ r,r+1<m → (∑ i,J i*C (value x i)^r)=0)
    (hTest : Tests x (fun i => Z i*J i) n 1 1)
    (hβ : edge x (fun i => Z i*J i) n 1≠0) : Function.Injective (value x) := by
  obtain ⟨l,_,hmin⟩ := exists_min_image univ (value x) ⟨⟨0,by omega⟩,mem_univ _⟩
  let G := univ.filter fun i => value x i=value x l
  have hG (i) : i ∈ G ↔ value x i=value x l := by simp [G]
  have hm' (i) (hi : i∈G) (j) (hj : j∉G) : value x i<value x j := by
    rw [(hG i).mp hi]
    exact lt_of_le_of_ne (hmin j (mem_univ j)) (fun h => hj ((hG j).mpr h.symm))
  obtain ⟨j,hj⟩ : ∃ j,j∉G := by
    by_contra! h
    obtain ⟨a,b,hab⟩ := hvar
    exact hab (((hG a).mp (h a)).trans ((hG b).mp (h b)).symm)
  obtain ⟨P,hp,hz⟩ := hZ
  have hn := Group.group_ne unit hp
    (fun i hi j hj => hz i j (((hG i).mp hi).trans ((hG j).mp hj).symm))
    hTest hβ hm' ((hG l).mpr rfl) hj
  intro a b he
  exact by_contra fun hab => hn (Group.group_zero hJ hG hab he)

end StanleyM3.GeoRows
end

-- === StanleyM3.Many.Grid ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}

def delta (y z : Fin m → T) (i : Fin m) := y i-z i

def mid (y z : Fin m → T) (i : Fin m) := y i+z i

def divided3 (y z : Fin m → T) (i : Fin m) := y i^2+y i*z i+z i^2

def slope (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) (i j : Fin m) :=
  (y i-z j).coeff (ρ i j) / (x i-x j).coeff (ρ i j)

def lead (x y z : Fin m → T) (f : ℕ) := edge x (delta y z) f 1

structure Grid (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) (f n : ℕ) : Prop
    extends Projective x y z f n where
  size : 4 ≤ m
  pos : 0<n
  pair : ∀ {i j}, i ≠ j → ρ i j = ρ j i
  different : ∃ i j, value x i ≠ value x j
  atX : ∀ {i j}, i ≠ j → Van (ρ i j) (x i-x j)
  neX : ∀ {i j}, i ≠ j → (x i-x j).coeff (ρ i j) ≠ 0
  atY : ∀ {i j}, i ≠ j → Van (ρ i j) (y i-z j)
  initial : lead x y z f ≠ 0

variable (p : Projective x y z f n)
include p

theorem Projective.one : Tests x (delta y z) f n 1 := by
  rw [show delta y z=jump y z 1 by funext i;rw [jump,delta,pow_one,pow_one]]
  exact p.tests 1

theorem Projective.two : Tests x (fun i => delta y z i * mid y z i) f n 2 := by
  have he : jump y z 2 = fun i => delta y z i*mid y z i := by
    funext i
    rw [jump,delta,mid];ring
  rw [← he]; exact p.tests _

theorem Projective.three : Tests x (fun i => delta y z i * divided3 y z i) f n 3 := by
  have he : jump y z 3 = fun i => delta y z i*divided3 y z i := by
    funext i
    rw [jump,delta,divided3];ring
  rw [← he]; exact p.tests _

omit p
variable (q : Grid x y z ρ f n)
include q

theorem Grid.regular (h : i ≠ j) :
    Term (ρ i j) (y i-z j) (slope x y z ρ i j*(x i-x j).coeff (ρ i j)) :=
  ⟨q.atY h,by rw [slope,div_mul_cancel₀ _ (q.neX h)]⟩

theorem Grid.reverse (h : i ≠ j) :
    Term (ρ i j) (z i-y j) (slope x y z ρ j i*(x i-x j).coeff (ρ i j)) := by
  have hh := q.regular h.symm
  rw [q.pair h.symm] at hh
  rw [← neg_sub (y j),← neg_sub (x j),coeff_neg,mul_neg]
  exact ⟨hh.low.opp,by rw [coeff_neg,hh.coeff]⟩

theorem Grid.den (i : Fin m) : Term f (Many.den x (delta y z) i) (lead x y z f) :=
  q.one.node q.pos _

end StanleyM3.Many
end

-- === StanleyM3.Many.Means ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}
variable (q : Grid x y z ρ f n)
include q

theorem Grid.mean_term (h : i ≠ j) :
    Term (ρ i j) (mid y z i-mid y z j) ((slope x y z ρ i j+slope x y z ρ j i)*
      (x i-x j).coeff (ρ i j)) := by
  rw [add_mul,mid,mid,show y i+z i-(y j+z j)=y i-z j+(z i-y j) by ring]
  exact (q.regular h).add (q.reverse h)

theorem Grid.diff_term (h : i ≠ j) :
    Term (ρ i j) (delta y z i+delta y z j) ((slope x y z ρ i j-slope x y z ρ j i)*
      (x i-x j).coeff (ρ i j)) := by
  rw [sub_mul,delta,delta,show y i-z i+(y j-z j)=y i-z j-(z i-y j) by ring]
  exact (q.regular h).sub (q.reverse h)

theorem Grid.mid_eq (h : i ≠ j) :
    (slope x y z ρ i j+slope x y z ρ j i) * (value x i-value x j)=
      value (mid y z) i-value (mid y z) j := by
  rw [value,value,value,value,← coeff_sub,← coeff_sub]
  rcases (ρ i j).eq_zero_or_pos with he|he
  · rw [← he,(q.mean_term h).coeff]
  rw [(q.atX h).at_zero he,(q.mean_term h).low.at_zero he,mul_zero]

theorem Grid.chord (h : i ≠ j) :
    (slope x y z ρ i j-slope x y z ρ j i) * (value x i-value x j)=
      value (delta y z) i+value (delta y z) j := by
  rw [value,value,value,value,← coeff_sub,← coeff_add]
  rcases (ρ i j).eq_zero_or_pos with he|he
  · rw [← he,(q.diff_term h).coeff]
  rw [(q.atX h).at_zero he,(q.diff_term h).low.at_zero he,mul_zero]

def meanRate (x y z : Fin m → T) (f : ℕ) : ℚ :=
  edge x (fun i => delta y z i * mid y z i) f 2 / lead x y z f

theorem Grid.mean (h : i ≠ j) :
    slope x y z ρ i j + slope x y z ρ j i = meanRate x y z f := by
  have hh := q.one.secant q.two q.pos h (q.atX h).term (q.mean_term h)
  rw [q.two.erase_front q.pos (by have := card_omit h;omega)] at hh
  rw [meanRate,eq_div_iff q.initial]
  apply mul_left_cancel₀ (q.neX h)
  rw [hh,lead];ring

end StanleyM3.Many
end

-- === StanleyM3.Many.Centre ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}

def trim (x y : Fin m → T) (α β : ℚ) (i : Fin m) :=
  y i - C α*x i - C β

theorem trim_eval (x y z : Fin m → T) (α β : ℚ) (a b w : T) :
    (gap x (trim x y α β) (trim x z α β) a b).eval w =
    (gap x y z (a-b*C α) b).eval (w+b*C β) := by
  simp only [gap,eval_sub,eval_rootsPoly,line,trim]
  congr 1 <;> exact prod_congr rfl fun _ _ => by ring

theorem trim_delta (x y z : Fin m → T) (α β : ℚ) :
    delta (trim x y α β) (trim x z α β)=delta y z := by
  funext i;rw [delta,trim,trim,delta];ring

variable (q : Grid x y z ρ f n)
include q

theorem Grid.trim_term (h : i ≠ j) (α β : ℚ) :
    Term (ρ i j) (trim x y α β i-trim x z α β j)
      ((slope x y z ρ i j-α)*(x i-x j).coeff (ρ i j)) := by
  have hc : Term (ρ i j) (C α*(x i-x j)) (α*(x i-x j).coeff (ρ i j)) :=
    ⟨(q.atX h).left _,coeff_C_mul _⟩
  rw [sub_mul,trim,trim,show y i-C α*x i-C β-(z j-C α*x j-C β)=
    y i-z j-C α*(x i-x j) by ring]
  exact (q.regular h).sub hc

theorem Grid.trim_slope (h : i ≠ j) (α β : ℚ) :
    slope x (trim x y α β) (trim x z α β) ρ i j=slope x y z ρ i j-α := by
  rw [slope,(q.trim_term h α β).coeff,mul_div_cancel_right₀ _ (q.neX h)]

theorem Grid.shear (α β : ℚ) :
    Grid x (trim x y α β) (trim x z α β) ρ f n := by
  refine ⟨⟨?_,?_⟩,q.size,q.pos,q.pair,q.different,q.atX,q.neX,fun h =>
    (q.trim_term h α β).low,?_⟩
  · intro a b w
    rw [trim_eval]; exact q.low ..
  · intro a b w w'
    rw [trim_eval,trim_eval];exact q.stable ..
  rw [lead,trim_delta];exact q.initial

theorem Grid.center :
    ∃ α β, (∀ i, value (mid (trim x y α β) (trim x z α β)) i = 0) ∧
      ∀ i j, i ≠ j → slope x (trim x y α β) (trim x z α β) ρ j i =
        -slope x (trim x y α β) (trim x z α β) ρ i j := by
  let b : Fin m := ⟨0,by have := q.size;omega⟩
  let α := meanRate x y z f / 2
  let β := value (mid y z) b / 2 - α*value x b
  refine ⟨α,β,?_,?_⟩
  · intro i
    have hh : meanRate x y z f*(value x i-value x b) =
        value (mid y z) i-value (mid y z) b := by
      by_cases h : i=b
      · simp [h]
      rw [← q.mean h,q.mid_eq h]
    unfold β α
    simp only [value,mid,trim,coeff_add,coeff_sub,coeff_C_zero,coeff_C_mul] at hh ⊢
    linear_combination -hh
  intro i j h
  rw [q.trim_slope h.symm,q.trim_slope h]
  unfold α
  linear_combination q.mean h

end StanleyM3.Many
end

-- === StanleyM3.Many.Quadratic ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}

structure Rigid (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) (f n : ℕ) : Prop
    extends Grid x y z ρ f n where
  centered : ∀ i, value (mid y z) i = 0
  antisymm : ∀ {i j}, i ≠ j → slope x y z ρ j i = -slope x y z ρ i j

def cubic (y z : Fin m → T) (i : Fin m) := delta y z i * divided3 y z i

def rate (x y z : Fin m → T) (f : ℕ) := edge x (cubic y z) f 3 / lead x y z f

def offset (x y z : Fin m → T) (f : ℕ) := (edge x (cubic y z) f 2 -
  (∑ l,value x l) * edge x (cubic y z) f 3) / lead x y z f

variable (q : Rigid x y z ρ f n)
include q

theorem Rigid.negative (i : Fin m) : value z i= -value y i := by
  have h := q.centered i
  rw [value,mid,coeff_add] at h
  unfold value
  linarith

theorem Rigid.first (h : i ≠ j) :
    slope x y z ρ i j * (value x i-value x j)=value y i+value y j := by
  have hh := q.chord h
  rw [q.antisymm h] at hh
  have hv (i) : value (delta y z) i = value y i-value z i := coeff_sub ..
  rw [hv,hv,q.negative,q.negative] at hh
  linear_combination hh/2

theorem Rigid.cubic_term (h : i ≠ j) :
    Term (ρ i j) (divided3 y z i-divided3 y z j)
      (slope x y z ρ i j*(value y i-value y j)*(x i-x j).coeff (ρ i j)) := by
  have hh := ((q.regular h).mul (Term.zero (y i+z j+z i))).add
    ((q.reverse h).mul (Term.zero (z i+y j+z j)))
  rw [add_zero,q.antisymm h,coeff_add,coeff_add,coeff_add,coeff_add] at hh
  have h₁ := q.negative i
  have h₂ := q.negative j
  unfold value at h₁ h₂ ⊢
  rw [h₁,h₂] at hh
  unfold divided3
  convert hh using 1 <;> ring

theorem Rigid.second (h : i ≠ j) :
    slope x y z ρ i j*(value y i-value y j) =
      rate x y z f*(value x i+value x j)+offset x y z f := by
  have hh := q.one.secant q.three q.pos h (q.atX h).term (q.cubic_term h)
  rw [q.three.erase_second q.pos (by have := card_omit h;omega) (by decide),
    sum_omit _ h] at hh
  rw [rate,offset,div_mul_eq_mul_div,← add_div,eq_div_iff q.initial]
  apply mul_left_cancel₀ (q.neX h)
  unfold cubic lead
  linear_combination -hh

end StanleyM3.Many
end

-- === StanleyM3.Many.RowPoly ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}

def factor (x y z : Fin m → T) (a b : T) (i j : Fin m) :=
  a*(x i-x j) + b*(y i-z j)

def row (x y z : Fin m → T) (a b : T) (i : Fin m) :=
  ∏ j, factor x y z a b i j

def fan (s : Fin m → Fin m → ℚ) (a b : ℚ) (i : Fin m) :=
  ∏ j ∈ univ.erase i, (a+b*s i j)

theorem row_eq (x y z : Fin m → T) (a b : T) (i : Fin m) :
    row x y z a b i = -(gap x y z a b).eval (line x y a b i) := by
  rw [gap,eval_sub,rootsPoly_at,zero_sub,neg_neg,eval_rootsPoly,row]
  exact prod_congr rfl fun j _ => by unfold factor line;ring

theorem row_cross (x y z : Fin m → T) (a b : T) (i : Fin m) :
    row x y z a b i * (∏ j ∈ univ.erase i,(x i-x j)) =
      den x (delta y z) i * (b * ∏ j ∈ univ.erase i, factor x y z a b i j) := by
  rw [row,← mul_prod_erase _ _ (mem_univ i),den,delta,
    show factor x y z a b i i = b*(y i-z i) by simp [factor]]
  ring

variable (q : Grid x y z ρ f n)
include q

theorem Grid.factor (a b : T) (h : i ≠ j) :
    Term (ρ i j) (Many.factor x y z a b i j)
      ((a.coeff 0+b.coeff 0*slope x y z ρ i j)*(x i-x j).coeff (ρ i j)) := by
  have hh := ((Term.zero a).mul (q.atX h).term).add ((Term.zero b).mul (q.regular h))
  rw [zero_add] at hh
  rw [add_mul,mul_assoc (b.coeff 0)]
  exact hh

theorem Grid.row_equal (a b : T) (i j : Fin m) :
    Van (f+n) (row x y z a b i - row x y z a b j) := by
  rw [row_eq,row_eq,neg_sub_neg]
  exact q.stable ..

theorem Grid.row_lead (a b : T) (i : Fin m) :
    Term f (row x y z a b i) (lead x y z f * (b.coeff 0 *
      fan (slope x y z ρ) (a.coeff 0) (b.coeff 0) i)) := by
  have hl : Van f (row x y z a b i) := by rw [row_eq];exact (q.low ..).opp
  have hx := Term.prod (S:=univ.erase i) (k:=ρ i) (f:=fun j => x i-x j)
    (b:=fun j => (x i-x j).coeff (ρ i j)) (fun _ hj => (q.atX (mem_erase.mp hj).1.symm).term)
  have hs := Term.prod (S:=univ.erase i) (k:=ρ i) (f:=Many.factor x y z a b i)
    (b:=fun j => (a.coeff 0+b.coeff 0*slope x y z ρ i j)*(x i-x j).coeff (ρ i j))
    (fun _ hj => q.factor a b (mem_erase.mp hj).1.symm)
  rw [prod_mul_distrib] at hs
  have hv := (Term.zero b).mul hs
  rw [zero_add] at hv
  have hh := (hl.term.mul hx).coeff
  rw [row_cross,((q.den i).mul hv).coeff] at hh
  refine ⟨hl,?_⟩
  apply mul_right_cancel₀ (show ∏ j ∈ univ.erase i,(x i-x j).coeff (ρ i j) ≠ 0 from
    prod_ne_zero_iff.mpr (fun _ hj => q.neX (mem_erase.mp hj).1.symm))
  rw [← hh,fan];ring


theorem Grid.shift (h : i ≠ j) (l : Fin m) :
    ∃ t, l ≠ t ∧ slope x y z ρ l t = slope x y z ρ i j := by
  let a : T := C (-slope x y z ρ i j)
  have hv := (q.row_equal a 1 i l).same (show f<f+n by have := q.pos;omega)
  rw [(q.row_lead _ _ _).coeff,(q.row_lead _ _ _).coeff] at hv
  have hh := mul_left_cancel₀ q.initial hv
  simp only [a,coeff_C_zero,show (1:T).coeff 0=1 by simp,fan,one_mul] at hh
  rw [prod_eq_zero (mem_erase.mpr ⟨h.symm,mem_univ _⟩) (neg_add_cancel _)] at hh
  obtain ⟨t,ht,he⟩ := prod_eq_zero_iff.mp hh.symm
  exact ⟨t,(mem_erase.mp ht).1.symm,by linarith⟩

omit q in
theorem Rigid.chords (p : Rigid x y z ρ f n) (hy : ∃ i, value y i ≠ 0) :
    Chords (value x) (value y) (slope x y z ρ) (rate x y z f) (offset x y z f) :=
  ⟨p.size,hy,fun h => p.shift h,p.antisymm,fun h => p.first h,fun h => p.second h⟩

end StanleyM3.Many
end

-- === StanleyM3.Many.Lift ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}
variable (q : Grid x y z ρ f n)
include q

theorem Grid.root (h : i ≠ j) (hs : slope x y z ρ i j = 0) :
    ∃ a b : T, a.coeff 0=0 ∧ b.coeff 0 ≠ 0 ∧ Many.factor x y z a b i j=0 := by
  obtain ⟨A,hA⟩ := (q.atY h).dvd
  obtain ⟨B,hB⟩ := (q.atX h).dvd
  refine ⟨-A,B,?_,?_,by rw [Many.factor,hA,hB];ring⟩
  · have he := (q.regular h).coeff
    rw [hs,zero_mul,hA,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self] at he
    rw [coeff_neg,he,neg_zero]
  have hne := q.neX h
  rwa [hB,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self] at hne

theorem Grid.high_row {a b : T} (i : Fin m) (hb : b.coeff 0 ≠ 0)
    (h : Van (f+n) (row x y z a b i)) :
    Van (n+∑ j ∈ univ.erase i,ρ i j) (∏ j ∈ univ.erase i,Many.factor x y z a b i j) := by
  have h' := h.mul (Van.prod (S:=univ.erase i) (k:=ρ i) (f:=fun j => x i-x j)
    (fun _ hj => q.atX (mem_erase.mp hj).1.symm))
  rw [row_cross,add_assoc] at h'
  exact ((q.den i).cancel q.initial h').cancel_unit hb

theorem Grid.only (h : i ≠ j) {a b : T} (ha : a.coeff 0=0) (hb : b.coeff 0 ≠ 0)
    (hs : ∀ l, l ≠ i → l ≠ j → slope x y z ρ i l ≠ 0)
    (hr : Van (f+n) (row x y z a b i)) :
    Van (n+ρ i j) (Many.factor x y z a b i j) := by
  have hh := q.high_row i hb hr
  have he : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  rw [← sum_erase_add _ _ he,← prod_erase_mul _ _ he,add_left_comm] at hh
  let S := omitTwo i j
  have hu := Term.prod (S:=S) (k:=ρ i) (f:=Many.factor x y z a b i)
    (b:=fun l => (a.coeff 0+b.coeff 0*slope x y z ρ i l)*(x i-x l).coeff (ρ i l))
    (fun _ hl => q.factor a b (mem_erase.mp (mem_of_mem_erase hl)).1.symm)
  refine hu.cancel (prod_ne_zero_iff.mpr ?_) hh
  intro l hl
  rw [ha,zero_add]
  have h₁ := (mem_erase.mp (mem_of_mem_erase hl)).1
  exact mul_ne_zero (mul_ne_zero hb (hs l h₁ (mem_erase.mp hl).1)) (q.neX h₁.symm)


omit q in
theorem Rigid.lift (p : Rigid x y z ρ f n) (hy : ∃ i, value y i ≠ 0) (i : Fin m) :
    ∃ j, i ≠ j ∧ Van (n+ρ i j) (delta y z i + delta y z j) := by
  have hc := p.chords hy
  obtain ⟨j,hj,hs⟩ := hc.opposite i
  obtain ⟨a,b,ha,hb,hh⟩ := p.root hj hs
  have hr := p.row_equal a b j i
  rw [show row x y z a b i=0 from prod_eq_zero (mem_univ j) hh,sub_zero] at hr
  have hx := p.only hj.symm ha hb (by
    intro l hlj hli e
    exact hli (hc.distinct hlj.symm hj.symm (by rw [p.antisymm hj,hs,e,neg_zero]))) hr
  rw [p.pair hj.symm] at hx
  refine ⟨j,hj,Van.cancel_unit (p:=b) ?_ hb⟩
  rw [show b*(delta y z i+delta y z j) = factor x y z a b i j + factor x y z a b j i by
    unfold factor delta;ring,hh,zero_add]
  exact hx

theorem Grid.opposite (hi : value (delta y z) i ≠ 0) :
    ∃ j, i ≠ j ∧ Van (n+ρ i j) (delta y z i+delta y z j) := by
  obtain ⟨α,β,hc,hs⟩ := q.center
  have p : Rigid x (trim x y α β) (trim x z α β) ρ f n :=
    ⟨q.shear α β,hc,fun {i j} => hs i j⟩
  have hy : ∃ i, value (trim x y α β) i ≠ 0 := by
    refine ⟨i,fun he => hi ?_⟩
    rw [← trim_delta x y z α β]
    rw [show value (delta (trim x y α β) (trim x z α β)) i =
      value (trim x y α β) i - value (trim x z α β) i from coeff_sub ..,p.negative,he]
    ring
  simpa only [trim_delta] using p.lift hy i

end StanleyM3.Many
end

-- === StanleyM3.Many.Frozen ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}
variable (q : Rigid x y z ρ f n)
include q

theorem Rigid.rate_zero (hy : ∀ i, value y i=0) : rate x y z f = 0 := by
  have hh {i j : Fin m} (h : i ≠ j) :
      rate x y z f * (value x i+value x j) + offset x y z f = 0 := by
    rw [← q.second h,hy,hy,sub_zero,mul_zero]
  obtain ⟨i,j,hij⟩ := q.different
  have hn : i ≠ j := by rintro rfl;exact hij rfl
  have h₀ : (omitTwo i j).Nonempty := card_pos.mp
    (by have := card_omit hn; have := q.size;omega)
  obtain ⟨l,hl⟩ := h₀
  have h₁ := hh (mem_erase.mp hl).1
  have h₂ := hh (mem_erase.mp (mem_of_mem_erase hl)).1
  apply mul_right_cancel₀ (sub_ne_zero.mpr hij)
  rw [zero_mul];linear_combination h₂ - h₁

theorem Rigid.cubic_zero (hy : ∀ i, value y i=0) :
    Van (f+1) (moments x (jump y z 3) (m-3)) := by
  refine ((q.tests 3).all _).step ?_
  have h := q.rate_zero hy
  have hv : edge x (cubic y z) f 3=0 := by
    apply mul_right_cancel₀ (inv_ne_zero q.initial)
    rw [zero_mul,← div_eq_mul_inv];exact h
  have he : jump y z 3=cubic y z := by
    funext i;rw [jump,cubic,delta,divided3];ring
  rw [he];exact hv

end StanleyM3.Many
end

-- === StanleyM3.Many.Fan ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}

def angles {ι : Type} (S : Finset ι) (s : ι → ℚ) :=
  ∏ j ∈ S, ((1:T)+X*C (s j))

theorem angles_zero {ι : Type} (S : Finset ι) (s : ι → ℚ) : (angles S s).coeff 0=1 := by
  simp [angles,coeff_zero_eq_eval_zero,eval_prod]

theorem angles_one {ι : Type} (S : Finset ι) (s : ι → ℚ) :
    (angles S s).coeff 1=∑ j ∈ S,s j := by
  induction S using Finset.induction_on with
  | empty => simp only [angles,prod_empty,sum_empty,coeff_one];norm_num
  | @insert j S hj ih =>
    have hh : angles (insert j S) s = angles S s + X*(C (s j)*angles S s) := by
      rw [angles,prod_insert hj,angles,add_mul,one_mul,mul_assoc]
    rw [hh,coeff_add,coeff_X_mul,coeff_C_mul,angles_zero,ih,sum_insert hj];ring

theorem angles_two {ι : Type} (S : Finset ι) (s : ι → ℚ) :
    2*(angles S s).coeff 2 = ((angles S s).coeff 1)^2 - ∑ j ∈ S,s j^2 := by
  induction S using Finset.induction_on with
  | empty => simp only [angles,prod_empty,sum_empty,coeff_one];norm_num
  | @insert j S hj ih =>
    have hh : angles (insert j S) s = angles S s + X*(C (s j)*angles S s) := by
      rw [angles,prod_insert hj,angles,add_mul,one_mul,mul_assoc]
    rw [hh,coeff_add,coeff_X_mul,coeff_C_mul,coeff_add,coeff_X_mul,coeff_C_mul,
      angles_zero,sum_insert hj]
    linear_combination ih

def fanPoly (s : Fin m → Fin m → ℚ) (i : Fin m) : T := X * angles (univ.erase i) (s i)

theorem fan_eval (s : Fin m → Fin m → ℚ) (i : Fin m) (b : ℚ) :
    (fanPoly s i).eval b = b*fan s 1 b i := by
  simp only [fanPoly,angles,fan,eval_prod,eval_mul,eval_X,eval_C,eval_add,eval_one]

theorem fan_zero {s : Fin m → Fin m → ℚ} (h₁ : (fanPoly s i).coeff 2=0)
    (h₂ : (fanPoly s i).coeff 3=0) (h : i ≠ j) : s i j=0 := by
  rw [fanPoly,coeff_X_mul] at h₁ h₂
  have hh := angles_two (univ.erase i) (s i)
  rw [h₁,h₂] at hh
  exact (sum_sq_eq_zero_iff _ (s i)).mp (by linarith) j (mem_erase.mpr ⟨h.symm,mem_univ _⟩)

end StanleyM3.Many
end

-- === StanleyM3.Many.Quiet ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}
variable (q : Grid x y z ρ f n)
include q

theorem Grid.leading_moment (i : Fin m) (b : ℚ) :
    Term f ((polyPower x y z m).eval (C b))
      ((m:ℚ)*(lead x y z f*(fanPoly (slope x y z ρ) i).eval b)) := by
  have hh := q.front 1 (C b) (by have := q.size;omega) (w:=line x y 1 (C b) i)
  rw [← poly_eval,← neg_eq_iff_eq_neg.mpr (row_eq x y z 1 (C b) i),mul_neg,← sub_eq_add_neg] at hh
  have hr := (Term.zero (m:T)).mul (q.row_lead 1 (C b) i)
  rw [zero_add,← constantCoeff_apply,map_natCast,show (1:T).coeff 0=1 by simp,coeff_C_zero,
    ← fan_eval] at hr
  exact hr.replace (hh.down (by have := q.pos;omega))

theorem Grid.fan_coeff (i : Fin m) (hk : k≤m)
    (hv : Van (f+1) (moments x (jump y z k) (m-k))) :
    (fanPoly (slope x y z ρ) i).coeff k=0 := by
  let P := C ((m:ℚ)*lead x y z f)*fanPoly (slope x y z ρ) i
  let F := polyPower x y z m - C (X^f)*P.map C
  have hh : ∀ b : ℚ, Van (f+1) (F.eval (C b)) := by
    intro b
    unfold F
    rw [eval_sub,eval_mul,eval_C,eval_map_apply]
    have ht := q.leading_moment i b
    apply (ht.low.sub ((Van.bottom (C (P.eval b))).scale f |>.down (by omega))).step
    rw [coeff_sub,ht.coeff,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_C_zero]
    unfold P
    rw [eval_mul,eval_C];ring
  have h := (C_dvd_iff_dvd_coeff _ _).mp (sample hh) k
  have hc := X_pow_dvd_iff.mp h f (Nat.lt_succ_self _)
  unfold F at hc
  rw [coeff_sub,poly_coeff _ _ _ hk,coeff_C_mul,coeff_map,coeff_sub,
    (hv.left (m.choose k)).at_zero (by omega : f<f+1),
    coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_C_zero,zero_sub,neg_eq_zero] at hc
  unfold P at hc
  rw [coeff_C_mul] at hc
  exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero
    (Nat.cast_ne_zero.mpr (by have := q.size;omega)) q.initial)


omit q in
theorem Rigid.square_zero (p : Rigid x y z ρ f n) :
    Van (f+1) (moments x (jump y z 2) (m-2)) := by
  refine ((p.tests 2).all _).step ?_
  have he : jump y z 2=fun i => delta y z i*mid y z i := by
    funext i;rw [jump,delta,mid];ring
  obtain ⟨i,j,hij⟩ := p.different
  have h : i ≠ j := by rintro rfl; exact hij rfl
  have hv := p.mean h
  rw [p.antisymm h,add_neg_cancel,meanRate,eq_div_iff p.initial,zero_mul] at hv
  rw [he];exact hv.symm

omit q in
theorem Rigid.still (p : Rigid x y z ρ f n) (hy : ∀ i, value y i=0) (h : i ≠ j) :
    slope x y z ρ i j=0 := by
  have := p.size
  exact fan_zero (p.fan_coeff i (by omega : 2≤m) p.square_zero)
    (p.fan_coeff i (by omega : 3≤m) (p.cubic_zero hy)) h

theorem Grid.constant (h₀ : ∀ i, value (delta y z) i=0) :
    ∃ c, ∀ i j, i ≠ j → slope x y z ρ i j=c := by
  obtain ⟨α,β,hc,hs⟩ := q.center
  have p : Rigid x (trim x y α β) (trim x z α β) ρ f n :=
    ⟨q.shear α β,hc,fun {i j} => hs i j⟩
  have hy (i) : value (trim x y α β) i = 0 := by
    have hv := h₀ i
    rw [← trim_delta x y z α β,show value (delta (trim x y α β) (trim x z α β)) i =
      value (trim x y α β) i - value (trim x z α β) i from coeff_sub ..,p.negative] at hv
    linarith
  refine ⟨α,fun i j h => ?_⟩
  have hh := p.still hy h
  rw [q.trim_slope h] at hh
  exact sub_eq_zero.mp hh

end StanleyM3.Many
end

-- === StanleyM3.Many.TopSlice ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {p q r' v w z : T} {s t : ℚ}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}

def rayProd (A E B : Fin m → T) (w z v : T) : T[X] :=
  ∏ i, (C (A i) + X * C (w + z*E i + v*B i))

theorem eval_ray (A E B : Fin m → T) (w z v t : T) :
    (rayProd A E B w z v).eval t = pencil A E B (t*w) (t*z) (t*v) := by
  rw [rayProd,pencil,eval_prod]
  exact prod_congr rfl fun i _ => by rw [eval_add,eval_C,eval_mul,eval_X,eval_C];ring

theorem coeff_ray (A E B : Fin m → T) (w z v : T) :
    (rayProd A E B w z v).coeff m = pencil 0 E B w z v := by
  let F (i : Fin m) := C (A i) + X * C (w + z*E i + v*B i)
  have hv := coeff_prod_of_natDegree_le univ F 1 (fun i _ => by
    apply (natDegree_add_le ..).trans
    exact max_le (by simp) (natDegree_mul_le.trans (by rw [natDegree_X,natDegree_C])))
  rw [card_univ,Fintype.card_fin,mul_one] at hv
  unfold rayProd pencil
  refine hv.trans (prod_congr rfl fun i _ => ?_)
  simp only [F,coeff_add,coeff_C,one_ne_zero,ite_false,ite_true,coeff_X_mul,Pi.zero_apply,add_zero,zero_add]

theorem vary {w' : T} (h : ∀ t, Van n (spread A A' E B B' t z v)) (hh : Van k (w-w')) :
    Van (n+k) (spread A A' E B B' w z v - spread A A' E B B' w' z v) := by
  let G (A B : Fin m → T) := ∏ i, (X + C (A i + z*E i + v*B i))
  have he (t : T) : (G A B - G A' B').eval t = spread A A' E B B' t z v := by
    simp only [G,spread,pencil,eval_sub,eval_prod,eval_add,eval_X,eval_C,add_assoc]
  rw [← he,← he]
  exact lipschitz (fun t => (he t).symm ▸ h t) hh

def High (n g : ℕ) (A A' E B B' : Fin m → T) : Prop :=
  ∀ w z v : T, Van n (spread A A' E B B' w (X*z) (X^(g+1)*v))

theorem High.top (h : High n g A A' E B B') (w z v : T) :
    Van n (spread 0 0 E B B' w (X*z) (X^(g+1)*v)) := by
  let F := rayProd A E B w (X*z) (X^(g+1)*v) - rayProd A' E B' w (X*z) (X^(g+1)*v)
  have hv : ∀ t, Van n (F.eval t) := by
    intro t
    rw [show F = _ from rfl,eval_sub,eval_ray,eval_ray,mul_left_comm t X,
      mul_left_comm t (X^(g+1))]
    exact h _ _ _
  simpa only [F,coeff_sub,coeff_ray,spread] using sampled hv m

theorem High.stable (h : High n g A A' E B B') {w w' z v : T} (hh : Van k (w-w')) :
    Van (n+k) (spread 0 0 E B B' w (X*z) (X^(g+1)*v) -
      spread 0 0 E B B' w' (X*z) (X^(g+1)*v)) := by
  let F (t : T) := rayProd A E B t (X*z) (X^(g+1)*v) - rayProd A' E B' t (X*z) (X^(g+1)*v)
  have hv : ∀ t, Van (n+k) ((F w-F w').eval t) := by
    intro t
    simp only [F,eval_sub,eval_ray,mul_left_comm t X,mul_left_comm t (X^(g+1))]
    exact vary (fun _ => h _ _ _) (by rw [← mul_sub]; exact hh.left _)
  simpa only [F,coeff_sub,coeff_ray,spread] using sampled hv m

end StanleyM3.Many
end

-- === StanleyM3.Many.Return ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable (q : Sheet d e u A A' E B B' Z J ρ)
include q

theorem Sheet.get_term : ∃ i k t, 0<k ∧ k≤e ∧ Term k (B i-B' i) t ∧ t ≠ 0 := by
  obtain ⟨i,hi⟩ := q.wrong
  have hn : ¬Van (e+1) (B i-B' i) := by
    intro h
    have hd : 0<d := by have := q.wide;omega
    have hf := h.sub ((show Van (d+e) _ from q.attach i).down (show e+1 ≤ d+e by omega))
    rw [sub_sub_cancel] at hf
    exact hi ((hf.cancel_unit (q.z_unit i)).kill ((q.short i).trans_lt (by omega)))
  obtain ⟨k,t,hk,ht⟩ := first_term (show B i-B' i ≠ 0 from fun h => hn (h.symm ▸ Van.zero _))
  have hl := hk.le ht (show Van 1 _ by rw [Van,pow_one]; exact q.common i i)
  refine ⟨i,k,t,hl,?_,hk,ht⟩
  exact le_of_not_gt (fun h => hn (hk.low.down h))

theorem Sheet.rejoin (h : i ≠ j) {t : ℚ} (hk : k≤e) (ht : t ≠ 0)
    (hs : Term k (B i-B' i) t) (hp : Van (ρ i j+1+k) ((B i-B' i)+(B j-B' j))) : False := by
  have hu := q.low
  have ⟨h₁,h₂⟩ := q.between i j h
  have hv := (show Van (d+e) _ from q.attach i).add (show Van (d+e) _ from q.attach j)
  rw [sub_add_sub_comm] at hv
  have hz := hp.sub (hv.down (by omega))
  rw [sub_sub_cancel] at hz
  have h₃ : Term k (Z i*J i) t :=
    hs.replace ((show Van (d+e) _ from q.attach i).symm.down (by omega))
  have h₄ := h₃.low.cancel_unit (q.z_unit _)
  have h₅ := (coeff_low_mul h₄ (q:=Z i)).symm.trans h₃.coeff
  have h₆ := right_ne_zero_of_mul (h₅.trans_ne ht)
  have hl := q.z_order i j h
  have h₇ := (show Van (ρ i j) _ from hl.1).term.mul h₄.term
  have h₈ : e < ρ i j+k := by
    have := hs.le ht (show Van 1 _ by rw [Van,pow_one]; exact q.common i i)
    omega
  have ha := (hz.down (show ρ i j+k≤ρ i j+1+k by omega)).sub h₇.low
  rw [show Z i*J i+Z j*J j-(Z i-Z j)*J i=Z j*(J i+J j) by ring] at ha
  have hb := (ha.cancel_unit (q.z_unit _)).kill
    ((natDegree_add_le ..).trans_lt ((max_le (q.short _) (q.short _)).trans_lt h₈))
  rw [show Z i*J i+Z j*J j=(Z i-Z j)*J i+Z j*(J i+J j) by ring,hb,mul_zero,add_zero] at hz
  have hh := h₇.le (mul_ne_zero hl.2 h₆) hz
  omega

end StanleyM3.Many
end

-- === StanleyM3.Many.Window ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}

/-- A product window on a pencil of arrays. Only one row is needed
to normalize the entire difference. -/
structure Window (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) (u n : ℕ) : Prop where
  size : 4 ≤ m
  pos : 0<u
  precision : 0<n
  pair : ∀ i j, i≠j → ρ i j=ρ j i
  between : ∀ i j, i≠j → u ≤ ρ i j
  attained : ∃ i j, i≠j ∧ ρ i j=u
  xx : ∀ i j, i≠j → Van (ρ i j) (x i-x j)
  sharp : ∀ i j, i≠j → (x i-x j).coeff (ρ i j) ≠ 0
  yz : ∀ i j, i≠j → Van (ρ i j) (y i-z j)
  first : ∃ i w t, Term w (den x (delta y z) i) t ∧ t ≠ 0 ∧
    (∀ a b c, Van w ((gap x y z a b).eval c)) ∧
    (∀ a b c d, Van (w+n) ((gap x y z a b).eval (c+X^u*d)-(gap x y z a b).eval c))

theorem gap_shift {x' y' z' : Fin m → T} {a b : T}
    (hx : ∀ i, x i = a+X^u*x' i) (hy : ∀ i, y i = b+X^u*y' i)
    (hz : ∀ i, z i = b+X^u*z' i) (p q w : T) :
    (gap x y z p q).eval (p*a+q*b+X^u*w) = X^(m*u)*(gap x' y' z' p q).eval w := by
  rw [gap,eval_sub,eval_rootsPoly,eval_rootsPoly,gap,eval_sub,eval_rootsPoly,eval_rootsPoly,
    mul_sub]
  have hh : ∏ _i : Fin m,(X:T)^u=X^(m*u) := by
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm u]
  rw [← hh,← prod_mul_distrib,← prod_mul_distrib]
  congr 1
  · exact prod_congr rfl fun i _ => by rw [line,line,hx,hy];ring
  exact prod_congr rfl fun i _ => by rw [line,line,hx,hz];ring

theorem den_shift {x' y' z' : Fin m → T} {a b : T}
    (hx : ∀ i, x i = a+X^u*x' i) (hy : ∀ i, y i = b+X^u*y' i)
    (hz : ∀ i, z i = b+X^u*z' i) (i : Fin m) :
    den x (delta y z) i = X^(m*u)*den x' (delta y' z') i := by
  have hm : u+(m-1)*u=m*u := by
    rw [add_comm,← Nat.succ_mul,show (m-1).succ=m by have := i.isLt;omega]
  rw [den,den,delta,delta,← hm,pow_add,hx i,hy,hz,add_sub_add_left_eq_sub,← mul_sub]
  have hh (j) : a+X^u*x' i-x j=X^u*(x' i-x' j) := by rw [hx];ring
  simp_rw [hh]
  rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    ← pow_mul,mul_comm u,mul_mul_mul_comm]

end StanleyM3.Many
end

-- === StanleyM3.Many.WindowGrid ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}
variable {x' y' z' : Fin m → T} {a b : T}
  (q : Window x y z ρ u n)
include q

theorem Window.yz_low (i j : Fin m) : Van u (y i-z j) := by
  have hv (a b : Fin m) (h : a ≠ b) := (q.yz a b h).down (q.between a b h)
  by_cases h : i=j
  · subst j
    obtain ⟨a,ha,b,hb,h₁⟩ := one_lt_card.mp (show 1 < (univ.erase i).card by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];have := q.size;omega)
    exact ((hv i a (mem_erase.mp ha).1.symm).trans (hv b a h₁.symm).symm).trans
      (hv b i (mem_erase.mp hb).1)
  exact hv i j h

theorem Window.coordinates :
    ∃ (a b : T) (x' y' z' : Fin m → T), (∀ i, x i = a+X^u*x' i) ∧ (∀ i, y i = b+X^u*y' i) ∧
      (∀ i, z i = b+X^u*z' i) := by
  let l : Fin m := ⟨0,by have := q.size;omega⟩
  have hh (i : Fin m) : Van u (x i-x l) := by
    by_cases h : i=l
    · rw [h,sub_self]; exact .zero _
    exact (q.xx i l h).down (q.between i l h)
  choose x' hx using (fun i => (hh i).dvd)
  choose y' hy using (fun i => (q.yz_low i l).dvd)
  choose z' hz using (fun i => ((q.yz_low l i).symm.trans (q.yz_low l l)).dvd)
  exact ⟨x l,z l,x',y',z',fun i => sub_eq_iff_eq_add'.mp (hx i),
    fun i => sub_eq_iff_eq_add'.mp (hy i),fun i => sub_eq_iff_eq_add'.mp (hz i)⟩

omit q in
theorem rescale_diff {v v' : Fin m → T} (hx : ∀ i, x i = a+X^u*x' i)
    (hv : ∀ i, v i = a+X^u*v' i) (i j : Fin m) : x i-v j=X^u*(x' i-v' j) := by
  rw [hx,hv,add_sub_add_left_eq_sub,mul_sub]

theorem Window.grid (hx : ∀ i, x i = a+X^u*x' i) (hy : ∀ i, y i = b+X^u*y' i)
    (hz : ∀ i, z i = b+X^u*z' i) :
    ∃ f, Grid x' y' z' (fun i j => ρ i j-u) f n := by
  obtain ⟨i,w,t,hh,ht,hl,hs⟩ := q.first
  rw [den_shift hx hy hz] at hh
  have h₀ := hh.le ht (show Van (m*u) (X^(m*u)*den x' (delta y' z') i) from
    dvd_mul_right _ _)
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le h₀
  have hp : Projective x' y' z' f n := by
    constructor
    · intro p r w
      have hv := hl p r (p*a+r*b+X^u*w)
      rw [gap_shift hx hy hz] at hv
      exact hv.unscale
    intro p r w w'
    have hv := hs p r (p*a+r*b+X^u*w') (w-w')
    rw [show p*a+r*b+X^u*w'+X^u*(w-w')=p*a+r*b+X^u*w by ring,
      gap_shift hx hy hz,gap_shift hx hy hz,← mul_sub,add_assoc (m*u)] at hv
    exact hv.unscale
  have hn := q.precision
  have hne {i j : Fin m} (h : i ≠ j) :
      (x' i-x' j).coeff (ρ i j-u) ≠ 0 := by
    have h₁ := q.sharp i j h
    rwa [rescale_diff hx hx,coeff_X_pow_mul',ite_eq_left (q.between i j h)] at h₁
  refine ⟨f,hp,q.size,hn,fun {i j} h => by rw [q.pair i j h],?_,?_,fun h => hne h,?_,?_⟩
  · obtain ⟨l,j,h,hj⟩ := q.attained
    have he := hne h
    rw [hj,tsub_self,coeff_sub] at he
    exact ⟨l,j,sub_ne_zero.mp he⟩
  · intro i j h
    have he := q.xx i j h
    rw [rescale_diff hx hx] at he
    exact Van.unscale (by rw [Nat.add_sub_of_le (q.between i j h)];exact he)
  · intro i j h
    have he := q.yz i j h
    rw [rescale_diff hy hz] at he
    exact Van.unscale (by rw [Nat.add_sub_of_le (q.between i j h)];exact he)
  exact ((hp.one.node hn i).coeff.symm.trans hh.unscale.coeff).trans_ne ht

end StanleyM3.Many
end

-- === StanleyM3.Many.WindowLaws ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}
variable {x' y' z' : Fin m → T} {a b : T}
  (q : Window x y z ρ u n)
include q

theorem Window.opposite (hi : (y i-z i).coeff u ≠ 0) :
    ∃ j, i ≠ j ∧ Van (ρ i j+n) ((y i-z i)+(y j-z j)) := by
  obtain ⟨a,b,x',y',z',hx,hy,hz⟩ := q.coordinates
  obtain ⟨f,p⟩ := q.grid hx hy hz
  rw [rescale_diff hy hz,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self] at hi
  obtain ⟨j,hj,hh⟩ := p.opposite (i:=i) hi
  refine ⟨j,hj,?_⟩
  rw [rescale_diff hy hz,rescale_diff hy hz,← mul_add]
  have hv := hh.scale u
  rw [add_comm n,← add_assoc,Nat.add_sub_of_le (q.between i j hj)] at hv
  exact hv

theorem Window.aligned (h : ∀ i,(y i-z i).coeff u = 0) :
    ∃ c : ℚ, ∀ i j, i ≠ j →
      (y i-z j).coeff (ρ i j)=c*(x i-x j).coeff (ρ i j) := by
  obtain ⟨a,b,x',y',z',hx,hy,hz⟩ := q.coordinates
  obtain ⟨f,p⟩ := q.grid hx hy hz
  obtain ⟨c,hc⟩ := p.constant (fun i => by
    have hi := h i
    rw [rescale_diff hy hz,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self] at hi
    exact hi)
  refine ⟨c,fun i j he => ?_⟩
  rw [rescale_diff hy hz,rescale_diff hx hx,coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_left (q.between i j he),ite_eq_left (q.between i j he)]
  exact (div_eq_iff (p.neX he)).mp (hc i j he)

theorem Window.improve (h : ∀ i j, Van (u+1) (y i-z j))
    (hi : i ≠ j) : Van (ρ i j+1) (y i-z j) := by
  obtain ⟨c,hc⟩ := q.aligned (fun i => (h i i).at_zero (Nat.lt_succ_self _))
  obtain ⟨a,b,hab,he⟩ := q.attained
  have hv := hc a b hab
  rw [(h a b).at_zero (by omega)] at hv
  have hh := (mul_eq_zero.mp hv.symm).resolve_right (q.sharp _ _ hab)
  exact (q.yz _ _ hi).step (by rw [hc i j hi,hh,zero_mul])

end StanleyM3.Many
end

-- === StanleyM3.NW.Components ===
section
/-! The explicit vertex blocks in the cut sum are exactly the connected
components. The weight of any cut monomial recovers the ambient order. -/
namespace StanleyM3.NW
open SimpleGraph Finset Cuts
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The component containing a vertex, as an index into the cut product. -/
def part (G : SimpleGraph V) (v : V) : ↥(blocks G) := ⟨block G v, block_mem _ _⟩

theorem part_eq {u v : V} : part G u = part G v ↔ G.Reachable u v :=
  Subtype.ext_iff.trans eq_block

theorem part_surjective (G : SimpleGraph V) : Function.Surjective (part G) := by
  rintro ⟨c,hc⟩
  obtain ⟨v,hv⟩ := mem_blocks.mp hc
  exact ⟨v,Subtype.ext hv⟩

theorem part_fiber (G : SimpleGraph V) (c : ↥(blocks G)) :
    (univ.filter fun v => part G v = c) = c.val := by
  obtain ⟨w,rfl⟩ := part_surjective G c
  ext v
  simp only [mem_filter,mem_univ,true_and,part_eq]
  exact reachable_comm.trans mem_block.symm

theorem card_blocks (G : SimpleGraph V) :
    (blocks G).card = Nat.card G.ConnectedComponent := by
  let q : G.ConnectedComponent → ↥(blocks G) :=
    Quot.lift (part G) fun _ _ h => part_eq.mpr h
  have h : Function.Bijective q := by
    constructor
    · intro c d
      induction c, d using ConnectedComponent.ind₂ with
      | _ u v => exact fun e => ConnectedComponent.sound (part_eq.mp e)
    · intro c
      obtain ⟨v,rfl⟩ := part_surjective G c
      exact ⟨G.connectedComponentMk v,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective q h),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem card_edges_add_card_blocks (h : G.IsAcyclic) :
    G.edgeFinset.card + (blocks G).card = Fintype.card V := by
  rw [card_blocks,← Set.ncard_coe_finset,coe_edgeFinset,← Nat.card_eq_fintype_card]
  exact h.ncard_edgeSet_add_card_connectedComponent

theorem cutU_pure (G : SimpleGraph V) : Pure (Fintype.card V) (cutU G) := by
  unfold Pure cutU
  rw [map_sum,map_sum,Finset.sum_mul]
  refine sum_congr rfl fun S _ => ?_
  have h := mon_pure (blocks (G.deleteEdges ↑S))
  rwa [size_blocks] at h

theorem cutU_ne_zero (G : SimpleGraph V) : cutU G ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : ℕ => (1 : ℚ))) h
  simp [cutU,mon,p,card_powerset] at he

/-- No connectedness or equal-order hypothesis is needed. -/
theorem card_eq_of_cutU_eq (h : cutU G = cutU H) :
    Fintype.card V = Fintype.card W := by
  by_contra hn
  have he := congrArg (fun a => layer a (Fintype.card V)) h
  change layer (cutU G) (Fintype.card V) = layer (cutU H) (Fintype.card V) at he
  rw [layer,layer,cutU_pure,cutU_pure,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,ite_eq_right hn] at he
  exact cutU_ne_zero G he

end StanleyM3.NW
end

-- === StanleyM3.Centroid.Profiles ===
section
/-! The two-factor coefficients of the unrooted cut polynomial record the
single-edge split multiset. At a centroid the same counts occur as the
linear coefficients after omitting the root component. -/
namespace StanleyM3.Centroid
open SimpleGraph Cuts Finset MvPolynomial
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] {F : SimpleGraph V} {G : SimpleGraph W}
variable {u x y : V} {S : Finset (Sym2 V)}

theorem card_blocks_cut (hF : F.IsTree) (hS : S ⊆ F.edgeFinset) :
    (blocks (F.deleteEdges ↑S)).card = S.card + 1 := by
  have he := NW.card_edges_add_card_blocks (hF.isAcyclic.anti (deleteEdges_le ↑S))
  rw [edgeFinset_deleteEdges, card_sdiff_of_subset hS] at he
  have := hF.card_edgeFinset
  have := card_le_card hS
  omega

theorem card_others_cut (hF : F.IsTree) (hS : S ⊆ F.edgeFinset) (u : V) :
    (others (F.deleteEdges ↑S) u).card = S.card := by
  rw [others, card_erase_of_mem (block_mem ..), card_blocks_cut hF hS, Nat.add_sub_cancel]

omit [Fintype V] in
theorem mon_as_monomial (t : Finset (Finset V)) :
    mon t = monomial (∑ d ∈ t, Finsupp.single d.card 1) 1 := by
  rw [monomial_sum_one]
  rfl

omit [Fintype V] in
theorem coeff_mon_zero (t : Finset (Finset V)) (d : ℕ →₀ ℕ) (h : t.card ≠ d.degree) :
    (mon t).coeff d = 0 := by
  rw [mon_as_monomial, coeff_monomial]
  apply ite_eq_right
  intro he
  have := congrArg Finsupp.degree he
  exact h (by simpa [Finsupp.degree_single] using this)

theorem sum_singletons {α : Type} (E : Finset α) (f : Finset α → ℚ)
    (hz : ∀ A ⊆ E, A.card ≠ 1 → f A = 0) :
    ∑ A ∈ E.powerset, f A = ∑ e ∈ E, f {e} := by
  calc
    _ = ∑ A ∈ E.powerset.filter (fun A => A.card = 1), f A := by
      symm
      exact sum_subset (filter_subset ..) fun A hA h =>
        hz A (mem_powerset.mp hA) fun hc => h (mem_filter.mpr ⟨hA, hc⟩)
    _ = _ := by
      symm
      refine sum_bij (fun e _ => {e}) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro e he
        simp [he]
      · intro e _ e' _ h
        simpa using h
      intro A hA
      obtain ⟨hs, hc⟩ := mem_filter.mp hA
      obtain ⟨e, rfl⟩ := card_eq_one.mp hc
      exact ⟨e, singleton_subset_iff.mp (mem_powerset.mp hs), rfl⟩

theorem pair_eq {r s j n : ℕ} (h : r + s = n) (hj : 2 * j ≤ n) :
    Finsupp.single r 1 + Finsupp.single s 1 =
      (Finsupp.single j 1 + Finsupp.single (n - j) 1 : ℕ →₀ ℕ) ↔ j = min r s := by
  constructor
  · intro he
    have hv := Finsupp.ext_iff.mp he j
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hv
    split_ifs at hv <;> omega
  intro he
  rcases le_total r s with h' | h'
  · rw [min_eq_left h'] at he
    rw [he, show n - r = s by omega]
  rw [min_eq_right h'] at he
  rw [he, show n - s = r by omega, add_comm]

theorem coeff_single_cut {e : Sym2 V} (hF : F.IsTree) (he : e ∈ F.edgeSet)
    {j : ℕ} (hj : 2 * j ≤ Fintype.card V) :
    (mon (blocks (F.deleteEdges {e}))).coeff
      (Finsupp.single j 1 + Finsupp.single (Fintype.card V - j) 1) =
      if j = split F e then 1 else 0 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy := F.mem_edgeSet.mp he
    rw [blocks_pair hF hxy, mon_as_monomial,
      sum_insert (by simpa using branches_ne hF hxy), sum_singleton, coeff_monomial]
    exact if_congr (pair_eq (branch_add hF hxy) hj) rfl rfl

/-- Includes a possible bisection, whose coefficient counts the edge once. -/
theorem coeff_cutU_pair (hF : F.IsTree) {j : ℕ} (hj : 2 * j ≤ Fintype.card V) :
    (cutU F).coeff (Finsupp.single j 1 + Finsupp.single (Fintype.card V - j) 1) =
      ((splits F).count j : ℚ) := by
  rw [cutU, MvPolynomial.coeff_sum, sum_singletons, count_splits, ← sum_boole]
  · refine sum_congr rfl fun e he => ?_
    rw [Finset.coe_singleton]
    exact coeff_single_cut hF (mem_edgeFinset.mp he) hj
  intro A hA h
  apply coeff_mon_zero
  rw [card_blocks_cut hF hA, map_add, Finsupp.degree_single, Finsupp.degree_single]
  omega

theorem twice_le_of_mem (hF : F.IsTree) {j : ℕ} (hj : j ∈ splits F) :
    2 * j ≤ Fintype.card V := by
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hj
  have he' := mem_edgeFinset.mp (show e ∈ F.edgeFinset from he)
  induction e using Sym2.inductionOn with
  | _ x y =>
    have := branch_add hF (F.mem_edgeSet.mp he')
    rw [split_mk]
    omega

theorem card_eq (_hF : F.IsTree) (_hG : G.IsTree) (h : cutU F = cutU G) :
    Fintype.card V = Fintype.card W := NW.card_eq_of_cutU_eq h

theorem splits_eq (hF : F.IsTree) (hG : G.IsTree) (h : cutU F = cutU G) :
    splits F = splits G := by
  have hn := card_eq hF hG h
  apply Multiset.ext.mpr
  intro j
  by_cases hj : 2 * j ≤ Fintype.card V
  · have hj' := hj.trans_eq hn
    apply Nat.cast_injective (R := ℚ)
    rw [← coeff_cutU_pair hF hj, ← coeff_cutU_pair hG hj', h, hn]
  have hj' : ¬ 2 * j ≤ Fintype.card W := by omega
  exact (Multiset.count_eq_zero.mpr (mt (twice_le_of_mem hF) hj)).trans
    (Multiset.count_eq_zero.mpr (mt (twice_le_of_mem hG) hj')).symm

theorem coeff_cutP_centroid (hF : F.IsTree) (ho : IsCentroid F u) (j : ℕ) :
    (cutP F u).coeff (Finsupp.single j 1) = ((splits F).count j : ℚ) := by
  rw [cutP, MvPolynomial.coeff_sum, sum_singletons, count_splits, ← sum_boole]
  · refine sum_congr rfl fun e he => ?_
    obtain ⟨x, y, hxy, rfl, hu⟩ := orient hF u (mem_edgeFinset.mp he)
    rw [Finset.coe_singleton, others_single hF hxy hu, outward_split hF ho hxy hu]
    simp [mon, p, eq_comm]
  intro A hA h
  apply coeff_mon_zero
  rw [card_others_cut hF hA, Finsupp.degree_single]
  exact h

end StanleyM3.Centroid
end

-- === StanleyM3.Centroid.Window ===
section
/-! The graph-theoretic part of the centroid interval lemma. In a tree rooted
at a centroid, the order multiset of its proper descendants is exactly the
graph's single-edge split multiset. -/
namespace StanleyM3.Centroid

open SimpleGraph Cuts RTree
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] {F : SimpleGraph V} {G : SimpleGraph W}
variable {u : V} {x y z : RTree}

/-- The branch sizes needed in the comparison, including multiplicities.
The parameter c is zero when no strictly smaller split occurs. -/
structure Bounds (x : RTree) (a m c : ℕ) : Prop where
  le : ∀ z ∈ x.children, z.order ≤ a
  count : (x.children.filter (fun z => z.order = a)).card = m
  small : ∀ z ∈ x.children, z.order < a → z.order ≤ c
  grand : ∀ z ∈ x.children, ∀ w ∈ z.children, w.order ≤ c

theorem descendants_splits (ho : IsCentroid F u) (hx : Represents F u x) :
    (descendants x).map order = splits F := by
  apply Multiset.ext.mpr
  intro j
  apply Nat.cast_injective (R := ℚ)
  rw [← coeff_P, ← hx.agrees.2.2.1, coeff_cutP_centroid hx.agrees.1 ho]

theorem order_mem (hs : (descendants x).map order = splits F) (hz : z ∈ descendants x) :
    z.order ∈ splits F :=
  hs ▸ Multiset.mem_map.mpr ⟨z, hz, rfl⟩

theorem order_le (hs : (descendants x).map order = splits F) (hz : z ∈ descendants x) :
    z.order ≤ a F := Multiset.le_sup (order_mem hs hz)

theorem smaller_le {j : ℕ} (hj : j ∈ splits F) (h : j < a F) : j ≤ c F :=
  Multiset.le_sup (Multiset.mem_filter.mpr ⟨hj, h⟩)

theorem child_count (hs : (descendants x).map order = splits F) :
    (x.children.filter (fun z => z.order = a F)).card = m F := by
  have hn : a F ∉ (x.children.bind descendants).map order := by
    intro ha
    obtain ⟨w, hw, he⟩ := Multiset.mem_map.mp ha
    obtain ⟨v, hv, hw⟩ := Multiset.mem_bind.mp hw
    exact ((descendant_lt hw).trans_le (order_le hs (child_mem hv))).ne he
  unfold m
  rw [← hs, descendants_eq, Multiset.map_add, Multiset.count_add,
    Multiset.count_eq_zero.mpr hn, add_zero, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr (fun _ _ => eq_comm))

theorem centroid_bounds (ho : IsCentroid F u) (hx : Represents F u x) :
    Bounds x (a F) (m F) (c F) := by
  have hs := descendants_splits ho hx
  refine ⟨fun _ hz => order_le hs (child_mem hz), child_count hs,
    fun _ hz => smaller_le (order_mem hs (child_mem hz)), ?_⟩
  intro z hz w hw
  exact smaller_le (order_mem hs (below_child hz (child_mem hw)))
    ((child_lt hw).trans_le (order_le hs (child_mem hz)))

theorem parameters_eq (hF : F.IsTree) (hG : G.IsTree) (hU : cutU F = cutU G) :
    a F = a G ∧ m F = m G ∧ c F = c G := by
  have hs := splits_eq hF hG hU
  have ha : a F = a G := congrArg Multiset.sup hs
  refine ⟨ha, by rw [m, hs, ha]; rfl, ?_⟩
  unfold c
  congr 1
  rw [hs]
  exact Multiset.filter_congr fun _ _ => by rw [ha]

/-- Root the two graphs at their respective unique centroids. -/
theorem comparison (hF : F.IsTree) (hG : G.IsTree) (hm : 3 ≤ m F) (hU : cutU F = cutU G) :
    ∃ (u : V) (v : W) (x y : RTree),
      IsCentroid F u ∧ IsCentroid G v ∧
      Represents F u x ∧ Represents G v y ∧ x.order = y.order ∧ x.U = y.U ∧
      Bounds x (a F) (m F) (c F) ∧ Bounds y (a F) (m F) (c F) := by
  obtain ⟨ha, hm', hc⟩ := parameters_eq hF hG hU
  obtain ⟨u, hu, _⟩ := unique_centroid hF hm
  obtain ⟨v, hv, _⟩ := unique_centroid hG (hm.trans_eq hm')
  obtain ⟨x, hx⟩ := from_graph F u hF
  obtain ⟨y, hy⟩ := from_graph G v hG
  refine ⟨u, v, x, y, hu, hv, hx, hy, ?_, ?_, centroid_bounds hu hx, ?_⟩
  · rw [← hx.agrees.2.1, ← hy.agrees.2.1, card_eq hF hG hU]
  · rw [← hx.agrees.2.2.2, ← hy.agrees.2.2.2, hU]
  rw [ha, hm', hc]
  exact centroid_bounds hv hy

theorem window (hF : F.IsTree) (hG : G.IsTree) (hm : 3 ≤ m F) (hU : cutU F = cutU G) :
    ∃ (u : V) (v : W) (x y : RTree),
      Represents F u x ∧ Represents G v y ∧ x.order = y.order ∧ x.U = y.U ∧
      Bounds x (a F) (m F) (c F) ∧ Bounds y (a F) (m F) (c F) := by
  obtain ⟨u, v, x, y, _, _, h⟩ := comparison hF hG hm hU
  exact ⟨u, v, x, y, h⟩

end StanleyM3.Centroid
end

-- === StanleyM3.NW.Colorings ===
section
/-! ## Proper colourings and monochromatic constraints

Both sums start with the actual vertices of a finite graph. For a set
of equality constraints on edges, unrestricted assignments to connected
components count each admissible vertex colouring exactly once. -/
namespace StanleyM3.NW
open SimpleGraph Finset Cuts
open scoped Classical
variable {V α A : Type} [Fintype V] [Fintype α] [CommSemiring A]
variable {G : SimpleGraph V}

/-- A bad edge is an unordered pair with equal colours at its endpoints. -/
def bad (f : V → α) (e : Sym2 V) : Prop := (Sym2.map f e).IsDiag

omit [Fintype V] [Fintype α] in
@[simp] theorem bad_pair (f : V → α) (u v : V) : bad f s(u,v) ↔ f u = f v := Iff.rfl

/-- Weighted generating function of Mathlib proper colourings. -/
def coloringSum (G : SimpleGraph V) (x : α → A) : A :=
  ∑ c : G.Coloring α, ∏ v, x (c v)

theorem coloringSum_eq (G : SimpleGraph V) (x : α → A) :
    coloringSum G x = ∑ f : V → α,
      if ∀ e ∈ G.edgeFinset, ¬bad f e then ∏ v, x (f v) else 0 := by
  rw [← sum_filter,coloringSum]
  refine sum_bij (fun c _ => ⇑c) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro e he
    induction e using Sym2.inductionOn with
    | _ v w => exact c.valid (G.mem_edgeSet.mp (mem_edgeFinset.mp he))
  · intro a _ b _ hab
    exact DFunLike.coe_injective hab
  · intro f hf
    have h := (mem_filter.mp hf).2
    exact ⟨Coloring.mk f (fun {v w} hvw =>
      h s(v,w) (mem_edgeFinset.mpr (G.mem_edgeSet.mpr hvw))),mem_univ _,rfl⟩

omit [Fintype α] in
theorem constant_on_reachable {f : V → α} (h : ∀ e ∈ G.edgeFinset, bad f e)
    {u v : V} (hr : G.Reachable u v) : f u = f v := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | @tail a b _ he ih =>
    exact ih.trans (h s(a,b) (mem_edgeFinset.mpr (G.mem_edgeSet.mpr he)))

omit [Fintype α] in
theorem constant_on_edges (a : ↥(blocks G) → α) :
    ∀ e ∈ G.edgeFinset, bad (a ∘ part G) e := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact congrArg a (part_eq.mpr (G.mem_edgeSet.mp (mem_edgeFinset.mp he)).reachable)

omit [Fintype α] in
theorem color_weight (a : ↥(blocks G) → α) (x : α → A) :
    (∏ c, x (a c) ^ c.val.card) = ∏ v, x ((a ∘ part G) v) := by
  refine Eq.trans ?_ (Finset.prod_fiberwise' univ (part G) (fun c => x (a c)))
  exact prod_congr rfl fun c _ => by rw [part_fiber,prod_const]

/-- A separate colour is chosen for every component, including isolated
vertices and distinct components of the same size. -/
theorem constrainedSum_eq (G : SimpleGraph V) (x : α → A) :
    (∑ f : V → α, if ∀ e ∈ G.edgeFinset, bad f e then ∏ v, x (f v) else 0) =
      ∏ c ∈ blocks G, ∑ i : α, x i ^ c.card := by
  have he : (∏ c ∈ blocks G, ∑ i : α, x i ^ c.card) =
      ∏ c : ↥(blocks G), ∑ i : α, x i ^ c.val.card :=
    (prod_attach (blocks G) (fun c => ∑ i : α, x i ^ c.card)).symm
  rw [he,Fintype.prod_sum,← sum_filter]
  symm
  refine sum_bij (fun a _ => a ∘ part G)
    (fun a _ => mem_filter.mpr ⟨mem_univ _,constant_on_edges a⟩) ?_ ?_
    (fun a _ => color_weight a x)
  · intro a _ b _ hab
    exact (part_surjective G).injective_comp_right hab
  · intro f hf
    obtain ⟨pick,hpick⟩ := (part_surjective G).hasRightInverse
    refine ⟨f ∘ pick,mem_univ _,?_⟩
    funext v
    exact constant_on_reachable (mem_filter.mp hf).2 (part_eq.mp (hpick (part G v)))

variable {B : Type} [CommRing B]

/-- Inclusion-exclusion indexed by the *deleted* sets. Members of the
complementary sets are the events imposed simultaneously. -/
theorem inclusion_exclusion {E : Type} [Fintype E] [DecidableEq E] (s : Finset E) (P : E → Prop) (a : B) :
    (if ∀ e ∈ s, ¬ P e then a else 0) =
      ∑ S ∈ s.powerset, (-1) ^ (s \ S).card *
        (if ∀ e ∈ s \ S, P e then a else 0) := by
  have hp (e : E) : (if ¬ P e then (1 : B) else 0) =
      1 + -(if P e then (1 : B) else 0) := by
    by_cases h : P e <;> simp [h]
  have he : (if ∀ e ∈ s, ¬ P e then a else 0) =
      (∏ e ∈ s, if ¬ P e then (1 : B) else 0) * a := by
    rw [Finset.prod_boole,ite_mul,one_mul,zero_mul]
    congr
  rw [he]
  simp_rw [hp]
  rw [Finset.prod_add,Finset.sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_const_one,one_mul,Finset.prod_neg,Finset.prod_boole,
    mul_assoc,ite_mul,one_mul,zero_mul]
  congr

/-- Stanley's power-sum expansion, for every finite simple graph.
The exponent counts edges remaining after each deletion. -/
theorem coloringSum_expansion (G : SimpleGraph V) (x : α → B) :
    coloringSum G x =
      ∑ S ∈ G.edgeFinset.powerset, (-1) ^ (G.deleteEdges ↑S).edgeFinset.card *
        ∏ c ∈ blocks (G.deleteEdges ↑S), ∑ i : α, x i ^ c.card := by
  rw [coloringSum_eq]
  refine Eq.trans (sum_congr rfl fun f _ => inclusion_exclusion G.edgeFinset (bad f) (∏ v, x (f v))) ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← constrainedSum_eq,Finset.mul_sum]
  simp only [edgeFinset_deleteEdges]

end StanleyM3.NW
end

-- === StanleyM3.NW.Main ===
section
/-! ## The chromatic symmetric function and the cut polynomial

We use all finite palettes, with the variable indexed by `i : Fin k`
representing colour `i+1`. For a finite graph each colouring by positive
integers occurs in a finite palette, and each monomial involves finitely
many colours. Hence these finite specializations encode the ordinary
chromatic symmetric function coefficient by coefficient.

For forests every spanning subgraph has |E| = |V| − number of components.
Consequently the same involution on the power-sum variables implements
the inclusion-exclusion signs for every order of the graph. -/
namespace StanleyM3.NW
open SimpleGraph Finset Cuts
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The ordinary chromatic symmetric function as its full family of
finite truncations. The summation is over proper graph colourings. -/
def X (G : SimpleGraph V) (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  coloringSum G (fun i : Fin k => MvPolynomial.X i)

theorem X_apply (G : SimpleGraph V) (k : ℕ) :
    X G k = ∑ c : G.Coloring (Fin k), ∏ v, MvPolynomial.X (c v) := rfl

/-- For positive j the sign is (-1)^(j−1). Using j+1 avoids subtraction
and extends the involution to the ambient polynomial ring. -/
def twist : R →ₐ[ℚ] R :=
  MvPolynomial.aeval fun j => (-1) ^ (j + 1) * p j

@[simp] theorem twist_p (j : ℕ) : twist (p j) = (-1) ^ (j + 1) * p j :=
  MvPolynomial.aeval_X _ _

theorem twist_twice (F : R) : twist (twist F) = F := by
  have he : twist.comp twist = AlgHom.id ℚ R := by
    ext j : 1
    change twist (twist (p j)) = p j
    rw [twist_p,map_mul,map_pow,map_neg,map_one,twist_p,← mul_assoc,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  exact DFunLike.congr_fun he F

theorem twist_mon (h : G.IsAcyclic) :
    twist (mon (blocks G)) = (-1) ^ G.edgeFinset.card * mon (blocks G) := by
  unfold mon
  rw [map_prod]
  simp_rw [twist_p]
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,sum_add_distrib,size_blocks,sum_const,
    smul_eq_mul,mul_one,← card_edges_add_card_blocks h,add_assoc,pow_add,pow_add,
    ← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]

/-- Uniform substitution formula for any finite palette and rational algebra. -/
theorem coloringSum_eq_cutU {α B : Type} [Fintype α] [CommRing B] [Algebra ℚ B]
    (h : G.IsAcyclic) (x : α → B) :
    coloringSum G x = MvPolynomial.aeval (fun j => ∑ i, x i ^ j) (twist (cutU G)) := by
  rw [coloringSum_expansion,cutU,map_sum,map_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [twist_mon (h.anti (G.deleteEdges_le ↑S)),map_mul,map_pow,map_neg,map_one,mon,map_prod]
  simp only [p,MvPolynomial.aeval_X]
  congr
  exact Subsingleton.elim _ _

theorem X_eq_powerSums (h : G.IsAcyclic) (k : ℕ) :
    X G k = powerSums k (twist (cutU G)) :=
  coloringSum_eq_cutU h (fun i : Fin k => MvPolynomial.X i)

/-- The equivalence also holds for disconnected forests, including the empty graph. -/
theorem X_eq_iff_cutU_eq_of_isAcyclic (hG : G.IsAcyclic) (hH : H.IsAcyclic) :
    X G = X H ↔ cutU G = cutU H := by
  constructor
  · intro h
    have he : twist (cutU G) = twist (cutU H) := by
      apply powerSums_injective
      intro k
      rw [← X_eq_powerSums hG,← X_eq_powerSums hH,h]
    rw [← twist_twice (cutU G),← twist_twice (cutU H),he]
  · intro h
    funext k
    rw [X_eq_powerSums hG,X_eq_powerSums hH,h]

/-- Cut data and ordinary chromatic symmetric functions of finite simple
trees determine one another, even across different vertex types. -/
theorem X_eq_iff_cutU_eq (hG : G.IsTree) (hH : H.IsTree) :
    X G = X H ↔ cutU G = cutU H :=
  X_eq_iff_cutU_eq_of_isAcyclic hG.isAcyclic hH.isAcyclic

theorem card_eq_of_X_eq (hG : G.IsTree) (hH : H.IsTree) (h : X G = X H) :
    Fintype.card V = Fintype.card W :=
  card_eq_of_cutU_eq ((X_eq_iff_cutU_eq hG hH).mp h)

end StanleyM3.NW
end

-- === StanleyM3.M3.Comparison ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open SimpleGraph Cuts
open scoped Classical

/-- Counterexample data. The strict second maximum gives the two upper bounds. -/
structure Comparison (a m s c : ℕ) (l h u v : Multiset RTree) : Prop extends Pair a m s l h u v where
  smaller : c < a
  small : ∀ z ∈ u+v, z.order ≤ c
  child : ∀ z ∈ l+h, ∀ w ∈ z.children, w.order ≤ c

theorem Comparison.swap (q : Comparison a m s c l h u v) : Comparison a m s c h l v u :=
  ⟨q.toPair.swap,q.smaller, by rw [add_comm];exact q.small, by rw [add_comm];exact q.child⟩

theorem Pair.node_ne (q : Pair a m s l h u v) : node (l+u) ≠ node (h+v) :=
  fun e => q.diff (by simpa using congrArg children e)

theorem Comparison.K_bound (q : Comparison a m s c l h u v) :
    (Connected.K l h u v).natDegree < c := by
  refine Connected.degree_lt q.maximal q.child q.small q.eqU ?_ q.node_ne
  rw [P_node,P_node,forest_add,forest_add]
  have := q.three
  have : a ≤ (m-1)*a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ m-1 by omega)
  exact q.interval a (by omega)

theorem Comparison.lt_of_common (q : Comparison a m s c l h u v) (e : u = v) : s < c := by
  rw [← q.totL]
  exact Connected.common_total_lt (congrArg forest e) q.node_ne q.K_bound

theorem split_lists (b : Centroid.Bounds x a m c) :
    ∃ l u : Multiset RTree, x.children = l + u ∧ l.card = m ∧
      (∀ z ∈ l, z.order = a) ∧ (∀ z ∈ u, z.order < a) ∧
      (∀ z ∈ u, z.order ≤ c) ∧ (∀ z ∈ l, ∀ w ∈ z.children, w.order ≤ c) := by
  let p := fun z : RTree => z.order = a
  refine ⟨x.children.filter p, x.children.filter (fun z => ¬ p z),
    (Multiset.filter_add_not p _).symm, b.count, fun z hz => (Multiset.mem_filter.mp hz).2,
    ?_,?_,fun z hz => b.grand z (Multiset.mem_filter.mp hz).1⟩
  · intro z hz
    obtain ⟨h,h'⟩ := Multiset.mem_filter.mp hz
    exact lt_of_le_of_ne (b.le _ h) h'
  intro z hz
  obtain ⟨h,h'⟩ := Multiset.mem_filter.mp hz
  exact b.small _ h (lt_of_le_of_ne (b.le _ h) h')

variable {V W : Type} [Fintype V] [Fintype W] {T : SimpleGraph V} {T' : SimpleGraph W}

/-- No equality of orders or a choice of centroids is assumed. -/
theorem reduce_graphs (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T)
    (he : NW.X T = NW.X T') (hne : ¬ Nonempty (T ≃g T')) :
    ∃ l h u v : Multiset RTree,
      Comparison (Centroid.a T) (Centroid.m T) (Fintype.card V - Centroid.m T*Centroid.a T - 1)
        (Centroid.c T) l h u v := by
  obtain ⟨o,o',x,y,hx,hy,ho,hU,b,b'⟩ :=
    Centroid.window hT hT' hm ((NW.X_eq_iff_cutU_eq hT hT').mp he)
  obtain ⟨l,u,el,cl,hl,hu,hc,hg⟩ := split_lists b
  obtain ⟨h,v,eh,ch,hh,hv,hc',hg'⟩ := split_lists b'
  have ex : node (l+u) = x := by rw [← el,node_children]
  have ey : node (h+v) = y := by rw [← eh,node_children]
  have xx := hx.agrees.2.1
  have yy := xx.trans ho
  rw [← ex,order_node,total_add,total_equal hl,cl] at xx
  rw [← ey,order_node,total_add,total_equal hh,ch] at yy
  refine ⟨l,h,u,v,⟨⟨Centroid.a_pos hT hm,hm,cl,ch,hl,hh,hu,hv,by omega,by omega,
    by rwa [ex,ey],?_⟩,Centroid.c_lt hT hm,?_,?_⟩⟩
  · intro e
    have hxy : x = y := ex.symm.trans ((congrArg node e).trans ey)
    rw [← hxy] at hy
    exact hne ⟨(hx.iso hy).choose⟩
  · intro z hz; exact (Multiset.mem_add.mp hz).elim (hc _) (hc' _)
  intro z hz; exact (Multiset.mem_add.mp hz).elim (hg _) (hg' _)

theorem Pair.m_lt (q : Pair a m s l h u v) : m < a := by
  have he := q.terminal (k:=1) (fun x _ y _ i hi => by
    rw [show i=0 by omega,P_zero,P_zero])
  simpa using he

theorem large_m (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T)
    (ha : Centroid.a T ≤ Centroid.m T) (he : NW.X T = NW.X T') : Nonempty (T ≃g T') := by
  by_contra hne
  obtain ⟨_,_,_,_,q⟩ := reduce_graphs hT hT' hm he hne
  exact q.m_lt.not_ge ha

end StanleyM3.M3
end

-- === StanleyM3.M3.Tangent ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self)

theorem Agree.pd (h : Agree n F G) (r : ℕ) :
    Agree (n-r) (pderiv r F) (pderiv r G) := by
  intro i hi
  have e := congrArg (pderiv r) (h (i+r) (by omega))
  rwa [Connected.pderiv_layer,Connected.pderiv_layer,ite_eq_left (by omega),
    ite_eq_left (by omega),Nat.add_sub_cancel] at e

theorem Agree.vanish_mul (h : Agree n F 0) (g : Agree m G 0) :
    Agree (n+m) (F*G) 0 := by
  simp only [agree_iff,sub_zero] at *
  rw [map_mul,pow_add]
  exact mul_dvd_mul h g

theorem Agree.vanish_left (h : Agree n F 0) (G : R) : Agree n (F*G) 0 := by
  simpa using h.mul (Agree.refl _ G)

theorem Agree.vanish_right (h : Agree n F 0) (G : R) : Agree n (G*F) 0 := by
  rw [mul_comm]; exact h.vanish_left G

theorem Agree.vanish_add (h : Agree n F 0) (g : Agree n G 0) : Agree n (F+G) 0 := by
  simpa using h.add g

theorem Agree.vanish_neg (h : Agree n F 0) : Agree n (-F) 0 := by
  simpa using (Agree.refl n 0).sub h

theorem mul_vanish (h : Agree n F 0) (g : Agree m A B) :
    Agree (n+m) (F*A) (F*B) := by
  rw [← agree_sub,← mul_sub]
  exact h.vanish_mul (agree_sub.mpr g)

/-- Logarithmic derivative with a prescribed constant term, expressed
without inverting the polynomial. -/
def Tangent (r n b : ℕ) (F : R) := Agree n F 0 ∧ Agree (n+1) (pderiv r F) (b • F)

theorem Tangent.mul (h : Tangent r n i F) (g : Tangent r m j G) :
    Tangent r (n+m) (i+j) (F*G) := by
  have hl := mul_vanish g.1 h.2
  have hr := mul_vanish h.1 g.2
  rw [mul_comm G,mul_comm G (i • F),show m+(n+1) = n+m+1 by omega] at hl
  rw [show n+(m+1) = n+m+1 by omega] at hr
  refine ⟨h.1.vanish_mul g.1,?_⟩
  rw [pderiv_mul,add_smul,← smul_mul_assoc,← mul_smul_comm]
  exact hl.add hr

theorem Tangent.product {ι : Type} {s : Multiset ι} {f : ι → R} {n b : ι → ℕ}
    (h : ∀ i ∈ s, Tangent r (n i) (b i) (f i)) :
    Tangent r (s.map n).sum (s.map b).sum (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero,Multiset.sum_zero,Multiset.prod_zero,Tangent,
      MvPolynomial.pderiv_one,zero_smul]
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,Agree.refl _ _⟩
  | cons i s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem Tangent.zero (h : Tangent r n i F) (hs : Starts n F)
    (hv : Agree (n+1) (pderiv r F) 0) : i = 0 := by
  have e := agree_zero.mp (h.2.symm.trans hv) n (by omega)
  rw [layer,nsmul_eq_mul,map_mul,map_natCast,Polynomial.coeff_natCast_mul] at e
  exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hs.2)

theorem derivative_power (h : Agree 1 (pderiv r A) 0) (n : ℕ) :
    Agree 1 (pderiv r (A^n)) 0 := by
  induction n with
  | zero => rw [pow_zero,MvPolynomial.pderiv_one]; exact Agree.refl _ _
  | succ n ih =>
    rw [pow_succ,pderiv_mul]
    exact (ih.vanish_left _).vanish_add (h.vanish_right _)

end StanleyM3.M3
end

-- === StanleyM3.M3.DeriveRoot ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne)
open Connected (pderiv_Q_short pderiv_forest pderiv_P)

theorem layer_pure_zero (h : Pure n F) (hi : i ≠ n) : layer F i = 0 := by
  rw [layer,h,coeff_C_mul_X_pow,ite_eq_right hi]

theorem layers_agree (h : Agree n F 0) (hi : i < n) : layer F i = 0 :=
  agree_zero.mp h _ hi

theorem tail_mark (hx : x.order = a) (hd : 0 < d) (hl : d < a)
    (hc : ∀ z ∈ x.children, z.order < a-d) :
    pderiv (a-d) (tailQ x) = layer x.P d := by
  subst a
  rw [tailQ,map_sub,p,pderiv_X_of_ne (by omega),sub_zero,pderiv_Q_short hl hc]

theorem tail_tangent (hx : x.order = a) (hy : y.order = a) (hne : x ≠ y)
    (hd : 0 < d) (hl : d < a)
    (hc : ∀ z ∈ x.children, z.order < a-d) (hc' : ∀ z ∈ y.children, z.order < a-d)
    (h : Agree d x.P y.P) :
    Tangent (a-d) (rho x y) (if rho x y = d then 1 else 0) (tailQ y-tailQ x) := by
  have hs := rho_start hx hy hne
  refine ⟨hs.1,?_⟩
  rw [map_sub,tail_mark hy hd hl hc',tail_mark hx hd hl hc,
    ← show layer (y.P-x.P) d = layer y.P d - layer x.P d by simp [layer]]
  have hu := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun e => hne (P_injective e.symm)))
  have hu' : Starts (rho x y) (y.P-x.P) := hu
  have hv : d ≤ rho x y := (agree_sub.mpr h.symm).le_first hu.ne
  split
  · rename_i he
    rw [one_smul]
    apply Agree.trans _ ((((tail_prefix hy).sub (tail_prefix hx)).symm).mono (rho_lt hx hy hne))
    rw [he] at hu' ⊢
    intro i hi
    rw [layer,layer_pure,coeff_C_mul_X_pow]
    split
    · subst i; rfl
    exact (layers_agree hu'.1 (by omega)).symm
  · rw [zero_smul,layers_agree hu'.1 (by omega)]
    exact Agree.refl _ _

theorem eval_derivative {f : R[X]} (hd : f.natDegree ≤ m) (hA : Agree 1 (pderiv r A) 0)
    (hf : ∀ j ≤ m, Agree e (f.coeff j) 0)
    (hg : ∀ j ≤ m, Agree (e+1) (pderiv r (f.coeff j)) 0) :
    Agree (e+1) (pderiv r (f.eval A)) 0 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),map_sum]
  apply agree_sum_zero
  intro j hj
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [pderiv_mul]
  exact ((hg j h).vanish_left _).vanish_add ((hf j h).vanish_mul (derivative_power hA j))

theorem deriv_smaller (ha : ∀ x ∈ l, x.order = a)
    (hc : ∀ x ∈ l, ∀ z ∈ x.children, z.order < r) (hr : r < a) :
    pderiv r (l.map tailQ).sum = pderiv r (l.map U).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,
      map_add,map_add,ih (fun y hy => ha y (by simp [hy])) (fun y hy => hc y (by simp [hy])),
      tailQ,map_sub,Q_eq,map_add,pderiv_P (hc x (by simp)),zero_add,p,ha x (by simp),
      pderiv_X_of_ne hr.ne',sub_zero]

end StanleyM3.M3
end

-- === StanleyM3.M3.Columns ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul)
open Connected (pderiv_forest)

def delta (l h u v : Multiset RTree) : R := forest l*forest u - forest h*forest v
def col (a : ℕ) (l h u v : Multiset RTree) (j : ℕ) : R := (mark a (delta l h u v)).coeff j

theorem Pair.degree (q : Pair a m s l h u v) :
    (mark a (delta l h u v)).natDegree ≤ m := by
  rw [delta,map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((marked_degree q.left q.smallL).trans_eq q.lenL)
    ((marked_degree q.right q.smallR).trans_eq q.lenR))

theorem Pair.col_low (q : Pair a m s l h u v) (j : ℕ) :
    Agree ((m-1)*a+s+1 - a*j) (col a l h u v j) 0 := by
  have e := (agree_sub.mpr q.interval).marked a j
  rw [map_zero,coeff_zero] at e
  exact e

theorem Pair.col_high (q : Pair a m s l h u v) (hi : m*a+s < i+a*j) :
    layer (col a l h u v j) i = 0 := by
  apply coeff_bound _ hi
  rw [delta,← forest_add,← forest_add,map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((forest_bound _).1.trans_eq q.size) ((forest_bound _).1.trans_eq q.swap.size))

theorem Pair.col_top (q : Pair a m s l h u v) :
    col a l h u v m = forest u - forest v := by
  have h₁ := marked_top q.left
  have h₂ := marked_top q.right
  rw [q.lenL] at h₁
  rw [q.lenR] at h₂
  rw [col,delta,map_sub,coeff_sub,marked_product q.smallL,marked_product q.smallR,h₁,h₂,
    one_mul,one_mul]

theorem Pair.col_second (q : Pair a m s l h u v) :
    col a l h u v (m-1) = (l.map tailQ).sum * forest u - (h.map tailQ).sum * forest v := by
  have hm := q.three
  have h₁ := marked_second q.left (by rw [q.lenL];omega)
  have h₂ := marked_second q.right (by rw [q.lenR];omega)
  rw [q.lenL] at h₁
  rw [q.lenR] at h₂
  rw [col,delta,map_sub,coeff_sub,marked_product q.smallL,marked_product q.smallR,h₁,h₂]

theorem Pair.gap_small (q : Pair a m s l h u v) (he : u ≠ v) :
    gap l h u v < s ∧ Starts (gap l h u v) (forest u - forest v) := by
  unfold gap discrepancy
  rw [ite_eq_right he]
  exact ⟨(q.small_first he).2.1,starts (sub_ne_zero.mpr (q.small_first he).1)⟩

theorem Pair.col_gap (q : Pair a m s l h u v) (he : u ≠ v) (hj : j ≤ m) :
    Agree (gap l h u v) (col a l h u v j) 0 := by
  rcases hj.eq_or_lt with e|e
  · rw [e,q.col_top];exact (q.gap_small he).2.1
  have := (q.gap_small he).1
  have h₁ := Nat.mul_le_mul_left a (show j ≤ m-1 by omega)
  rw [mul_comm a (m-1)] at h₁
  exact (q.col_low j).mono (by omega)

theorem Pair.col_deriv (q : Pair a m s l h u v) (hj : j < m-1) (hr : r ≤ a) :
    Agree (s+1) (pderiv r (col a l h u v j)) 0 := by
  have e := (q.col_low j).pd r
  rw [map_zero] at e
  have hh := Nat.mul_le_mul_left a hj
  rw [mul_comm a (m-1),Nat.mul_succ] at hh
  exact e.mono (by omega)

theorem Pair.at_a (q : Pair a m s l h u v) :
    layer (node (l+u)).P a = layer (node (h+v)).P a := by
  rw [P_node,P_node,forest_add,forest_add]
  have := q.three
  have : a ≤ (m-1)*a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ m-1 by omega)
  exact q.interval a (by omega)

theorem Comparison.tail_deriv (q : Comparison a m s c l h u v) (hr : c < r) (hr' : r < a) :
    pderiv r (l.map tailQ).sum = pderiv r (h.map tailQ).sum := by
  have h₁ : ∀ x ∈ l+h, ∀ y ∈ x.children, y.order < r :=
    fun x hx y hy => (q.child x hx y hy).trans_lt hr
  have h₂ : ∀ x ∈ u+v, x.order < r := fun x hx => (q.small x hx).trans_lt hr
  rw [deriv_smaller q.left (fun x hx => h₁ x (by simp [hx])) hr',
    deriv_smaller q.right (fun x hx => h₁ x (by simp [hx])) hr']
  exact Connected.high_sum_U q.maximal h₁ h₂ q.at_a

theorem Comparison.col_tangent (q : Comparison a m s c l h u v) (he : u ≠ v)
    (hd : 0 < d) (hc : c < a-d) (hj : j ≤ m) :
    Agree (gap l h u v+1) (pderiv (a-d) (col a l h u v j)) 0 := by
  have h₁ : ∀ x ∈ u, x.order < a-d :=
    fun x hx => (q.small x (by simp [hx])).trans_lt hc
  have h₂ : ∀ x ∈ v, x.order < a-d :=
    fun x hx => (q.small x (by simp [hx])).trans_lt hc
  rcases hj.eq_or_lt with e|e
  · rw [e,q.col_top,map_sub,pderiv_forest h₁,pderiv_forest h₂,sub_self]
    exact Agree.refl _ _
  by_cases hh : j = m-1
  · rw [hh,q.col_second,map_sub,pderiv_mul,pderiv_mul,pderiv_forest h₁,pderiv_forest h₂,
      mul_zero,mul_zero,add_zero,add_zero,q.tail_deriv hc (by omega),← mul_sub]
    have hp : Agree 1 (pderiv (a-d) (h.map tailQ).sum) 0 := by
      rw [map_multiset_sum,Multiset.map_map]
      suffices ∀ t : Multiset RTree, (∀ x ∈ t, x ∈ h) →
          Agree 1 (t.map (pderiv (a-d) ∘ tailQ)).sum 0 from this _ fun _ hx => hx
      intro t ht
      induction t using Multiset.induction_on with
      | empty => simp only [Multiset.map_zero,Multiset.sum_zero]; exact Agree.refl _ _
      | cons x t ih =>
        have hx := ht x (by simp)
        rw [Multiset.map_cons,Multiset.sum_cons,Function.comp_apply,tail_mark (q.right _ hx) hd
          (by omega) (fun z hz => (q.child x (by simp [hx]) z hz).trans_lt hc)]
        exact (agree_zero.mpr fun i hi => layer_pure_zero (layer_pure x.P d)
          (show i ≠ d by omega)).vanish_add (ih fun y hy => ht y (by simp [hy]))
    rw [mul_comm]
    exact (q.gap_small he).2.1.vanish_mul hp
  exact (q.col_deriv (j:=j) (by omega) (Nat.sub_le a d)).mono (Nat.succ_le_succ
    (q.gap_small he).1.le)

end StanleyM3.M3
end

end
