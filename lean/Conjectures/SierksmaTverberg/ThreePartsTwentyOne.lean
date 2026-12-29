import Mathlib
import Conjectures.SierksmaTverberg.ThreePartsContractionLowerBounds

open KTGeom Finset

namespace TT21
open scoped Classical
noncomputable section
abbrev Q := Word 5
abbrev I := X 5
variable {C : Type} [Fintype C] {s : C → ℤ} {v : C → Q}

lemma spare (h : Law s v) (hc : Fintype.card C = 20) (a b : I) (hab : a ≠ b) :
    (univ.filter fun j => v j a = v j b).card ≤ 6 := by
  obtain ⟨e,he⟩ := ElevenGeom.exists_nearest (I:=X 4) v (by rw [cards,cards])
  have hh := baseCase (contract e h)
  rw [Fintype.card_coe] at hh
  have hb := hh.trans (he a b hab)
  have hp := card_filter_add_card_filter_not (s := (univ : Finset C)) (fun j => v j a = v j b)
  rw [card_univ,hc] at hp
  have he : (univ.filter fun j => v j a = v j b).card + ElevenGeom.gap v a b = 20 := hp
  have hh' : 14 ≤ ElevenGeom.gap v a b := hb
  exact Nat.le_of_add_le_add_right (show (univ.filter fun j => v j a = v j b).card + 14 ≤ 6 + 14 from (Nat.add_le_add le_rfl hh').trans he.le)

def Test {R : Type} [CommRing R] (f : Q → R) : Prop :=
  (∀ q i, ∑ c : K, f (Function.update q i c) = 0) ∧
  (∀ (q : Q) (c : K), f (fun i => q i + c) = f q) ∧ ∀ q, f (-q) = f q

lemma testW (e : Equiv.Perm I) (t : Finset (A 5)) (ht : (-1:K)^t.card = 1) :
    Test (W e t) := by
  refine ⟨W_bal e t,W_inv e t,?_⟩
  intro q
  have h (i : A 5) : diff e (-q) i = -1 * diff e q i := by
    simp only [diff,Pi.neg_apply]
    ring
  simp only [W,h,prod_mul_distrib,prod_const,ht,one_mul]

lemma lowerOn (h : Law s v) (D : Finset C) (u : C → ℤ) (w : C → Q)
    (hu : ∀ j, u j = 1 ∨ u j = -1)
    (eqn : ∀ {R : Type} [CommRing R] (f : Q → R), Test f →
      ∑ j ∈ D, (u j : R) * f (w j) = ∑ j, (s j : R) * f (v j)) : 20 ≤ D.card := by
  have hh : Law (fun j : ↥D => u j) (fun j : ↥D => w j) := by
    refine ⟨fun j => hu j,?_,?_,?_⟩
    · intro e t ht i hi
      rw [Finset.sum_coe_sort D (fun j => (u j : K) * W e t (w j))]
      exact (eqn _ (testW e t (ht.trans (by decide)))).trans (h.low e t ht i hi)
    · intro e
      have ht : (-1:K)^(univ : Finset (A 5)).card = 1 := by rw [card_univ,Fintype.card_fin]; decide
      rw [Finset.sum_coe_sort D (fun j => (u j : K) * W e univ (w j)),eqn _ (testW e univ ht)]
      exact h.high e
    · intro f hf hs
      have ht : Test f := ⟨hf,hs.1,fun q => by rw [hs.2]; norm_num⟩
      have he := eqn f ht
      simp only [Int.cast_id] at he
      rw [Finset.sum_coe_sort D (fun j => u j * f (w j)),he]
      exact h.reg f hf hs
  have hb : 20 ≤ Fintype.card ↥D := advance baseCase hh
  rwa [Fintype.card_coe] at hb

def turnQ (p : Q) (b : Bool) (c : K) : Q := fun i => (if b then -p i else p i) + c

lemma fixed {R : Type} [CommRing R] {f : Q → R} (hf : Test f) (p : Q) (b : Bool) (c : K) :
    f (turnQ p b c) = f p := by
  cases b
  · exact hf.2.1 p c
  · exact (hf.2.1 (-p) c).trans (hf.2.2 p)

lemma forbid (h : Law s v) (hc : Fintype.card C = 20) {a b : C} (hab : a ≠ b)
    {p q : Q} (hp : ∀ {R : Type} [CommRing R] (f : Q → R), Test f → f p = f (v a))
    (hq : ∀ {R : Type} [CommRing R] (f : Q → R), Test f → f q = f (v b)) :
    (p = q → s a = s b) ∧ (∀ i, (∀ x, x ≠ i → p x = q x) → p i ≠ q i → s a ≠ s b) := by
  let D := (univ : Finset C).erase b
  have ha : a ∈ D := mem_erase.mpr ⟨hab,mem_univ _⟩
  have hd : D.card = 19 := by simp [D,card_erase_of_mem,hc]
  have split {R : Type} [CommRing R] (f : Q → R) (hf : Test f) :
      ∑ j, (s j : R) * f (v j) = (s b : R) * f q + ((s a : R) * f p + ∑ j ∈ D.erase a, (s j : R) * f (v j)) := by
    rw [hp f hf,hq f hf,add_sum_erase D (fun j => (s j : R) * f (v j)) ha]
    exact (add_sum_erase _ (fun j => (s j : R) * f (v j)) (mem_univ b)).symm
  constructor
  · intro he
    by_contra hn
    have hs : s b = -s a := by rcases h.unit a with h1|h1 <;> rcases h.unit b with h2|h2 <;> omega
    have hb := lowerOn h (D.erase a) s v h.unit (by
      intro R _ f hf
      rw [split f hf,hs,he,Int.cast_neg]
      ring)
    rw [card_erase_of_mem ha,hd] at hb
    omega
  · intro i hi hn hs
    let r := Function.update p i (-p i - q i)
    let u := Function.update s a (-s a)
    let w := Function.update v a r
    have hu (j : C) : u j = 1 ∨ u j = -1 := by
      by_cases hj : j = a
      · subst j
        simp only [u,Function.update_self]
        rcases h.unit a with h1|h1 <;> omega
      · simpa [u,hj] using h.unit j
    have hb := lowerOn h D u w hu (by
      intro R _ f hf
      have hall : (univ : Finset K) = {p i,q i,-p i - q i} := by
        generalize p i = x, q i = y at hn ⊢
        revert x y
        decide
      have hne : q i ≠ -p i - q i ∧ p i ≠ -p i - q i := by
        generalize p i = x, q i = y at hn ⊢
        revert x y
        decide
      have he : Function.update p i (q i) = q := by
        funext x
        by_cases hx : x = i
        · subst x; simp
        · rw [Function.update_of_ne hx,hi x hx]
      have hz := hf.1 p i
      rw [hall,sum_insert (by simp [hn,hne.2]),sum_insert (by simp [hne.1]),sum_singleton,
        Function.update_eq_self,he] at hz
      change f p + (f q + f r) = 0 at hz
      have hr : f r = -(f p + f q) := by linear_combination hz
      rw [split f hf,← add_sum_erase D _ ha]
      have ht : ∑ j ∈ D.erase a, (u j : R) * f (w j) = ∑ j ∈ D.erase a, (s j : R) * f (v j) := by
        apply sum_congr rfl
        intro j hj
        simp [u,w,(mem_erase.mp hj).1]
      rw [ht,show u a = -s a by simp [u],show w a = r by simp [w],hr,Int.cast_neg,hs]
      ring)
    omega
end
end TT21

namespace TT21
abbrev Row := ℕ × ℕ × ℕ
abbrev Mat := Row × Row × Row

def tot (r : Row) := r.1 + r.2.1 + r.2.2
def pairs (n : ℕ) := n*n-n
def cost (r : Row) := pairs r.1 + pairs r.2.1 + pairs r.2.2
def cols (t : Mat) : Row := (t.1.1+t.2.1.1+t.2.2.1,t.1.2.1+t.2.1.2.1+t.2.2.2.1,t.1.2.2+t.2.1.2.2+t.2.2.2.2)
def rows (t : Mat) : Row := (tot t.1,tot t.2.1,tot t.2.2)
def diag (r : Row) : Mat := ((r.1,0,0),(0,r.2.1,0),(0,0,r.2.2))
def rot (r : Row) : Row := (r.2.1,r.2.2,r.1)
def revR (r : Row) : Row := (r.1,r.2.2,r.2.1)
def act (g : Row → Row) (t : Mat) : Mat := (g t.1,g t.2.1,g t.2.2)
def tr (t : Mat) := t.1.1 + t.2.1.2.1 + t.2.2.2.2
def six {B : Type} [Add B] (f : Mat → B) (t : Mat) :=
  f t + f (act rot t) + f (act rot (act rot t)) + f (act revR t) +
  f (act rot (act revR t)) + f (act rot (act rot (act revR t)))

def k0 (r : Row) : ℤ := 2^r.1 * (-1)^(r.2.1+r.2.2)
def k1 (r : Row) : ℤ := k0 r * ((r.2.2:ℤ)-r.2.1)
def k2 (r : Row) : ℤ := k0 r * (((r.2.2:ℤ)-r.2.1)^2-r.2.1-r.2.2)
def F (b : Bool) (x y z : Row) : ℤ :=
  if b then (12*k0 x+k2 x)*k0 y*k0 z + 2*k0 x*(k2 y*k0 z+k0 y*k2 z+k1 y*k1 z)
  else 2*k0 x*k0 y*k0 z
def raw (b : Bool) (t : Mat) := F b t.1 (rot t.2.1) (rot (rot t.2.2))
def H (b : Bool) := six (raw b)
def J (b : Bool) (t : Mat) : ℕ :=
  (if b then 1352 else 187)*cost t.1 + (if b then 1030 else 187)*(cost t.2.1+cost t.2.2)
def shape (b : Bool) : Row := if b then (5,4,4) else (5,5,3)
def floor21 (b : Bool) : ℤ := if b then 8592 else 1496

def signsOK (z : ℤ) (t : Mat) : Bool :=
  decide ((tr t = 13 → z = 1) ∧ (tr t = 12 → z = -1))
def allowed (z : ℤ) (t : Mat) : Bool :=
  signsOK z t && signsOK z (act rot t) && signsOK z (act rot (act rot t)) &&
  signsOK z (act revR t) && signsOK z (act rot (act revR t)) && signsOK z (act rot (act rot (act revR t)))
def check (b : Bool) (t : Mat) : Bool :=
  decide (cost (cols t) < cost (shape b)) ||
  ((decide (floor21 b ≤ (J b t : ℤ) + H b t) || !allowed 1 t) &&
   (decide (floor21 b ≤ (J b t : ℤ) - H b t) || !allowed (-1) t))

def choices (n : ℕ) := (List.range (n+1)).flatMap fun i =>
  (List.range (n-i+1)).map fun j => (i,j,n-i-j)
lemma choice_mem (r : Row) : r ∈ choices (tot r) := by
  obtain ⟨i,j,k⟩ := r
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr (by simp only [tot]; omega),List.mem_map.mpr ⟨j,List.mem_range.mpr ?_,?_⟩⟩
  · simp only [tot]; omega
  · exact Prod.ext rfl (Prod.ext rfl (show i+j+k-i-j = k by omega))

def audit (b : Bool) (x : Row) := (choices (shape b).2.1).all fun y =>
  (choices (shape b).2.2).all fun z => check b (x,y,z)

lemma verified (b : Bool) : (choices 5).all (audit b) = true := by
  cases b
  · decide +kernel
  · decide +kernel

lemma certificate (b : Bool) (t : Mat) (hr : rows t = shape b) (hm : cost (shape b) ≤ cost (cols t))
    (z : ℤ) (hz : z = 1 ∨ z = -1) (ha : allowed z t = true) :
    floor21 b ≤ (J b t : ℤ) + z * H b t := by
  obtain ⟨x,y,w⟩ := t
  have hx := choice_mem x
  have hy := choice_mem y
  have hw := choice_mem w
  have h1 : tot x = (shape b).1 := congrArg Prod.fst hr
  have h2 : tot y = (shape b).2.1 := congrArg (fun r => r.2.1) hr
  have h3 : tot w = (shape b).2.2 := congrArg (fun r => r.2.2) hr
  rw [h1,show (shape b).1 = 5 by cases b <;> rfl] at hx
  rw [h2] at hy
  rw [h3] at hw
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (verified b) x hx) y hy) w hw
  rcases hz with rfl|rfl
  · simp [check,not_lt.mpr hm,ha] at h
    simpa using h.1
  · simp [check,not_lt.mpr hm,ha] at h
    simpa [sub_eq_add_neg] using h.2

lemma margin (b : Bool) : 0 < H b (diag (shape b)) + 19 * floor21 b - 5 * (J b (diag (shape b)) : ℤ) := by
  cases b <;> decide +kernel
end TT21

namespace TT21
open scoped Classical
noncomputable section

def block (p : Q) (a : K) := univ.filter (fun i => p i = a)
def hist (S : Finset I) (q : Q) : Row :=
  ((S.filter fun i => q i = 0).card,(S.filter fun i => q i = 1).card,(S.filter fun i => q i = -1).card)
def mat (p q : Q) : Mat := (hist (block p 0) q,hist (block p 1) q,hist (block p (-1)) q)
lemma three {R : Type} [AddCommMonoid R] (f : K → R) : ∑ a, f a = f 0 + f 1 + f (-1) := by
  rw [show (univ : Finset K) = {0,1,-1} by decide,sum_insert (by decide),sum_insert (by decide),sum_singleton,add_assoc]
lemma split3 {R : Type} [AddCommMonoid R] (p : Q) (f : I → R) :
    (∑ i ∈ block p 0, f i) + (∑ i ∈ block p 1, f i) + (∑ i ∈ block p (-1), f i) = ∑ i, f i := by
  unfold block
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases field3 (p i) with h|h|h <;> simp [h,show (1:K) ≠ -1 by decide,show (-1:K) ≠ 1 by decide]
lemma hist_tot (S : Finset I) (q : Q) : tot (hist S q) = S.card := by
  unfold tot hist
  have he' (a : K) : (S.filter fun i => q i = a).card = ∑ i ∈ S, if q i = a then (1:ℕ) else 0 := by simp
  rw [he',he',he',← sum_add_distrib,← sum_add_distrib]
  have he : S.card = ∑ _i ∈ S, (1:ℕ) := by simp
  rw [he]
  apply sum_congr rfl
  intro i _
  rcases field3 (q i) with h|h|h <;> simp [h,show (1:K) ≠ -1 by decide,show (-1:K) ≠ 1 by decide]
lemma mat_rows (p q : Q) : rows (mat p q) = hist univ p := by
  exact Prod.ext (hist_tot (block p 0) q) (Prod.ext (hist_tot (block p 1) q) (hist_tot (block p (-1)) q))
lemma mat_cols (p q : Q) : cols (mat p q) = hist univ q := by
  have he (a : K) := split3 p (fun i => if q i = a then (1:ℕ) else 0)
  simp only [sum_boole] at he
  exact Prod.ext (he 0) (Prod.ext (he 1) (he (-1)))
lemma mat_diag (p : Q) : mat p p = diag (hist univ p) := by
  have hh (a b : K) : ((block p a).filter fun i => p i = b) = if a = b then block p a else ∅ := by
    ext i
    by_cases hi : p i = a
    · by_cases hab : a = b <;> simp [block,hi,hab]
    · split <;> simp [block,hi]
  simp only [mat,diag,hist,hh,↓reduceIte,if_neg (show (0:K) ≠ 1 by decide),if_neg (show (0:K) ≠ -1 by decide),
    if_neg (show (1:K) ≠ 0 by decide),if_neg (show (1:K) ≠ -1 by decide),if_neg (show (-1:K) ≠ 0 by decide),if_neg (show (-1:K) ≠ 1 by decide),card_empty]
  <;> rfl

def sh (p : Q) : Q := fun i => p i + (-1)
lemma sh3 (p : Q) : sh (sh (sh p)) = p := by
  funext i
  exact (show ∀ x : K, x + -1 + -1 + -1 = x by decide) (p i)
lemma hist_sh (S : Finset I) (q : Q) : hist S (sh q) = rot (hist S q) := by
  simp only [hist,rot,sh,show ∀ x : K, x + -1 = 0 ↔ x = 1 by decide,
    show ∀ x : K, x + -1 = 1 ↔ x = -1 by decide,show ∀ x : K, x + -1 = -1 ↔ x = 0 by decide]
lemma hist_neg (S : Finset I) (q : Q) : hist S (-q) = revR (hist S q) := by
  simp only [hist,revR,Pi.neg_apply,neg_eq_zero,neg_eq_iff_eq_neg,neg_neg,neg_zero]
lemma mat_sh (p q : Q) : mat p (sh q) = act rot (mat p q) := by simp only [mat,act,hist_sh]
lemma mat_neg (p q : Q) : mat p (-q) = act revR (mat p q) := by simp only [mat,act,hist_neg]

def bump (r : Row) (a : K) : Row := if a = 0 then (r.1+1,r.2.1,r.2.2) else
  if a = 1 then (r.1,r.2.1+1,r.2.2) else (r.1,r.2.1,r.2.2+1)
lemma upd (S : Finset I) (q : Q) (i : I) (a : K) :
    hist S (Function.update q i a) = if i ∈ S then bump (hist (S.erase i) q) a else hist (S.erase i) q := by
  have hh (b : K) : (S.filter fun j => Function.update q i a j = b).card =
      ((S.erase i).filter fun j => q j = b).card + (if i ∈ S ∧ a = b then 1 else 0) := by
    have he : ((S.erase i).filter fun j => q j = b) = (S.filter fun j => Function.update q i a j = b).erase i := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    rw [he]
    by_cases hi : i ∈ S ∧ a = b
    · rw [if_pos hi,card_erase_add_one (by simpa using hi)]
    · rw [if_neg hi,erase_eq_of_notMem (by simpa using hi),add_zero]
  unfold hist
  simp only [hh]
  by_cases hi : i ∈ S
  · rcases field3 a with ha|ha|ha <;> simp [hi,ha,bump,show (1:K) ≠ -1 by decide,show (-1:K) ≠ 1 by decide]
  · simp [hi]

lemma fibers (r : Row) : k0 (bump r 0) + k0 (bump r 1) + k0 (bump r (-1)) = 0 ∧
    k1 (bump r 0) + k1 (bump r 1) + k1 (bump r (-1)) = 0 ∧
    k2 (bump r 0) + k2 (bump r 1) + k2 (bump r (-1)) = 0 := by
  simp only [k2,k1,k0,bump,if_true,if_neg (show (1:K) ≠ 0 by decide),if_neg (show (-1:K) ≠ 0 by decide),
    if_neg (show (-1:K) ≠ 1 by decide),Nat.succ_add, Nat.add_right_comm r.2.1 1 r.2.2,← Nat.add_assoc,pow_succ,Nat.cast_add,Nat.cast_one]
  constructor
  · ring
  constructor <;> ring

lemma rawBal (b : Bool) (p : Q) : bal (fun q => raw b (mat p q)) := by
  intro q i
  let x := hist ((block p 0).erase i) q
  let y := hist ((block p 1).erase i) q
  let z := hist ((block p (-1)).erase i) q
  have hx := fibers x
  have hy := fibers (rot y)
  have hz := fibers (rot (rot z))
  rw [three]
  simp only [raw,mat,upd]
  have ha : ∀ a, i ∈ block p a ↔ p i = a := by simp [block]
  simp only [ha]
  rcases field3 (p i) with hi|hi|hi
  · simp only [hi,if_true,if_neg (show (0:K) ≠ 1 by decide),if_neg (show (0:K) ≠ -1 by decide)]
    change F b (bump x 0) (rot y) (rot (rot z)) + F b (bump x 1) (rot y) (rot (rot z)) + F b (bump x (-1)) (rot y) (rot (rot z)) = 0
    cases b <;> simp only [F,Bool.false_eq_true,↓reduceIte] <;> first | linear_combination 2*k0 (rot y)*k0 (rot (rot z))*hx.1 | linear_combination (12*k0 (rot y)*k0 (rot (rot z))+2*(k2 (rot y)*k0 (rot (rot z))+k0 (rot y)*k2 (rot (rot z))+k1 (rot y)*k1 (rot (rot z))))*hx.1+k0 (rot y)*k0 (rot (rot z))*hx.2.2
  · simp only [hi,if_true,if_neg (show (1:K) ≠ 0 by decide),if_neg (show (1:K) ≠ -1 by decide)]
    change F b x (bump (rot y) (-1)) (rot (rot z)) + F b x (bump (rot y) 0) (rot (rot z)) + F b x (bump (rot y) 1) (rot (rot z)) = 0
    cases b
    · unfold F; simp only [Bool.false_eq_true,↓reduceIte]; linear_combination 2*k0 x*k0 (rot (rot z))*hy.1
    · simp only [F,↓reduceIte]; linear_combination ((12*k0 x+k2 x)*k0 (rot (rot z))+2*k0 x*k2 (rot (rot z)))*hy.1 + 2*k0 x*k1 (rot (rot z))*hy.2.1 + 2*k0 x*k0 (rot (rot z))*hy.2.2
  · simp only [hi,if_true,if_neg (show (-1:K) ≠ 0 by decide),if_neg (show (-1:K) ≠ 1 by decide)]
    change F b x (rot y) (bump (rot (rot z)) 1) + F b x (rot y) (bump (rot (rot z)) (-1)) + F b x (rot y) (bump (rot (rot z)) 0) = 0
    cases b
    · simp only [F,Bool.false_eq_true,↓reduceIte]; linear_combination 2*k0 x*k0 (rot y)*hz.1
    · simp only [F,↓reduceIte]; linear_combination ((12*k0 x+k2 x)*k0 (rot y)+2*k0 x*k2 (rot y))*hz.1 + 2*k0 x*k1 (rot y)*hz.2.1 + 2*k0 x*k0 (rot y)*hz.2.2
end
end TT21

namespace TT21
open scoped Classical
noncomputable section
lemma balChange {f : Q → ℤ} (hf : bal f) (g : K → K) (hg : Function.Bijective g) :
    bal (fun q => f (g ∘ q)) := by
  intro q i
  have he (a : K) : g ∘ Function.update q i a = Function.update (g ∘ q) i (g a) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  simp only [he]
  exact (Equiv.sum_comp (Equiv.ofBijective g hg) (fun a => f (Function.update (g ∘ q) i a))).trans (hf _ _)
lemma balSh {f : Q → ℤ} (hf : bal f) : bal (fun q => f (sh q)) :=
  balChange hf (fun a => a + (-1)) (Equiv.addRight (-1:K)).bijective
lemma balNeg {f : Q → ℤ} (hf : bal f) : bal (fun q => f (-q)) :=
  balChange hf (fun a => -a) neg_bijective
lemma balAdd {f g : Q → ℤ} (hf : bal f) (hg : bal g) : bal (fun q => f q + g q) := by
  intro q i
  rw [sum_add_distrib,hf q i,hg q i,add_zero]
def avg (f : Q → ℤ) (q : Q) := f q + f (sh q) + f (sh (sh q)) + f (-q) + f (sh (-q)) + f (sh (sh (-q)))
lemma avgTest {f : Q → ℤ} (hf : bal f) : Test (avg f) := by
  have h1 := balSh hf
  have h2 := balSh h1
  have hn (q : Q) : -(sh q) = sh (sh (-q)) := by
    funext i
    exact (show ∀ a : K, -(a + -1) = -a + -1 + -1 by decide) (q i)
  have hh (q : Q) : avg f (sh q) = avg f q := by
    simp only [avg,hn,sh3]
    ring
  refine ⟨balAdd (balAdd (balAdd (balAdd (balAdd hf h1) h2) (balNeg hf)) (balNeg h1)) (balNeg h2),?_,?_⟩
  · intro q c
    rcases field3 c with h|h|h
    · simp [h]
    · have he : (fun i => q i + c) = sh (sh q) := by
        funext i
        rw [h]
        exact (show ∀ a : K, a + 1 = a + -1 + -1 by decide) (q i)
      rw [he,hh,hh]
    · rw [h]; exact hh q
  · intro q
    simp only [avg,neg_neg]
    ring
lemma HTest (b : Bool) (p : Q) : Test (fun q => H b (mat p q)) := by
  have he : (fun q => H b (mat p q)) = avg (fun q => raw b (mat p q)) := by
    funext q
    simp only [H,six,avg,mat_sh,mat_neg]
  rw [he]
  exact avgTest (rawBal b p)

structure Change (p q : Q) : Prop where
  eval : ∀ {R : Type} [CommRing R] (f : Q → R), Test f → f p = f q
lemma Change.shift {p q : Q} (h : Change p q) : Change (sh p) q := by
  constructor
  intro R _ f hf
  exact (hf.2.1 p (-1)).trans (h.eval f hf)
lemma Change.neg {p q : Q} (h : Change p q) : Change (-p) q := by
  constructor
  intro R _ f hf
  exact (hf.2.2 p).trans (h.eval f hf)
lemma unchanged (p : Q) : Change p p := by constructor; intro R _ f _; rfl
lemma trace_eq (p q : Q) : tr (mat p q) = (univ.filter fun i => q i = p i).card := by
  have hh := split3 p (fun i => if q i = p i then (1:ℕ) else 0)
  have he (a : K) : (∑ i ∈ block p a, if q i = p i then (1:ℕ) else 0) = ((block p a).filter fun i => q i = a).card := by
    have hb : ((block p a).filter fun i => q i = a).card = ∑ i ∈ block p a, if q i = a then (1:ℕ) else 0 := by simp
    rw [hb]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [he,he,he,sum_boole] at hh
  exact hh
variable {C : Type} [Fintype C] {s : C → ℤ} {v : C → Q}
lemma legal (h : Law s v) (hc : Fintype.card C = 20) {a j : C} (hn : a ≠ j)
    {p : Q} (hp : Change p (v a)) : allowed (s a*s j) (mat p (v j)) = true := by
  have one (q : Q) (hq : Change q (v j)) : signsOK (s a*s j) (mat p q) = true := by
    have hh := forbid h hc hn (p:=p) (q:=q) hp.eval hq.eval
    unfold signsOK
    rw [decide_eq_true_eq,trace_eq]
    have hu : (univ : Finset I).card = 13 := by rw [card_univ,cards]
    constructor
    · intro ht
      have he := eq_of_subset_of_card_le (filter_subset (fun i => q i = p i) univ) (by rw [ht,hu])
      have heq : p = q := by
        funext i
        exact ((mem_filter.mp (show i ∈ univ.filter fun i => q i = p i by rw [he]; simp)).2).symm
      rw [hh.1 heq]
      rcases h.unit j with hj|hj <;> rw [hj] <;> norm_num
    · intro ht
      have hk := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => q i = p i)
      rw [hu,ht] at hk
      have hk' : (univ.filter fun i => ¬q i = p i).card = 1 := Nat.add_left_cancel (show 12 + (univ.filter fun i => ¬q i = p i).card = 12 + 1 from hk)
      obtain ⟨i,hi⟩ := card_eq_one.mp hk'
      have hi' : q i ≠ p i := (mem_filter.mp (show i ∈ univ.filter fun i => ¬q i = p i by rw [hi]; simp)).2
      have hne := hh.2 i (by
        intro x hx
        by_contra he
        have hm : x ∈ univ.filter fun i => ¬q i = p i := mem_filter.mpr ⟨mem_univ _,Ne.symm he⟩
        rw [hi,mem_singleton] at hm
        exact hx hm) hi'.symm
      rcases h.unit a with ha|ha <;> rcases h.unit j with hj|hj <;> simp_all only [ha,hj,ne_eq,not_true_eq_false,neg_mul,one_mul,neg_neg]
  have hj := unchanged (v j)
  unfold allowed
  simp only [← mat_sh,← mat_neg]
  simp only [one (v j) hj,one (sh (v j)) hj.shift,one (sh (sh (v j))) hj.shift.shift,
    one (-(v j)) hj.neg,one (sh (-(v j))) hj.neg.shift,one (sh (sh (-(v j)))) hj.neg.shift.shift,Bool.true_and]
end
end TT21

namespace TT21
open scoped Classical
noncomputable section
variable {C : Type} [Fintype C] {s : C → ℤ} {v : C → Q}
lemma cost_sum (S : Finset I) (q : Q) : cost (hist S q) =
    ∑ x ∈ S, ∑ y ∈ S, if x ≠ y ∧ q x = q y then 1 else 0 := by
  have hh (a : K) : pairs (S.filter fun i => q i = a).card =
      ∑ x ∈ S, ∑ y ∈ S, if x ≠ y ∧ q x = a ∧ q y = a then 1 else 0 := by
    let T := S.filter fun i => q i = a
    have he : pairs T.card = ∑ x ∈ T, ∑ y ∈ T, if x ≠ y then 1 else 0 := by
      have ht (x : I) (hx : x ∈ T) : (∑ y ∈ T, if x ≠ y then 1 else 0) = T.card - 1 := by
        have he : (T.filter fun y => x ≠ y) = T.erase x := by ext y; simp [ne_comm,and_comm]
        simp only [sum_boole,Nat.cast_id,he,card_erase_of_mem hx]
      rw [sum_congr rfl ht,sum_const,smul_eq_mul,Nat.mul_sub,mul_one]
      rfl
    rw [he]
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : q x = a
    · rw [if_pos hx,sum_filter]
      apply sum_congr rfl
      intro y _
      by_cases hy : q y = a <;> simp [hx,hy]
    · simp [hx]
  unfold cost hist
  rw [hh,hh,hh,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rcases field3 (q x) with hx|hx|hx <;> rcases field3 (q y) with hy|hy|hy <;> simp [hx,hy,show (1:K) ≠ -1 by decide,show (-1:K) ≠ 1 by decide]

lemma budget (h : Law s v) (hc : Fintype.card C = 20) (S : Finset I) :
    ∑ j, cost (hist S (v j)) ≤ 6 * pairs S.card := by
  have he : cost (hist S (fun _ => 0)) = pairs S.card := by simp [cost,hist,pairs]
  rw [← he]
  simp only [cost_sum]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro y _
  by_cases hx : x = y
  · simp [hx]
  · simpa [hx] using spare h hc x y hx

lemma totalJ (h : Law s v) (hc : Fintype.card C = 20) (b : Bool) (p : Q) :
    ∑ j, J b (mat p (v j)) ≤ 6 * J b (diag (hist univ p)) := by
  have h0 := budget h hc (block p 0)
  have h1 := budget h hc (block p 1)
  have h2 := budget h hc (block p (-1))
  simp only [J,mat,diag,sum_add_distrib,← mul_sum]
  change _ ≤ 6 * ((if b then 1352 else 187)*cost ((block p 0).card,0,0) + (if b then 1030 else 187)*(cost (0,(block p 1).card,0)+cost (0,0,(block p (-1)).card)))
  have hzero : pairs 0 = 0 := rfl
  simp only [cost,hzero,zero_add,add_zero] at *
  cases b <;> simp only [↓reduceIte,Bool.false_eq_true] <;> omega

def short (r : Row) := [r,rot r,rot (rot r),revR r,rot (revR r),rot (rot (revR r))]
lemma classify (r : Row) (ht : tot r = 13) (hl : cost r ≤ 46) :
    shape true ∈ short r ∨ shape false ∈ short r := by
  have hv : (choices 13).all (fun x => decide (cost x ≤ 46 → shape true ∈ short x ∨ shape false ∈ short x)) = true := by decide +kernel
  have hh := choice_mem r
  rw [ht] at hh
  exact (of_decide_eq_true (List.all_eq_true.mp hv r hh)) hl
lemma anchor (h : Law s v) (hc : Fintype.card C = 20) :
    ∃ (a : C) (p : Q) (b : Bool), Change p (v a) ∧ hist univ p = shape b ∧ (∀ u, J b (mat u p) = J b (mat u (v a))) ∧
      ∀ j, cost (shape b) ≤ cost (hist univ (v j)) := by
  have hu : (univ : Finset C).Nonempty := by rw [← card_pos,card_univ,hc]; decide
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun j => cost (hist univ (v j))) hu
  have hh := (sum_le_sum ha).trans (budget h hc univ)
  rw [sum_const,smul_eq_mul,card_univ,hc,card_univ,cards] at hh
  have hl : cost (hist univ (v a)) ≤ 46 := by norm_num [pairs] at hh; omega
  have ht : tot (hist univ (v a)) = 13 := by rw [hist_tot,card_univ,cards]
  obtain ⟨b,hb⟩ : ∃ b, shape b ∈ short (hist univ (v a)) := by
    rcases classify _ ht hl with he|he
    · exact ⟨true,he⟩
    · exact ⟨false,he⟩
  have hr (r : Row) : cost (rot r) = cost r := by simp only [cost,rot]; ac_rfl
  have hn (r : Row) : cost (revR r) = cost r := by simp only [cost,revR]; ac_rfl
  have hj : ∀ j, cost (shape b) ≤ cost (hist univ (v j)) := by
    intro j
    have hs := ha j (mem_univ _)
    simp only [short,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with he|he|he|he|he|he <;> simp only [he,hr,hn] <;> exact hs
  have hv := unchanged (v a)
  simp only [short,List.mem_cons,List.not_mem_nil,or_false,← hist_sh,← hist_neg] at hb
  rcases hb with he|he|he|he|he|he
  · exact ⟨a,_,b,hv,he.symm,fun _ => rfl,hj⟩
  · exact ⟨a,_,b,hv.shift,he.symm,by intro u; simp only [J,mat,hist_sh,hr],hj⟩
  · exact ⟨a,_,b,hv.shift.shift,he.symm,by intro u; simp only [J,mat,hist_sh,hr],hj⟩
  · exact ⟨a,_,b,hv.neg,he.symm,by intro u; simp only [J,mat,hist_neg,hn],hj⟩
  · exact ⟨a,_,b,hv.neg.shift,he.symm,by intro u; simp only [J,mat,hist_sh,hist_neg,hr,hn],hj⟩
  · exact ⟨a,_,b,hv.neg.shift.shift,he.symm,by intro u; simp only [J,mat,hist_sh,hist_neg,hr,hn],hj⟩

lemma exclude20 (h : Law s v) (hc : Fintype.card C = 20) : False := by
  obtain ⟨a,p,b,hp,hr,heJ,hm⟩ := anchor h hc
  let f := fun q => H b (mat p q)
  let g := fun j => (J b (mat p (v j)) : ℤ) + s a * s j * f (v j)
  have hf : Test f := HTest b p
  have hreg := h.reg f hf.1 ⟨hf.2.1,fun q => by rw [hf.2.2]; norm_num⟩
  have ht := totalJ h hc b p
  rw [hr] at ht
  have hu : ∑ j, g j ≤ 6 * (J b (diag (shape b)) : ℤ) := by
    unfold g
    simp only [sum_add_distrib,mul_assoc,← mul_sum,hreg,mul_zero,add_zero]
    exact_mod_cast ht
  have hj : J b (mat p (v a)) = J b (diag (shape b)) := by
    rw [← heJ p,mat_diag,hr]
  have ha : g a = (J b (diag (shape b)) : ℤ) + H b (diag (shape b)) := by
    have hs : s a*s a = 1 := by rcases h.unit a with he|he <;> rw [he] <;> norm_num
    unfold g
    rw [hj,hs,one_mul,← hp.eval f hf]
    unfold f
    rw [mat_diag,hr]
  have hb : ∑ _j ∈ (univ : Finset C).erase a, floor21 b ≤ ∑ j ∈ (univ : Finset C).erase a, g j := by
    apply sum_le_sum
    intro j hj'
    have hs : s a*s j = 1 ∨ s a*s j = -1 := by
      rcases h.unit a with he|he <;> rcases h.unit j with he'|he' <;> simp [he,he']
    exact certificate b (mat p (v j)) (by rw [mat_rows,hr]) (by rw [mat_cols]; exact hm j) _ hs (legal h hc (mem_erase.mp hj').1.symm hp)
  rw [sum_const,card_erase_of_mem (mem_univ a),card_univ,hc,nsmul_eq_mul] at hb
  rw [← add_sum_erase _ g (mem_univ a),ha] at hu
  have h19 : 19 * floor21 b ≤ ∑ j ∈ (univ : Finset C).erase a, g j := by
    simpa only [show (20:ℕ) - 1 = 19 by decide, Nat.cast_ofNat] using hb
  have hbad : (J b (diag (shape b)) : ℤ) + H b (diag (shape b)) + 19 * floor21 b ≤
      6 * (J b (diag (shape b)) : ℤ) := (add_le_add le_rfl h19).trans hu
  have impossible (j k m : ℤ) (h1 : j + k + 19 * m ≤ 6 * j) (h2 : 0 < k + 19 * m - 5 * j) : False := by
    omega
  exact impossible (J b (diag (shape b))) (H b (diag (shape b))) (floor21 b) hbad (margin b)
end
end TT21

open TT21

private def grow21 (k : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 21 (fun t prev => KTGeom.step (t + 5) prev) k

private lemma propagate21 (base : Lower 5 21) (t : ℕ) : Lower (t+5) (grow21 t) := by
  induction t with
  | zero => exact base
  | succ t ih =>
    rw [show t.succ + 5 = t + 5 + 1 by omega]
    exact advance ih

theorem Conjectures.SierksmaTverberg.ThreePartsTwentyOne : (by
  classical
  let K := ZMod 3
  let X (d : ℕ) := Option (Fin (d + 1) × Fin 2)
  let Word (d : ℕ) := X d → K
  let W (d : ℕ) (e : Equiv.Perm (X d)) (S : Finset (Fin (d + 1))) (q : Word d) : K :=
    ∏ i ∈ S, (q (e (some (i, 0))) - q (e (some (i, 1))))
  let step (d prev : ℕ) : ℕ :=
    let N := 2 * (d + 1) + 3
    let D := 2 * (N ^ 2 / 3)
    (N * (N - 1) * prev + (D - 1)) / D
  let b (d : ℕ) := Nat.rec (motive := fun _ => ℕ) 21 (fun k prev => step (k + 5) prev) (d - 5)
  let valid (d : ℕ) (P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ))
      (F : Finset (Finset (Fin ((3 - 1) * (d + 1) + 1)))) : Prop :=
    F.card = 3 ∧ (∀ B ∈ F, B.Nonempty) ∧
    (∀ i : Fin ((3 - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
    ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((3 - 1) * (d + 1) + 1))))
  exact ∀ d : ℕ, 5 ≤ d →
    (∀ (C : Type) [Fintype C] (s : C → ℤ) (v : C → Word d),
      (∀ j, s j = 1 ∨ s j = -1) →
      (∀ (e : Equiv.Perm (X d)) (S : Finset (Fin (d + 1))), (-1 : K) ^ S.card = (-1) ^ (d + 1) →
        ∀ i, i ∉ S → ∑ j, (s j : K) * W d e S (v j) = 0) →
      (∀ e, ∑ j, (s j : K) * W d e Finset.univ (v j) ≠ 0) →
      (∀ f : Word d → ℤ, (∀ q i, ∑ c : K, f (Function.update q i c) = 0) →
        ((∀ q c, f (fun i => q i + c) = f q) ∧
          ∀ q, f (-q) = (-1) ^ (d + 1) * f q) →
        ∑ j, s j * f (v j) = 0) →
      b d ≤ Fintype.card C) ∧
    (∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ),
      b d ≤ Nat.card {F : Finset (Finset (Fin ((3 - 1) * (d + 1) + 1))) // valid d P F})) := by
  classical
  have base : Lower 5 21 := by
    intro C _ s v h
    have h20 : 20 ≤ Fintype.card C := advance baseCase h
    by_contra hsmall
    have hc : Fintype.card C = 20 := by omega
    exact exclude20 h hc
  dsimp only
  intro d hd
  have hb : Lower (d - 5 + 5) (grow21 (d - 5)) := propagate21 base (d - 5)
  rw [Nat.sub_add_cancel hd] at hb
  constructor
  · intro C _ s v hu hl hh hr
    exact hb (s := s) (v := v) ⟨hu, hl, hh, hr⟩
  · exact KTGeom.std hb
