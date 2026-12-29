import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 31.8(1), pp. 1605–1608. -/

namespace NineB
noncomputable section
open scoped Classical
abbrev D := Fin 6 → ℤ
abbrev V := Fin 16
abbrev I := Fin 36
def root (u : ℕ) (i : Fin 6) := Int.ofNat (u / 10 ^ (5 - i.val) % 10)
def e (i : Fin 6) := (Pi.single i (1 : ℤ) : D)
def pair (r : D) :=
  ![2 * r 0 - r 1 - r 2 - r 4, 2 * r 1 - r 0,
    2 * r 2 - r 0 - r 3, 2 * r 3 - r 2,
    2 * r 4 - r 0 - r 5, 2 * r 5 - r 4]
def rt (r : D) := (∑ i, r i * pair r i) = 2
def P (i : I) := root
  ((![1,10,100,1000,10000,100000,11,1100,100010,101000,110000,100011,
      101010,101100,110010,111000,101011,101110,110011,111010,111100,
      101111,111011,111110,211010,111111,211011,211110,211021,211111,
      212110,211121,212111,212121,312121,322121] : I → ℕ) i)
def a (i : V) := root
  ((![100,1100,101100,101110,111100,111110,211110,212110,
      101111,111111,211111,211121,212111,212121,312121,322121] : V → ℕ) i)
def j : Fin 7 → I := ![2,9,20,24,30,32,35]
abbrev Rows (S : Type) := (D → S) × (Fin 6 → S)
abbrev E (S : Type) := (I → S) × (Fin 7 → S)
abbrev O (S : Type) := (I → S) × (Fin 6 → S) × S
variable {S : Type} [CommRing S]
def action (x : Rows S) (r : D) (z : S) : Rows S :=
  ((fun s => x.1 s + (if rt (s - r) then z * x.1 (s - r) else 0) +
    (if s = r then z * (∑ i, (pair r i : S) * x.2 i) + z ^ 2 * x.1 (-r) else 0)),
   fun i => x.2 i + (r i : S) * z * x.1 (-r))
def simple (r : D) := ∃ i, r = -e i
def init (x : Fin 7 → S) : Rows S :=
  ((fun r => (if simple r then 1 else 0) + ∑ i, if r = P (j i) then x i else 0), 0)
def ht (r : D) : ℤ := ∑ i, r i
theorem ht_sub (r s : D) : ht (r-s) = ht r - ht s := by simp [ht,Finset.sum_sub_distrib]
theorem ht_neg (r : D) : ht (-r) = -ht r := by simp [ht,Finset.sum_neg_distrib]
theorem ht_simple {r : D} (h : simple r) : ht r = -1 := by
  obtain ⟨i,rfl⟩ := h
  rw [ht_neg];simp [ht,e,Pi.single_apply]
theorem rt_simple {r : D} (h : simple r) : rt r := by
  obtain ⟨i,rfl⟩ := h
  unfold rt;fin_cases i <;> decide
theorem positive (i : I) : 1 ≤ ht (P i) ∧ ht (P i) ≤ 11 := by
  fin_cases i <;> decide
def run (p : E S) (L : List I) := L.foldl (fun z i => action z (P i) (p.1 i)) (init p.2)
def all := List.ofFn (fun i : I => i)
def full (p : E S) : O S := (fun i => (run p all).1 (P i),(run p all).2,p.1 12)
theorem snoc (p : E S) (L : List I) (i : I) :
    run p (L ++ [i]) = action (run p L) (P i) (p.1 i) := by simp [run]
end
end NineB

namespace NineB
noncomputable section
open scoped Classical
variable {S : Type} [CommRing S]
def same (n : ℤ) (p q : E S) :=
  (∀ i, ht (P i) ≤ n → p.1 i = q.1 i) ∧ (∀ i, ht (P (j i)) < n → p.2 i = q.2 i)
def agree (n : ℤ) (p q : O S) :=
  (∀ i, ht (P i) < n → p.1 i = q.1 i) ∧ (0 < n → p.2.1 = q.2.1) ∧
  (ht (P 12) ≤ n → p.2.2 = q.2.2)
theorem low (p : E S) (L : List I) {s : D} (hs : ht s < 0) :
    (run p L).1 s = if simple s then 1 else 0 := by
  induction L using List.reverseRecOn generalizing s with
  | nil =>
    have h (i : Fin 7) : s ≠ P (j i) := by intro e;rw [e] at hs;have := positive (j i);omega
    simp [run,init,h]
  | append_singleton L i ih =>
    have hi := (positive i).1
    have hn : s ≠ P i := by intro e;rw [e] at hs;omega
    have hd : ht (s-P i) < -1 := by rw [ht_sub];omega
    have hx : ¬ simple (s-P i) := fun h => by have := ht_simple h;omega
    rw [snoc]
    simp [action,hn,ih hs,ih (show ht (s-P i)<0 by omega),hx]
theorem neg_slot (p : E S) (L : List I) (i : I) :
    (run p L).1 (-P i) = if simple (-P i) then 1 else 0 :=
  low p L (by rw [ht_neg];have := positive i;omega)
theorem nons (p : E S) (L : List I) (s : D) (h : ht s < -1) :
    (run p L).1 s = 0 := by
  rw [low p L (by omega),ite_eq_right]
  exact fun h' => by have := ht_simple h';omega
theorem below {n : ℤ} (hn : 0 ≤ n) {p q : E S} (hp : same n p q) (L : List I) :
    (∀ s, ht s < n → (run p L).1 s = (run q L).1 s) ∧
    (0 < n → (run p L).2 = (run q L).2) := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨fun s hs => ?_,fun _ => rfl⟩
    simp only [run,List.foldl_nil,init]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split
    · next he => rw [hp.2 i (by rwa [← he])]
    · rfl
  | append_singleton L i ih =>
    rw [snoc,snoc]
    have hi := (positive i).1
    constructor
    · intro s hs
      have hd : ht (s-P i) < n := by rw [ht_sub];omega
      by_cases h : ht (P i) ≤ n
      · simp only [action,ih.1 s hs,ih.1 _ hd,hp.1 i h,neg_slot]
        by_cases he : s = P i
        · rw [ih.2 (by rw [he] at hs;omega)]
        · simp [he]
      · have h' : ht (s-P i) < -1 := by rw [ht_sub];omega
        have he : s ≠ P i := by intro he;rw [he] at hs;omega
        simp [action,ih.1 s hs,nons p L _ h',nons q L _ h',he]
    · intro h
      funext m
      by_cases he : ht (P i) ≤ n
      · simp only [action,ih.2 h,hp.1 i he,neg_slot]
      · have h' : ht (-P i) < -1 := by rw [ht_neg];omega
        simp [action,ih.2 h,nons p L _ h',nons q L _ h']
end
end NineB

namespace NineB
noncomputable section
open scoped Classical
variable {S : Type} [CommRing S]
def start (p : E S) (s : D) := ∑ i, if s = P (j i) then p.2 i else 0
def lower (p : E S) (s : D) (i : I) := if simple (s - P i) then p.1 i else 0
def cor (p : E S) (m : Fin 6) (i : I) := if simple (-P i) then (P i m : S)*p.1 i else 0
def lead (p : E S) : O S := (fun i => start p (P i) + ∑ t, lower p (P i) t,
    fun m => ∑ t, cor p m t,p.1 12)
theorem torus (p : E S) (L : List I) (m : Fin 6) :
    (run p L).2 m = (L.map (cor p m)).sum := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L i ih =>
    rw [snoc,List.map_append,List.sum_append]
    simp only [action,ih,neg_slot,List.map_singleton,List.sum_singleton,cor]
    split <;> simp
theorem leading {n : ℤ} (hn : 0 ≤ n) {p q : E S} (hp : same n p q)
    (s : D) (hs : ht s ≤ n) (L : List I) :
    (run p L).1 s - (run q L).1 s =
    start p s + (L.map (lower p s)).sum - (start q s + (L.map (lower q s)).sum) := by
  induction L using List.reverseRecOn with
  | nil => simp [run,init,start]
  | append_singleton L i ih =>
    have hi := (positive i).1
    have h := below hn hp L
    have h1 : (if rt (s-P i) then p.1 i * (run p L).1 (s-P i) else 0) -
        (if rt (s-P i) then q.1 i * (run q L).1 (s-P i) else 0) =
        lower p s i - lower q s i := by
      by_cases he : ht (P i) ≤ n
      · rw [hp.1 i he,h.1 _ (by rw [ht_sub];omega)]
        simp [lower,hp.1 i he]
      · have hd : ht (s-P i) < 0 := by rw [ht_sub];omega
        rw [low p L hd,low q L hd]
        by_cases hx : simple (s-P i)
        · simp [lower,hx,rt_simple hx]
        · simp [lower,hx]
    have h2 : (if s = P i then p.1 i * (∑ m, (pair (P i) m : S) * (run p L).2 m) +
        p.1 i ^ 2 * (run p L).1 (-P i) else 0) =
        (if s = P i then q.1 i * (∑ m, (pair (P i) m : S) * (run q L).2 m) +
        q.1 i ^ 2 * (run q L).1 (-P i) else 0) := by
      split
      · next he =>
          rw [he] at hs
          rw [hp.1 i hs,h.2 (by omega),neg_slot,neg_slot]
      · rfl
    rw [snoc,snoc]
    simp only [action,h2,add_sub_add_right_eq_sub,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton]
    rw [add_sub_add_comm,ih,h1]
    ring
theorem main_lead {n : ℤ} (hn : 0 ≤ n) {p q : E S} (hp : same n p q) :
    agree (n+1) (full p - full q) (lead p - lead q) := by
  refine ⟨fun i hi => ?_,fun _ => ?_,fun _ => rfl⟩
  · have he := leading hn hp (P i) (by omega) all
    simp only [all,List.map_ofFn,List.sum_ofFn,Function.comp_def] at he
    exact he
  · funext m
    have he (z : E S) : (run z all).2 m = ∑ i, cor z m i := by
      rw [torus,all,List.map_ofFn,List.sum_ofFn];rfl
    change (run p all).2 m - (run q all).2 m = _
    rw [he,he];rfl
end
end NineB

namespace NineB
noncomputable section
open scoped Classical
variable {S : Type} [CommRing S]

def forward (p : E S) : O S := (
  ![p.1 6,
    p.1 6 + p.1 8,
    p.1 7 + p.2 0,
    p.1 7 + p.1 9,
    p.1 10,
    p.1 8 + p.1 9 + p.1 10,
    p.1 11,
    p.1 13,
    p.1 11 + p.1 12 + p.1 14,
    p.1 12 + p.1 13 + p.1 15 + p.2 1,
    p.1 14 + p.1 15,
    p.1 16 + p.1 18,
    p.1 16 + p.1 17 + p.1 19,
    p.1 17 + p.1 20,
    p.1 18 + p.1 19,
    p.1 19 + p.1 20,
    p.1 21 + p.1 22,
    p.1 21 + p.1 23,
    p.1 22,
    p.1 22 + p.1 23 + p.1 24,
    p.1 23 + p.2 2,
    p.1 25,
    p.1 25 + p.1 26,
    p.1 25 + p.1 27,
    p.1 26 + p.1 27 + p.2 3,
    p.1 29,
    p.1 28 + p.1 29,
    p.1 29 + p.1 30,
    p.1 31,
    p.1 31 + p.1 32,
    p.1 32 + p.2 4,
    p.1 33,
    p.1 33 + p.2 5,
    p.1 34,
    p.1 35,
    p.2 6],
  ![p.1 5,
    p.1 4,
    p.1 3,
    p.1 2,
    p.1 1,
    p.1 0],p.1 12)
def inverse (y : O S) : E S := (
  ![y.2.1 5,
    y.2.1 4,
    y.2.1 3,
    y.2.1 2,
    y.2.1 1,
    y.2.1 0,
    y.1 0,
    y.1 0 + y.1 1 + y.1 3 + y.1 4 + y.1 5,
    y.1 0 + y.1 1,
    y.1 0 + y.1 1 + y.1 4 + y.1 5,
    y.1 4,
    y.1 6,
    y.2.2,
    y.1 7,
    y.1 6 + y.1 8 + y.2.2,
    y.1 6 + y.1 8 + y.1 10 + y.2.2,
    y.1 12 + y.1 13 + y.1 15,
    y.1 11 + y.1 12 + y.1 14,
    y.1 11 + y.1 12 + y.1 13 + y.1 15,
    y.1 11 + y.1 12 + y.1 13 + y.1 14 + y.1 15,
    y.1 11 + y.1 12 + y.1 13 + y.1 14,
    y.1 16 + y.1 18,
    y.1 18,
    y.1 16 + y.1 17 + y.1 18,
    y.1 16 + y.1 17 + y.1 19,
    y.1 21,
    y.1 21 + y.1 22,
    y.1 21 + y.1 23,
    y.1 25 + y.1 26,
    y.1 25,
    y.1 25 + y.1 27,
    y.1 28,
    y.1 28 + y.1 29,
    y.1 31,
    y.1 33,
    y.1 34],
  ![y.1 0 + y.1 1 + y.1 2 + y.1 3 + y.1 4 + y.1 5,
    y.1 6 + y.1 7 + y.1 8 + y.1 9 + y.1 10,
    y.1 16 + y.1 17 + y.1 18 + y.1 20,
    y.1 22 + y.1 23 + y.1 24,
    y.1 28 + y.1 29 + y.1 30,
    y.1 31 + y.1 32,
    y.1 35])

theorem filtered (p : E S) (s : D) :
    start p s + ∑ i, lower p s i =
    (∑ i ∈ Finset.univ.filter (fun i => s = P (j i)), p.2 i) +
    ∑ i ∈ Finset.univ.filter (fun i => ∃ m, s - P i = -e m), p.1 i := by
  rw [Finset.sum_filter,Finset.sum_filter]
  apply congrArg (start p s + ·)
  apply Finset.sum_congr rfl
  intro i _
  unfold lower simple
  split <;> rfl
theorem filter_tor (p : E S) (m : Fin 6) :
    ∑ i, cor p m i = ∑ i ∈ ({0,1,2,3,4,5} : Finset I), (P i m : S)*p.1 i := by
  have hf : (Finset.univ.filter (fun i => ∃ n, -P i = -e n)) = {0,1,2,3,4,5} := by decide
  rw [← hf,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold cor simple
  split <;> rfl
theorem entry0 (p : E S) : (lead p).1 0 = p.1 6 := by
  have hc : (Finset.univ.filter (fun i => P 0 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 0 - P i = -e m)) = {6} := by decide
  change start p (P 0) + ∑ t, lower p (P 0) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry1 (p : E S) : (lead p).1 1 = p.1 6 + p.1 8 := by
  have hc : (Finset.univ.filter (fun i => P 1 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 1 - P i = -e m)) = {6,8} := by decide
  change start p (P 1) + ∑ t, lower p (P 1) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry2 (p : E S) : (lead p).1 2 = p.1 7 + p.2 0 := by
  have hc : (Finset.univ.filter (fun i => P 2 = P (j i))) = {0} := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 2 - P i = -e m)) = {7} := by decide
  change start p (P 2) + ∑ t, lower p (P 2) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry3 (p : E S) : (lead p).1 3 = p.1 7 + p.1 9 := by
  have hc : (Finset.univ.filter (fun i => P 3 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 3 - P i = -e m)) = {7,9} := by decide
  change start p (P 3) + ∑ t, lower p (P 3) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry4 (p : E S) : (lead p).1 4 = p.1 10 := by
  have hc : (Finset.univ.filter (fun i => P 4 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 4 - P i = -e m)) = {10} := by decide
  change start p (P 4) + ∑ t, lower p (P 4) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry5 (p : E S) : (lead p).1 5 = p.1 8 + p.1 9 + p.1 10 := by
  have hc : (Finset.univ.filter (fun i => P 5 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 5 - P i = -e m)) = {8,9,10} := by decide
  change start p (P 5) + ∑ t, lower p (P 5) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry6 (p : E S) : (lead p).1 6 = p.1 11 := by
  have hc : (Finset.univ.filter (fun i => P 6 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 6 - P i = -e m)) = {11} := by decide
  change start p (P 6) + ∑ t, lower p (P 6) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry7 (p : E S) : (lead p).1 7 = p.1 13 := by
  have hc : (Finset.univ.filter (fun i => P 7 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 7 - P i = -e m)) = {13} := by decide
  change start p (P 7) + ∑ t, lower p (P 7) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry8 (p : E S) : (lead p).1 8 = p.1 11 + p.1 12 + p.1 14 := by
  have hc : (Finset.univ.filter (fun i => P 8 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 8 - P i = -e m)) = {11,12,14} := by decide
  change start p (P 8) + ∑ t, lower p (P 8) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry9 (p : E S) : (lead p).1 9 = p.1 12 + p.1 13 + p.1 15 + p.2 1 := by
  have hc : (Finset.univ.filter (fun i => P 9 = P (j i))) = {1} := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 9 - P i = -e m)) = {12,13,15} := by decide
  change start p (P 9) + ∑ t, lower p (P 9) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry10 (p : E S) : (lead p).1 10 = p.1 14 + p.1 15 := by
  have hc : (Finset.univ.filter (fun i => P 10 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 10 - P i = -e m)) = {14,15} := by decide
  change start p (P 10) + ∑ t, lower p (P 10) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry11 (p : E S) : (lead p).1 11 = p.1 16 + p.1 18 := by
  have hc : (Finset.univ.filter (fun i => P 11 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 11 - P i = -e m)) = {16,18} := by decide
  change start p (P 11) + ∑ t, lower p (P 11) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry12 (p : E S) : (lead p).1 12 = p.1 16 + p.1 17 + p.1 19 := by
  have hc : (Finset.univ.filter (fun i => P 12 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 12 - P i = -e m)) = {16,17,19} := by decide
  change start p (P 12) + ∑ t, lower p (P 12) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry13 (p : E S) : (lead p).1 13 = p.1 17 + p.1 20 := by
  have hc : (Finset.univ.filter (fun i => P 13 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 13 - P i = -e m)) = {17,20} := by decide
  change start p (P 13) + ∑ t, lower p (P 13) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry14 (p : E S) : (lead p).1 14 = p.1 18 + p.1 19 := by
  have hc : (Finset.univ.filter (fun i => P 14 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 14 - P i = -e m)) = {18,19} := by decide
  change start p (P 14) + ∑ t, lower p (P 14) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry15 (p : E S) : (lead p).1 15 = p.1 19 + p.1 20 := by
  have hc : (Finset.univ.filter (fun i => P 15 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 15 - P i = -e m)) = {19,20} := by decide
  change start p (P 15) + ∑ t, lower p (P 15) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry16 (p : E S) : (lead p).1 16 = p.1 21 + p.1 22 := by
  have hc : (Finset.univ.filter (fun i => P 16 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 16 - P i = -e m)) = {21,22} := by decide
  change start p (P 16) + ∑ t, lower p (P 16) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry17 (p : E S) : (lead p).1 17 = p.1 21 + p.1 23 := by
  have hc : (Finset.univ.filter (fun i => P 17 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 17 - P i = -e m)) = {21,23} := by decide
  change start p (P 17) + ∑ t, lower p (P 17) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry18 (p : E S) : (lead p).1 18 = p.1 22 := by
  have hc : (Finset.univ.filter (fun i => P 18 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 18 - P i = -e m)) = {22} := by decide
  change start p (P 18) + ∑ t, lower p (P 18) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry19 (p : E S) : (lead p).1 19 = p.1 22 + p.1 23 + p.1 24 := by
  have hc : (Finset.univ.filter (fun i => P 19 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 19 - P i = -e m)) = {22,23,24} := by decide
  change start p (P 19) + ∑ t, lower p (P 19) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry20 (p : E S) : (lead p).1 20 = p.1 23 + p.2 2 := by
  have hc : (Finset.univ.filter (fun i => P 20 = P (j i))) = {2} := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 20 - P i = -e m)) = {23} := by decide
  change start p (P 20) + ∑ t, lower p (P 20) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry21 (p : E S) : (lead p).1 21 = p.1 25 := by
  have hc : (Finset.univ.filter (fun i => P 21 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 21 - P i = -e m)) = {25} := by decide
  change start p (P 21) + ∑ t, lower p (P 21) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry22 (p : E S) : (lead p).1 22 = p.1 25 + p.1 26 := by
  have hc : (Finset.univ.filter (fun i => P 22 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 22 - P i = -e m)) = {25,26} := by decide
  change start p (P 22) + ∑ t, lower p (P 22) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry23 (p : E S) : (lead p).1 23 = p.1 25 + p.1 27 := by
  have hc : (Finset.univ.filter (fun i => P 23 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 23 - P i = -e m)) = {25,27} := by decide
  change start p (P 23) + ∑ t, lower p (P 23) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry24 (p : E S) : (lead p).1 24 = p.1 26 + p.1 27 + p.2 3 := by
  have hc : (Finset.univ.filter (fun i => P 24 = P (j i))) = {3} := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 24 - P i = -e m)) = {26,27} := by decide
  change start p (P 24) + ∑ t, lower p (P 24) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry25 (p : E S) : (lead p).1 25 = p.1 29 := by
  have hc : (Finset.univ.filter (fun i => P 25 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 25 - P i = -e m)) = {29} := by decide
  change start p (P 25) + ∑ t, lower p (P 25) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry26 (p : E S) : (lead p).1 26 = p.1 28 + p.1 29 := by
  have hc : (Finset.univ.filter (fun i => P 26 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 26 - P i = -e m)) = {28,29} := by decide
  change start p (P 26) + ∑ t, lower p (P 26) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry27 (p : E S) : (lead p).1 27 = p.1 29 + p.1 30 := by
  have hc : (Finset.univ.filter (fun i => P 27 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 27 - P i = -e m)) = {29,30} := by decide
  change start p (P 27) + ∑ t, lower p (P 27) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry28 (p : E S) : (lead p).1 28 = p.1 31 := by
  have hc : (Finset.univ.filter (fun i => P 28 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 28 - P i = -e m)) = {31} := by decide
  change start p (P 28) + ∑ t, lower p (P 28) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry29 (p : E S) : (lead p).1 29 = p.1 31 + p.1 32 := by
  have hc : (Finset.univ.filter (fun i => P 29 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 29 - P i = -e m)) = {31,32} := by decide
  change start p (P 29) + ∑ t, lower p (P 29) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry30 (p : E S) : (lead p).1 30 = p.1 32 + p.2 4 := by
  have hc : (Finset.univ.filter (fun i => P 30 = P (j i))) = {4} := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 30 - P i = -e m)) = {32} := by decide
  change start p (P 30) + ∑ t, lower p (P 30) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry31 (p : E S) : (lead p).1 31 = p.1 33 := by
  have hc : (Finset.univ.filter (fun i => P 31 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 31 - P i = -e m)) = {33} := by decide
  change start p (P 31) + ∑ t, lower p (P 31) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry32 (p : E S) : (lead p).1 32 = p.1 33 + p.2 5 := by
  have hc : (Finset.univ.filter (fun i => P 32 = P (j i))) = {5} := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 32 - P i = -e m)) = {33} := by decide
  change start p (P 32) + ∑ t, lower p (P 32) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry33 (p : E S) : (lead p).1 33 = p.1 34 := by
  have hc : (Finset.univ.filter (fun i => P 33 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 33 - P i = -e m)) = {34} := by decide
  change start p (P 33) + ∑ t, lower p (P 33) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry34 (p : E S) : (lead p).1 34 = p.1 35 := by
  have hc : (Finset.univ.filter (fun i => P 34 = P (j i))) = ∅ := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 34 - P i = -e m)) = {35} := by decide
  change start p (P 34) + ∑ t, lower p (P 34) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
theorem entry35 (p : E S) : (lead p).1 35 = p.2 6 := by
  have hc : (Finset.univ.filter (fun i => P 35 = P (j i))) = {6} := by decide
  have hd : (Finset.univ.filter (fun i => ∃ m, P 35 - P i = -e m)) = ∅ := by decide
  change start p (P 35) + ∑ t, lower p (P 35) t = _
  rw [filtered,hc,hd]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  <;> ring
end
end NineB

namespace NineB
noncomputable section
open scoped Classical
variable {S : Type} [CommRing S]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem lead_eq (p : E S) : lead p = forward p := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    fin_cases i
    · exact entry0 p
    · exact entry1 p
    · exact entry2 p
    · exact entry3 p
    · exact entry4 p
    · exact entry5 p
    · exact entry6 p
    · exact entry7 p
    · exact entry8 p
    · exact entry9 p
    · exact entry10 p
    · exact entry11 p
    · exact entry12 p
    · exact entry13 p
    · exact entry14 p
    · exact entry15 p
    · exact entry16 p
    · exact entry17 p
    · exact entry18 p
    · exact entry19 p
    · exact entry20 p
    · exact entry21 p
    · exact entry22 p
    · exact entry23 p
    · exact entry24 p
    · exact entry25 p
    · exact entry26 p
    · exact entry27 p
    · exact entry28 p
    · exact entry29 p
    · exact entry30 p
    · exact entry31 p
    · exact entry32 p
    · exact entry33 p
    · exact entry34 p
    · exact entry35 p
  · funext m
    change ∑ i, cor p m i = _
    rw [filter_tor]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    fin_cases m
    · change ↑(P 0 0) * p.1 0 + (↑(P 1 0) * p.1 1 + (↑(P 2 0) * p.1 2 + (↑(P 3 0) * p.1 3 + (↑(P 4 0) * p.1 4 + (↑(P 5 0) * p.1 5))))) = p.1 5
      rw [show P 0 0 = 0 by decide,show P 1 0 = 0 by decide,show P 2 0 = 0 by decide,show P 3 0 = 0 by decide,show P 4 0 = 0 by decide,show P 5 0 = 1 by decide]
      simp
    · change ↑(P 0 1) * p.1 0 + (↑(P 1 1) * p.1 1 + (↑(P 2 1) * p.1 2 + (↑(P 3 1) * p.1 3 + (↑(P 4 1) * p.1 4 + (↑(P 5 1) * p.1 5))))) = p.1 4
      rw [show P 0 1 = 0 by decide,show P 1 1 = 0 by decide,show P 2 1 = 0 by decide,show P 3 1 = 0 by decide,show P 4 1 = 1 by decide,show P 5 1 = 0 by decide]
      simp
    · change ↑(P 0 2) * p.1 0 + (↑(P 1 2) * p.1 1 + (↑(P 2 2) * p.1 2 + (↑(P 3 2) * p.1 3 + (↑(P 4 2) * p.1 4 + (↑(P 5 2) * p.1 5))))) = p.1 3
      rw [show P 0 2 = 0 by decide,show P 1 2 = 0 by decide,show P 2 2 = 0 by decide,show P 3 2 = 1 by decide,show P 4 2 = 0 by decide,show P 5 2 = 0 by decide]
      simp
    · change ↑(P 0 3) * p.1 0 + (↑(P 1 3) * p.1 1 + (↑(P 2 3) * p.1 2 + (↑(P 3 3) * p.1 3 + (↑(P 4 3) * p.1 4 + (↑(P 5 3) * p.1 5))))) = p.1 2
      rw [show P 0 3 = 0 by decide,show P 1 3 = 0 by decide,show P 2 3 = 1 by decide,show P 3 3 = 0 by decide,show P 4 3 = 0 by decide,show P 5 3 = 0 by decide]
      simp
    · change ↑(P 0 4) * p.1 0 + (↑(P 1 4) * p.1 1 + (↑(P 2 4) * p.1 2 + (↑(P 3 4) * p.1 3 + (↑(P 4 4) * p.1 4 + (↑(P 5 4) * p.1 5))))) = p.1 1
      rw [show P 0 4 = 0 by decide,show P 1 4 = 1 by decide,show P 2 4 = 0 by decide,show P 3 4 = 0 by decide,show P 4 4 = 0 by decide,show P 5 4 = 0 by decide]
      simp
    · change ↑(P 0 5) * p.1 0 + (↑(P 1 5) * p.1 1 + (↑(P 2 5) * p.1 2 + (↑(P 3 5) * p.1 3 + (↑(P 4 5) * p.1 4 + (↑(P 5 5) * p.1 5))))) = p.1 0
      rw [show P 0 5 = 1 by decide,show P 1 5 = 0 by decide,show P 2 5 = 0 by decide,show P 3 5 = 0 by decide,show P 4 5 = 0 by decide,show P 5 5 = 0 by decide]
      simp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem inv_filter {p q : O S} {n : ℤ} (h : agree n p q) :
    same n (inverse p) (inverse q) := by
  have hslot : ht (P 12) = 3 := by decide
  constructor
  · intro i hi;fin_cases i
    · have hz : 1 ≤ n := by exact le_trans (by decide) hi
      exact (congrFun (h.2.1 (by omega)) 5)
    · have hz : 1 ≤ n := by exact le_trans (by decide) hi
      exact (congrFun (h.2.1 (by omega)) 4)
    · have hz : 1 ≤ n := by exact le_trans (by decide) hi
      exact (congrFun (h.2.1 (by omega)) 3)
    · have hz : 1 ≤ n := by exact le_trans (by decide) hi
      exact (congrFun (h.2.1 (by omega)) 2)
    · have hz : 1 ≤ n := by exact le_trans (by decide) hi
      exact (congrFun (h.2.1 (by omega)) 1)
    · have hz : 1 ≤ n := by exact le_trans (by decide) hi
      exact (congrFun (h.2.1 (by omega)) 0)
    · have hz : 2 ≤ n := by exact le_trans (by decide) hi
      have h0 : NineB.ht (P 0) = 1 := by decide
      exact (h.1 0 (by omega))
    · have hz : 2 ≤ n := by exact le_trans (by decide) hi
      have h0 : NineB.ht (P 0) = 1 := by decide
      have h1 : NineB.ht (P 1) = 1 := by decide
      have h3 : NineB.ht (P 3) = 1 := by decide
      have h4 : NineB.ht (P 4) = 1 := by decide
      have h5 : NineB.ht (P 5) = 1 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 0 (by omega)) (h.1 1 (by omega))) (h.1 3 (by omega))) (h.1 4 (by omega))) (h.1 5 (by omega)))
    · have hz : 2 ≤ n := by exact le_trans (by decide) hi
      have h0 : NineB.ht (P 0) = 1 := by decide
      have h1 : NineB.ht (P 1) = 1 := by decide
      exact (congrArg₂ (· + ·) (h.1 0 (by omega)) (h.1 1 (by omega)))
    · have hz : 2 ≤ n := by exact le_trans (by decide) hi
      have h0 : NineB.ht (P 0) = 1 := by decide
      have h1 : NineB.ht (P 1) = 1 := by decide
      have h4 : NineB.ht (P 4) = 1 := by decide
      have h5 : NineB.ht (P 5) = 1 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 0 (by omega)) (h.1 1 (by omega))) (h.1 4 (by omega))) (h.1 5 (by omega)))
    · have hz : 2 ≤ n := by exact le_trans (by decide) hi
      have h4 : NineB.ht (P 4) = 1 := by decide
      exact (h.1 4 (by omega))
    · have hz : 3 ≤ n := by exact le_trans (by decide) hi
      have h6 : NineB.ht (P 6) = 2 := by decide
      exact (h.1 6 (by omega))
    · have hz : 3 ≤ n := by exact le_trans (by decide) hi
      exact (h.2.2 (by omega))
    · have hz : 3 ≤ n := by exact le_trans (by decide) hi
      have h7 : NineB.ht (P 7) = 2 := by decide
      exact (h.1 7 (by omega))
    · have hz : 3 ≤ n := by exact le_trans (by decide) hi
      have h6 : NineB.ht (P 6) = 2 := by decide
      have h8 : NineB.ht (P 8) = 2 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 6 (by omega)) (h.1 8 (by omega))) (h.2.2 (by omega)))
    · have hz : 3 ≤ n := by exact le_trans (by decide) hi
      have h6 : NineB.ht (P 6) = 2 := by decide
      have h8 : NineB.ht (P 8) = 2 := by decide
      have h10 : NineB.ht (P 10) = 2 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 6 (by omega)) (h.1 8 (by omega))) (h.1 10 (by omega))) (h.2.2 (by omega)))
    · have hz : 4 ≤ n := by exact le_trans (by decide) hi
      have h12 : NineB.ht (P 12) = 3 := by decide
      have h13 : NineB.ht (P 13) = 3 := by decide
      have h15 : NineB.ht (P 15) = 3 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 12 (by omega)) (h.1 13 (by omega))) (h.1 15 (by omega)))
    · have hz : 4 ≤ n := by exact le_trans (by decide) hi
      have h11 : NineB.ht (P 11) = 3 := by decide
      have h12 : NineB.ht (P 12) = 3 := by decide
      have h14 : NineB.ht (P 14) = 3 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 11 (by omega)) (h.1 12 (by omega))) (h.1 14 (by omega)))
    · have hz : 4 ≤ n := by exact le_trans (by decide) hi
      have h11 : NineB.ht (P 11) = 3 := by decide
      have h12 : NineB.ht (P 12) = 3 := by decide
      have h13 : NineB.ht (P 13) = 3 := by decide
      have h15 : NineB.ht (P 15) = 3 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 11 (by omega)) (h.1 12 (by omega))) (h.1 13 (by omega))) (h.1 15 (by omega)))
    · have hz : 4 ≤ n := by exact le_trans (by decide) hi
      have h11 : NineB.ht (P 11) = 3 := by decide
      have h12 : NineB.ht (P 12) = 3 := by decide
      have h13 : NineB.ht (P 13) = 3 := by decide
      have h14 : NineB.ht (P 14) = 3 := by decide
      have h15 : NineB.ht (P 15) = 3 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 11 (by omega)) (h.1 12 (by omega))) (h.1 13 (by omega))) (h.1 14 (by omega))) (h.1 15 (by omega)))
    · have hz : 4 ≤ n := by exact le_trans (by decide) hi
      have h11 : NineB.ht (P 11) = 3 := by decide
      have h12 : NineB.ht (P 12) = 3 := by decide
      have h13 : NineB.ht (P 13) = 3 := by decide
      have h14 : NineB.ht (P 14) = 3 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 11 (by omega)) (h.1 12 (by omega))) (h.1 13 (by omega))) (h.1 14 (by omega)))
    · have hz : 5 ≤ n := by exact le_trans (by decide) hi
      have h16 : NineB.ht (P 16) = 4 := by decide
      have h18 : NineB.ht (P 18) = 4 := by decide
      exact (congrArg₂ (· + ·) (h.1 16 (by omega)) (h.1 18 (by omega)))
    · have hz : 5 ≤ n := by exact le_trans (by decide) hi
      have h18 : NineB.ht (P 18) = 4 := by decide
      exact (h.1 18 (by omega))
    · have hz : 5 ≤ n := by exact le_trans (by decide) hi
      have h16 : NineB.ht (P 16) = 4 := by decide
      have h17 : NineB.ht (P 17) = 4 := by decide
      have h18 : NineB.ht (P 18) = 4 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 16 (by omega)) (h.1 17 (by omega))) (h.1 18 (by omega)))
    · have hz : 5 ≤ n := by exact le_trans (by decide) hi
      have h16 : NineB.ht (P 16) = 4 := by decide
      have h17 : NineB.ht (P 17) = 4 := by decide
      have h19 : NineB.ht (P 19) = 4 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 16 (by omega)) (h.1 17 (by omega))) (h.1 19 (by omega)))
    · have hz : 6 ≤ n := by exact le_trans (by decide) hi
      have h21 : NineB.ht (P 21) = 5 := by decide
      exact (h.1 21 (by omega))
    · have hz : 6 ≤ n := by exact le_trans (by decide) hi
      have h21 : NineB.ht (P 21) = 5 := by decide
      have h22 : NineB.ht (P 22) = 5 := by decide
      exact (congrArg₂ (· + ·) (h.1 21 (by omega)) (h.1 22 (by omega)))
    · have hz : 6 ≤ n := by exact le_trans (by decide) hi
      have h21 : NineB.ht (P 21) = 5 := by decide
      have h23 : NineB.ht (P 23) = 5 := by decide
      exact (congrArg₂ (· + ·) (h.1 21 (by omega)) (h.1 23 (by omega)))
    · have hz : 7 ≤ n := by exact le_trans (by decide) hi
      have h25 : NineB.ht (P 25) = 6 := by decide
      have h26 : NineB.ht (P 26) = 6 := by decide
      exact (congrArg₂ (· + ·) (h.1 25 (by omega)) (h.1 26 (by omega)))
    · have hz : 7 ≤ n := by exact le_trans (by decide) hi
      have h25 : NineB.ht (P 25) = 6 := by decide
      exact (h.1 25 (by omega))
    · have hz : 7 ≤ n := by exact le_trans (by decide) hi
      have h25 : NineB.ht (P 25) = 6 := by decide
      have h27 : NineB.ht (P 27) = 6 := by decide
      exact (congrArg₂ (· + ·) (h.1 25 (by omega)) (h.1 27 (by omega)))
    · have hz : 8 ≤ n := by exact le_trans (by decide) hi
      have h28 : NineB.ht (P 28) = 7 := by decide
      exact (h.1 28 (by omega))
    · have hz : 8 ≤ n := by exact le_trans (by decide) hi
      have h28 : NineB.ht (P 28) = 7 := by decide
      have h29 : NineB.ht (P 29) = 7 := by decide
      exact (congrArg₂ (· + ·) (h.1 28 (by omega)) (h.1 29 (by omega)))
    · have hz : 9 ≤ n := by exact le_trans (by decide) hi
      have h31 : NineB.ht (P 31) = 8 := by decide
      exact (h.1 31 (by omega))
    · have hz : 10 ≤ n := by exact le_trans (by decide) hi
      have h33 : NineB.ht (P 33) = 9 := by decide
      exact (h.1 33 (by omega))
    · have hz : 11 ≤ n := by exact le_trans (by decide) hi
      have h34 : NineB.ht (P 34) = 10 := by decide
      exact (h.1 34 (by omega))
  · intro i hi;fin_cases i
    · have hz : 2 ≤ n := by exact le_trans (by decide) (Int.add_one_le_of_lt hi)
      have h0 : NineB.ht (P 0) = 1 := by decide
      have h1 : NineB.ht (P 1) = 1 := by decide
      have h2 : NineB.ht (P 2) = 1 := by decide
      have h3 : NineB.ht (P 3) = 1 := by decide
      have h4 : NineB.ht (P 4) = 1 := by decide
      have h5 : NineB.ht (P 5) = 1 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 0 (by omega)) (h.1 1 (by omega))) (h.1 2 (by omega))) (h.1 3 (by omega))) (h.1 4 (by omega))) (h.1 5 (by omega)))
    · have hz : 3 ≤ n := by exact le_trans (by decide) (Int.add_one_le_of_lt hi)
      have h6 : NineB.ht (P 6) = 2 := by decide
      have h7 : NineB.ht (P 7) = 2 := by decide
      have h8 : NineB.ht (P 8) = 2 := by decide
      have h9 : NineB.ht (P 9) = 2 := by decide
      have h10 : NineB.ht (P 10) = 2 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 6 (by omega)) (h.1 7 (by omega))) (h.1 8 (by omega))) (h.1 9 (by omega))) (h.1 10 (by omega)))
    · have hz : 5 ≤ n := by exact le_trans (by decide) (Int.add_one_le_of_lt hi)
      have h16 : NineB.ht (P 16) = 4 := by decide
      have h17 : NineB.ht (P 17) = 4 := by decide
      have h18 : NineB.ht (P 18) = 4 := by decide
      have h20 : NineB.ht (P 20) = 4 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 16 (by omega)) (h.1 17 (by omega))) (h.1 18 (by omega))) (h.1 20 (by omega)))
    · have hz : 6 ≤ n := by exact le_trans (by decide) (Int.add_one_le_of_lt hi)
      have h22 : NineB.ht (P 22) = 5 := by decide
      have h23 : NineB.ht (P 23) = 5 := by decide
      have h24 : NineB.ht (P 24) = 5 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 22 (by omega)) (h.1 23 (by omega))) (h.1 24 (by omega)))
    · have hz : 8 ≤ n := by exact le_trans (by decide) (Int.add_one_le_of_lt hi)
      have h28 : NineB.ht (P 28) = 7 := by decide
      have h29 : NineB.ht (P 29) = 7 := by decide
      have h30 : NineB.ht (P 30) = 7 := by decide
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.1 28 (by omega)) (h.1 29 (by omega))) (h.1 30 (by omega)))
    · have hz : 9 ≤ n := by exact le_trans (by decide) (Int.add_one_le_of_lt hi)
      have h31 : NineB.ht (P 31) = 8 := by decide
      have h32 : NineB.ht (P 32) = 8 := by decide
      exact (congrArg₂ (· + ·) (h.1 31 (by omega)) (h.1 32 (by omega)))
    · have hz : 12 ≤ n := by exact le_trans (by decide) (Int.add_one_le_of_lt hi)
      have h35 : NineB.ht (P 35) = 11 := by decide
      exact (h.1 35 (by omega))

variable [CharP S 2]
theorem twoS (S : Type) [CommRing S] [CharP S 2] : (2:S) = 0 := by
  rw [← one_add_one_eq_two,CharTwo.add_self_eq_zero]
theorem threeS (S : Type) [CommRing S] [CharP S 2] : (3:S) = 1 := by
  rw [show (3:S) = 2+1 by ring,twoS,zero_add]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem leftInv (p : E S) : inverse (lead p) = p := by
  rw [lead_eq]
  refine Prod.ext ?_ ?_
  · funext i
    fin_cases i
    · change (p.1 0) = p.1 0
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 1) = p.1 1
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 2) = p.1 2
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 3) = p.1 3
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 4) = p.1 4
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 5) = p.1 5
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 6) = p.1 6
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 6) + (p.1 6 + p.1 8) + (p.1 7 + p.1 9) + (p.1 10) + (p.1 8 + p.1 9 + p.1 10) = p.1 7
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 6) + (p.1 6 + p.1 8) = p.1 8
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 6) + (p.1 6 + p.1 8) + (p.1 10) + (p.1 8 + p.1 9 + p.1 10) = p.1 9
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 10) = p.1 10
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 11) = p.1 11
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 12) = p.1 12
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 13) = p.1 13
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 11) + (p.1 11 + p.1 12 + p.1 14) + (p.1 12) = p.1 14
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 11) + (p.1 11 + p.1 12 + p.1 14) + (p.1 14 + p.1 15) + (p.1 12) = p.1 15
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 16 + p.1 17 + p.1 19) + (p.1 17 + p.1 20) + (p.1 19 + p.1 20) = p.1 16
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 16 + p.1 18) + (p.1 16 + p.1 17 + p.1 19) + (p.1 18 + p.1 19) = p.1 17
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 16 + p.1 18) + (p.1 16 + p.1 17 + p.1 19) + (p.1 17 + p.1 20) + (p.1 19 + p.1 20) = p.1 18
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 16 + p.1 18) + (p.1 16 + p.1 17 + p.1 19) + (p.1 17 + p.1 20) + (p.1 18 + p.1 19) + (p.1 19 + p.1 20) = p.1 19
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 16 + p.1 18) + (p.1 16 + p.1 17 + p.1 19) + (p.1 17 + p.1 20) + (p.1 18 + p.1 19) = p.1 20
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 21 + p.1 22) + (p.1 22) = p.1 21
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 22) = p.1 22
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 21 + p.1 22) + (p.1 21 + p.1 23) + (p.1 22) = p.1 23
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 21 + p.1 22) + (p.1 21 + p.1 23) + (p.1 22 + p.1 23 + p.1 24) = p.1 24
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 25) = p.1 25
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 25) + (p.1 25 + p.1 26) = p.1 26
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 25) + (p.1 25 + p.1 27) = p.1 27
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 29) + (p.1 28 + p.1 29) = p.1 28
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 29) = p.1 29
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 29) + (p.1 29 + p.1 30) = p.1 30
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 31) = p.1 31
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 31) + (p.1 31 + p.1 32) = p.1 32
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 33) = p.1 33
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 34) = p.1 34
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 35) = p.1 35
      first | rfl | (ring_nf; simp [twoS,threeS])
  · funext i
    fin_cases i
    · change (p.1 6) + (p.1 6 + p.1 8) + (p.1 7 + p.2 0) + (p.1 7 + p.1 9) + (p.1 10) + (p.1 8 + p.1 9 + p.1 10) = p.2 0
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 11) + (p.1 13) + (p.1 11 + p.1 12 + p.1 14) + (p.1 12 + p.1 13 + p.1 15 + p.2 1) + (p.1 14 + p.1 15) = p.2 1
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 21 + p.1 22) + (p.1 21 + p.1 23) + (p.1 22) + (p.1 23 + p.2 2) = p.2 2
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 25 + p.1 26) + (p.1 25 + p.1 27) + (p.1 26 + p.1 27 + p.2 3) = p.2 3
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 31) + (p.1 31 + p.1 32) + (p.1 32 + p.2 4) = p.2 4
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.1 33) + (p.1 33 + p.2 5) = p.2 5
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (p.2 6) = p.2 6
      first | rfl | (ring_nf; simp [twoS,threeS])
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem rightInv (y : O S) : lead (inverse y) = y := by
  rw [lead_eq]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    fin_cases i
    · change (y.1 0) = y.1 0
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 0) + (y.1 0 + y.1 1) = y.1 1
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 0 + y.1 1 + y.1 3 + y.1 4 + y.1 5) + (y.1 0 + y.1 1 + y.1 2 + y.1 3 + y.1 4 + y.1 5) = y.1 2
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 0 + y.1 1 + y.1 3 + y.1 4 + y.1 5) + (y.1 0 + y.1 1 + y.1 4 + y.1 5) = y.1 3
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 4) = y.1 4
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 0 + y.1 1) + (y.1 0 + y.1 1 + y.1 4 + y.1 5) + (y.1 4) = y.1 5
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 6) = y.1 6
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 7) = y.1 7
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 6) + (y.2.2) + (y.1 6 + y.1 8 + y.2.2) = y.1 8
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.2.2) + (y.1 7) + (y.1 6 + y.1 8 + y.1 10 + y.2.2) + (y.1 6 + y.1 7 + y.1 8 + y.1 9 + y.1 10) = y.1 9
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 6 + y.1 8 + y.2.2) + (y.1 6 + y.1 8 + y.1 10 + y.2.2) = y.1 10
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 12 + y.1 13 + y.1 15) + (y.1 11 + y.1 12 + y.1 13 + y.1 15) = y.1 11
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 12 + y.1 13 + y.1 15) + (y.1 11 + y.1 12 + y.1 14) + (y.1 11 + y.1 12 + y.1 13 + y.1 14 + y.1 15) = y.1 12
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 11 + y.1 12 + y.1 14) + (y.1 11 + y.1 12 + y.1 13 + y.1 14) = y.1 13
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 11 + y.1 12 + y.1 13 + y.1 15) + (y.1 11 + y.1 12 + y.1 13 + y.1 14 + y.1 15) = y.1 14
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 11 + y.1 12 + y.1 13 + y.1 14 + y.1 15) + (y.1 11 + y.1 12 + y.1 13 + y.1 14) = y.1 15
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 16 + y.1 18) + (y.1 18) = y.1 16
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 16 + y.1 18) + (y.1 16 + y.1 17 + y.1 18) = y.1 17
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 18) = y.1 18
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 18) + (y.1 16 + y.1 17 + y.1 18) + (y.1 16 + y.1 17 + y.1 19) = y.1 19
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 16 + y.1 17 + y.1 18) + (y.1 16 + y.1 17 + y.1 18 + y.1 20) = y.1 20
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 21) = y.1 21
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 21) + (y.1 21 + y.1 22) = y.1 22
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 21) + (y.1 21 + y.1 23) = y.1 23
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 21 + y.1 22) + (y.1 21 + y.1 23) + (y.1 22 + y.1 23 + y.1 24) = y.1 24
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 25) = y.1 25
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 25 + y.1 26) + (y.1 25) = y.1 26
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 25) + (y.1 25 + y.1 27) = y.1 27
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 28) = y.1 28
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 28) + (y.1 28 + y.1 29) = y.1 29
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 28 + y.1 29) + (y.1 28 + y.1 29 + y.1 30) = y.1 30
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 31) = y.1 31
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 31) + (y.1 31 + y.1 32) = y.1 32
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 33) = y.1 33
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 34) = y.1 34
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.1 35) = y.1 35
      first | rfl | (ring_nf; simp [twoS,threeS])
  · funext i
    fin_cases i
    · change (y.2.1 0) = y.2.1 0
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.2.1 1) = y.2.1 1
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.2.1 2) = y.2.1 2
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.2.1 3) = y.2.1 3
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.2.1 4) = y.2.1 4
      first | rfl | (ring_nf; simp [twoS,threeS])
    · change (y.2.1 5) = y.2.1 5
      first | rfl | (ring_nf; simp [twoS,threeS])
end
end NineB

namespace NineB
noncomputable section
open scoped Classical
variable {S : Type} [CommRing S] [CharP S 2]
def update (y : O S) (p : E S) := inverse (y - (full p - lead p))
theorem step {p q : E S} {n : ℤ} (hn : 0 ≤ n) (h : same n p q) (y : O S) :
    same (n+1) (update y p) (update y q) := by
  have hl := main_lead hn h
  apply inv_filter
  refine ⟨fun i hi => ?_,fun hi => ?_,fun hi => ?_⟩
  · have he : (full p).1 i - (full q).1 i = (lead p).1 i - (lead q).1 i := hl.1 i hi
    change y.1 i - ((full p).1 i - (lead p).1 i) = y.1 i - ((full q).1 i - (lead q).1 i)
    rw [sub_right_inj,sub_eq_iff_eq_add];linear_combination he
  · have he : (full p).2.1 - (full q).2.1 = (lead p).2.1 - (lead q).2.1 := hl.2.1 hi
    change y.2.1 - ((full p).2.1 - (lead p).2.1) = y.2.1 - ((full q).2.1 - (lead q).2.1)
    rw [sub_right_inj,sub_eq_iff_eq_add];linear_combination he
  · simp [full,lead]
theorem fixed (p : E S) (y : O S) : update y p = p ↔ full p = y := by
  constructor
  · intro h
    have he := congrArg lead h
    rw [update,rightInv] at he
    calc
      full p = lead p + (full p - lead p) := by ring
      _ = y := (sub_eq_iff_eq_add.mp he).symm
  · rintro rfl
    rw [update,sub_sub_cancel,leftInv]
theorem firstSame (p q : E S) : same 0 p q :=
  ⟨fun i hi => by have := positive i;omega,fun i hi => by have := positive (j i);omega⟩
theorem lastSame {p q : E S} (h : same 12 p q) : p = q :=
  Prod.ext (funext fun i => h.1 i (by have := positive i;omega))
    (funext fun i => h.2 i (by have := positive (j i);omega))
theorem uniqueFull (y : O S) : ∃! p : E S, full p = y := by
  have he (n : ℕ) : ∃ p : E S, same n (update y p) p := by
    induction n with
    | zero => exact ⟨0,firstSame _ _⟩
    | succ n ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨update y p,by rw [Nat.cast_succ];exact step (by omega) hp y⟩
  obtain ⟨p,hp⟩ := he 12
  have hfix : update y p = p := lastSame hp
  refine ⟨p,(fixed _ _).mp hfix,fun q hq => ?_⟩
  have hf := (fixed q y).mpr hq
  have hu (n : ℕ) : same n q p := by
    induction n with
    | zero => exact firstSame _ _
    | succ n ih =>
      rw [Nat.cast_succ]
      simpa only [hf,hfix] using step (by omega) ih y
  exact lastSame (hu 12)
theorem coeff {m : ℕ} {u : Fin m → S} (h : ∀ l : Fin m → S, (∑ i, l i * u i) = 0) :
    u = 0 := by
  funext i
  simpa [Pi.single_apply] using h (Pi.single i 1)
end
end NineB
