import Conjectures.LanglandsBridges.MovingMinusculeFullCriticalChart.Normalization

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 31.8(1), pp. 1605–1608. -/

namespace NineB
noncomputable section
open scoped Classical
variable {S : Type} [CommRing S]
def word := List.ofFn (fun i : V => i)
def readAt (x : Fin 7 → S) (v : V → S) (n : ℕ) :=
  (word.take n).foldl (fun z i => action z (a i) (v i)) (init x)
def read (x : Fin 7 → S) (v : V → S) :=
  word.foldl (fun z i => action z (a i) (v i)) (init x)
theorem read_last (x : Fin 7 → S) (v : V → S) : readAt x v 16 = read x v := by
  rw [readAt,List.take_of_length_le (by simp [word])];rfl
theorem read_next (x : Fin 7 → S) (v : V → S) {n : ℕ} (h : n < 16) :
    readAt x v (n+1) = action (readAt x v n) (a ⟨n,h⟩) (v ⟨n,h⟩) := by
  rw [readAt,word,List.take_succ_eq_append_getElem (by simpa using h),List.foldl_append,
    List.getElem_ofFn];rfl
theorem grade (i : V) : a i 3 = 1 := by fin_cases i <;> decide
theorem coef (i : Fin 7) : 0 ≤ P (j i) 3 := by fin_cases i <;> decide
theorem a0 : a 0 = e 3 := by decide
theorem uniq (i : V) : a i = e 3 ↔ i = 0 := by fin_cases i <;> decide
theorem ainj : Function.Injective a := by
  have h : ∀ i j : V, a i = a j → i = j := by decide
  exact fun i j => h i j
theorem negative {s : D} (hs : s 3 < 0) (x : Fin 7 → S) (v : V → S) {n : ℕ} (hn : n ≤ 16) :
    (readAt x v n).1 s = if s = -e 3 then 1 else 0 := by
  induction n generalizing s with
  | zero =>
    have he : simple s ↔ s = -e 3 := by
      refine ⟨?_,fun h => ⟨3,h⟩⟩
      rintro ⟨i,rfl⟩
      by_cases hi : i=3
      · rw [hi]
      · simp [e,Pi.single_apply,Ne.symm hi] at hs
    have h (i : Fin 7) : s ≠ P (j i) := by intro e;rw [e] at hs;have := coef i;omega
    simp [readAt,init,he,h]
  | succ n ih =>
    let i : V := ⟨n,by omega⟩
    have hd : (s-a i) 3 < -1 := by rw [Pi.sub_apply,grade];omega
    have he : s-a i ≠ -e 3 := by intro h;rw [h] at hd;simp [e] at hd
    have hx : s ≠ a i := by intro h;rw [h,grade] at hs;omega
    rw [read_next _ _ (by omega)]
    change (action (readAt x v n) (a i) (v i)).1 s = _
    simp [action,ih (show (s-a i) 3 < 0 by omega) (by omega),he,hx,ih hs (by omega)]
theorem opposite (x : Fin 7 → S) (v : V → S) {n : ℕ} (hn : n ≤ 16) (i : V) :
    (readAt x v n).1 (-a i) = if i=0 then 1 else 0 := by
  rw [negative (by simp [grade]) _ _ hn];simp [uniq]
theorem tor (x : Fin 7 → S) (v : V → S) {n : ℕ} (hn : n ≤ 16) (m : Fin 6) :
    (readAt x v n).2 m = if 0<n ∧ m=3 then v 0 else 0 := by
  induction n with
  | zero => simp [readAt,init]
  | succ n ih =>
    rw [read_next _ _ (by omega)]
    simp only [action,ih (by omega),opposite (n:=n) x v (by omega)]
    cases n with
    | zero => simp [a0,e,Pi.single_apply]
    | succ n => simp [Fin.ext_iff]
theorem torRead (x : Fin 7 → S) (v : V → S) : (read x v).2 3 = v 0 := by
  rw [← read_last,tor _ _ (by decide),ite_eq_left (by decide)]
def pre (n : ℕ) := Finset.univ.filter fun i : V => i.val < n
theorem pre_next {n : ℕ} (hn : n < 16) : pre (n+1) = insert (⟨n,hn⟩ : V) (pre n) := by
  ext i;simp [pre,Fin.ext_iff];omega
theorem pre_last : pre 16 = Finset.univ := by ext i;simp [pre,i.isLt]
theorem middle {s : D} (hs : s 3 = 0) (x : Fin 7 → S) (v : V → S) {n : ℕ} (hn : n ≤ 16) :
    (readAt x v n).1 s = (init x).1 s +
      ∑ i ∈ pre n, if s-a i = -e 3 then v i else 0 := by
  induction n with
  | zero => simp [readAt,pre]
  | succ n ih =>
    let i : V := ⟨n,by omega⟩
    have hd : (s-a i) 3 < 0 := by simp [hs,grade]
    have he : s ≠ a i := by intro h;rw [h,grade] at hs;omega
    rw [read_next _ _ (by omega),pre_next (by omega),Finset.sum_insert (by simp [pre])]
    change (action (readAt x v n) (a i) (v i)).1 s = _
    simp only [action,he,ite_false,add_zero,ih (by omega),negative (n:=n) hd x v (by omega),add_assoc]
    rw [add_comm (∑ j ∈ pre n, if s-a j = -e 3 then v j else 0)]
    by_cases h : s-a i = -e 3
    · have hr := rt_simple (r:=s-a i) ⟨3,h⟩
      rw [ite_eq_left hr,ite_eq_left h,mul_one];simp only [show s - a (⟨n,by omega⟩:V) = -e 3 from h,ite_true];rfl
    · have hx : s - a (⟨n,by omega⟩:V) ≠ -e 3 := h
      simp [h,hx]
end
end NineB

namespace NineB
noncomputable section
open scoped Classical
variable {S : Type} [CommRing S]
def special (v : V → S) (i : V) := if i=0 then v i ^ 2 else v i * ((pair (a i) 3 : S)*v 0)
def inc (x : Fin 7 → S) (v : V → S) (m i : V) :=
  (if rt (a m-a i) then v i * ((init x).1 (a m-a i) +
    ∑ j ∈ pre i.val, if a m-a i-a j = -e 3 then v j else 0) else 0) +
  (if m=i then special v i else 0)
theorem tor_pair (x : Fin 7 → S) (v : V → S) (i : V) :
    v i * (∑ m, (pair (a i) m : S) * (readAt x v i.val).2 m) +
    v i ^ 2 * (readAt x v i.val).1 (-a i) = special v i := by
  have hn : i.val ≤ 16 := i.isLt.le
  rw [opposite x v hn]
  by_cases h : i=0
  · subst i;simp [special,readAt,init]
  · have hp : 0 < i.val := by exact Nat.pos_of_ne_zero (fun he => h (Fin.ext he))
    simp [special,h,tor x v hn,hp,mul_ite]
theorem outside (x : Fin 7 → S) (v : V → S) (m : V) {n : ℕ} (hn : n ≤ 16) :
    (readAt x v n).1 (a m) = (init x).1 (a m) + ∑ i ∈ pre n, inc x v m i := by
  induction n with
  | zero => simp [readAt,pre]
  | succ n ih =>
    let i : V := ⟨n,by omega⟩
    have hd : (a m-a i) 3 = 0 := by simp [grade]
    rw [read_next _ _ (by omega),pre_next (by omega),Finset.sum_insert (by simp [pre])]
    change (action (readAt x v n) (a i) (v i)).1 (a m) = (init x).1 (a m) + (inc x v m i + _)
    simp only [action,ih (by omega),ainj.eq_iff]
    rw [middle (n:=n) hd x v (by omega),tor_pair x v i]
    rw [inc,add_assoc,add_assoc,add_comm (∑ j ∈ pre n, inc x v m j)]
end
end NineB

namespace NineB
noncomputable section
open scoped Classical
variable {S : Type} [CommRing S]
local instance (r : D) : Decidable (rt r) := by unfold rt;infer_instance
def direct (m : V) := Finset.univ.filter fun t => a m = P (j t)
def lin (m : V) := Finset.univ.filter fun i => ∃ k, a m-a i = -e k
def mixed (m : V) := (Finset.univ ×ˢ Finset.univ).filter fun u : V × Fin 7 => a m-a u.1 = P (j u.2)
def quad (m : V) := (Finset.univ ×ˢ Finset.univ).filter fun u : V × V =>
    u.2 < u.1 ∧ a m-a u.1-a u.2 = -e 3 ∧ rt (a m-a u.1)
theorem p_rt (i : Fin 7) : rt (P (j i)) := by unfold rt;fin_cases i <;> decide
theorem calc_inc (x : Fin 7 → S) (v : V → S) (m i : V) :
    inc x v m i = (if ∃ k, a m-a i = -e k then v i else 0) +
      (∑ t, if a m-a i = P (j t) then v i * x t else 0) +
      (∑ l, if l < i ∧ a m-a i-a l = -e 3 ∧ rt (a m-a i) then v i * v l else 0) +
      (if m=i then special v i else 0) := by
  unfold inc
  by_cases hr : rt (a m-a i)
  · rw [ite_eq_left hr,init,mul_add,mul_add,Finset.mul_sum,Finset.mul_sum,pre,Finset.sum_filter]
    have hs : (if simple (a m-a i) then (1:S) else 0) =
        if ∃ k, a m-a i = -e k then 1 else 0 := by
      split <;> split <;> first | rfl | contradiction
    rw [hs];simp [mul_ite,hr,ite_and]
  · have h : ¬ simple (a m-a i) := fun he => hr (rt_simple he)
    have he (t : Fin 7) : a m-a i ≠ P (j t) := fun e => hr (e.symm ▸ p_rt t)
    unfold simple at h
    simp [hr,h,he]
theorem expand (x : Fin 7 → S) (v : V → S) (m : V) :
    (read x v).1 (a m) = (∑ t ∈ direct m, x t) + ((∑ i ∈ lin m, v i) +
      (∑ u ∈ mixed m, v u.1 * x u.2) + (∑ u ∈ quad m, v u.1 * v u.2) + special v m) := by
  have hn : ¬ simple (a m) := by
    rintro ⟨i,h⟩
    have he := grade m;rw [h] at he
    by_cases hi : i=3
    · simp [e,hi] at he
    · simp [e,Ne.symm hi] at he
  rw [← read_last,outside _ _ _ (by decide),pre_last]
  simp only [direct,lin,mixed,quad,Finset.sum_filter,Finset.sum_product,calc_inc,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,init,hn,ite_false,zero_add]
end
end NineB

namespace NineB
noncomputable section
open scoped Classical
variable {S : Type} [CommRing S]
set_option maxHeartbeats 1500000 in
theorem row0 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 0) = x 0 + v 1 + v 0 ^ 2 := by
  have h1 : direct 0 = {0} := by decide
  have h2 : lin 0 = {1} := by decide
  have h3 : mixed 0 = ∅ := by decide
  have h4 : quad 0 = ∅ := by decide
  have hc : pair (a 0) 3 = 2 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_true,Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row1 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 1) = v 2 + v 1 * v 0 := by
  have h1 : direct 1 = ∅ := by decide
  have h2 : lin 1 = {2} := by decide
  have h3 : mixed 1 = ∅ := by decide
  have h4 : quad 1 = ∅ := by decide
  have hc : pair (a 1) 3 = 1 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (1 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row2 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 2) = v 3 + v 4 + v 0 * x 1 + v 2 * v 0 := by
  have h1 : direct 2 = ∅ := by decide
  have h2 : lin 2 = {3,4} := by decide
  have h3 : mixed 2 = {(0, 1)} := by decide
  have h4 : quad 2 = ∅ := by decide
  have hc : pair (a 2) 3 = 1 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (2 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row3 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 3) = v 5 + v 8 + v 3 * v 0 := by
  have h1 : direct 3 = ∅ := by decide
  have h2 : lin 3 = {5,8} := by decide
  have h3 : mixed 3 = ∅ := by decide
  have h4 : quad 3 = ∅ := by decide
  have hc : pair (a 3) 3 = 1 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (3 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row4 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 4) = x 2 + v 5 + v 4 * v 0 := by
  have h1 : direct 4 = {2} := by decide
  have h2 : lin 4 = {5} := by decide
  have h3 : mixed 4 = ∅ := by decide
  have h4 : quad 4 = ∅ := by decide
  have hc : pair (a 4) 3 = 1 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (4 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row5 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 5) = v 6 + v 9 + v 5 * v 0 := by
  have h1 : direct 5 = ∅ := by decide
  have h2 : lin 5 = {6,9} := by decide
  have h3 : mixed 5 = ∅ := by decide
  have h4 : quad 5 = ∅ := by decide
  have hc : pair (a 5) 3 = 1 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (5 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row6 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 6) = v 7 + v 10 + v 0 * x 3 + v 6 * v 0 := by
  have h1 : direct 6 = ∅ := by decide
  have h2 : lin 6 = {7,10} := by decide
  have h3 : mixed 6 = {(0, 3)} := by decide
  have h4 : quad 6 = ∅ := by decide
  have hc : pair (a 6) 3 = 1 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (6 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row7 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 7) = x 4 + v 12 + v 1 * x 3 + v 5 * x 1 + v 4 * v 3 + v 5 * v 2 + v 6 * v 1 := by
  have h1 : direct 7 = {4} := by decide
  have h2 : lin 7 = {12} := by decide
  have h3 : mixed 7 = {(1, 3),(5, 1)} := by decide
  have h4 : quad 7 = {(4, 3),(5, 2),(6, 1)} := by decide
  have hc : pair (a 7) 3 = 0 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (7 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row8 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 8) = v 9 + v 8 * v 0 := by
  have h1 : direct 8 = ∅ := by decide
  have h2 : lin 8 = {9} := by decide
  have h3 : mixed 8 = ∅ := by decide
  have h4 : quad 8 = ∅ := by decide
  have hc : pair (a 8) 3 = 1 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (8 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row9 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 9) = v 10 + v 9 * v 0 := by
  have h1 : direct 9 = ∅ := by decide
  have h2 : lin 9 = {10} := by decide
  have h3 : mixed 9 = ∅ := by decide
  have h4 : quad 9 = ∅ := by decide
  have hc : pair (a 9) 3 = 1 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (9 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row10 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 10) = v 11 + v 12 + v 10 * v 0 := by
  have h1 : direct 10 = ∅ := by decide
  have h2 : lin 10 = {11,12} := by decide
  have h3 : mixed 10 = ∅ := by decide
  have h4 : quad 10 = ∅ := by decide
  have hc : pair (a 10) 3 = 1 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (10 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row11 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 11) = v 13 + v 11 * v 0 := by
  have h1 : direct 11 = ∅ := by decide
  have h2 : lin 11 = {13} := by decide
  have h3 : mixed 11 = ∅ := by decide
  have h4 : quad 11 = ∅ := by decide
  have hc : pair (a 11) 3 = 1 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (11 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row12 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 12) = x 5 + v 13 + v 9 * x 1 + v 8 * v 4 + v 9 * v 2 + v 10 * v 1 := by
  have h1 : direct 12 = {5} := by decide
  have h2 : lin 12 = {13} := by decide
  have h3 : mixed 12 = {(9, 1)} := by decide
  have h4 : quad 12 = {(8, 4),(9, 2),(10, 1)} := by decide
  have hc : pair (a 12) 3 = 0 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (12 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row13 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 13) = v 14 + v 8 * v 5 + v 9 * v 3 + v 11 * v 1 := by
  have h1 : direct 13 = ∅ := by decide
  have h2 : lin 13 = {14} := by decide
  have h3 : mixed 13 = ∅ := by decide
  have h4 : quad 13 = {(8, 5),(9, 3),(11, 1)} := by decide
  have hc : pair (a 13) 3 = 0 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (13 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row14 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 14) = v 15 + v 8 * x 3 + v 11 * x 1 + v 8 * v 6 + v 10 * v 3 + v 11 * v 2 := by
  have h1 : direct 14 = ∅ := by decide
  have h2 : lin 14 = {15} := by decide
  have h3 : mixed 14 = {(8, 3),(11, 1)} := by decide
  have h4 : quad 14 = {(8, 6),(10, 3),(11, 2)} := by decide
  have hc : pair (a 14) 3 = 0 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (14 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
set_option maxHeartbeats 1500000 in
theorem row15 (x : Fin 7 → S) (v : V → S) :
    (read x v).1 (a 15) = x 6 + v 9 * x 3 + v 9 * v 6 + v 10 * v 5 + v 11 * v 4 := by
  have h1 : direct 15 = {6} := by decide
  have h2 : lin 15 = ∅ := by decide
  have h3 : mixed 15 = {(9, 3)} := by decide
  have h4 : quad 15 = {(9, 6),(10, 5),(11, 4)} := by decide
  have hc : pair (a 15) 3 = 0 := by decide
  rw [expand,h1,h2,h3,h4,special]
  simp (disch := decide) only [hc,Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty,
    ite_eq_right (show (15 : V) ≠ 0 by decide),Int.cast_one,Int.cast_zero]
  <;> ring
end
end NineB

namespace NineB
theorem sixteen {S : Type} (f g : V → S)
    (h0 : f 0 = g 0)
    (h1 : f 1 = g 1)
    (h2 : f 2 = g 2)
    (h3 : f 3 = g 3)
    (h4 : f 4 = g 4)
    (h5 : f 5 = g 5)
    (h6 : f 6 = g 6)
    (h7 : f 7 = g 7)
    (h8 : f 8 = g 8)
    (h9 : f 9 = g 9)
    (h10 : f 10 = g 10)
    (h11 : f 11 = g 11)
    (h12 : f 12 = g 12)
    (h13 : f 13 = g 13)
    (h14 : f 14 = g 14)
    (h15 : f 15 = g 15) :
    ∀ i, f i = g i := by
  intro i;fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
end NineB

namespace NineB
noncomputable section
open scoped Classical
variable {S : Type} [CommRing S] [CharP S 2]
def R (x : Fin 7 → S) := x 4 + x 3 * x 0 + x 1*x 2
def left (x : Fin 7 → S) (u y : S) := x 5 + x 2*y + u*(y^2 + R x + x 1*x 2)
def right (x : Fin 7 → S) (u y : S) := x 6 + y^3 + R x*y + u*x 2*(x 3+x 0*y)
def cond (x : Fin 7 → S) (u y : S) := left x u y = 0 ∧ right x u y = 0
def sol (x : Fin 7 → S) (u y : S) : V → S :=
  let z := R x + y^2 + x 0*x 2*u
  ![u,x 0,x 0*u,y+x 1*u,y,x 2+u*y,0,x 3*u,x 2,x 2*u,0,z,z,
    u*(R x + y^2), x 0*z + x 2^2, x 1*z + x 3*x 2 + u*x 0*z]
def residual (x : Fin 7 → S) (u y : S) (i : V) :=
  if i=12 then left x u y else if i=15 then right x u y else 0
set_option maxHeartbeats 2000000 in
theorem evaluate (x : Fin 7 → S) (u y : S) (hu : u^2=0) (i : V) :
    (read x (sol x u y)).1 (a i) = residual x u y i := by
  revert i
  apply sixteen (fun i => (read x (sol x u y)).1 (a i)) (residual x u y)
  · change (read x (sol x u y)).1 (a 0) = 0
    rw [row0]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 1) = 0
    rw [row1]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 2) = 0
    rw [row2]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 3) = 0
    rw [row3]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 4) = 0
    rw [row4]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 5) = 0
    rw [row5]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 6) = 0
    rw [row6]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 7) = 0
    rw [row7]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 8) = 0
    rw [row8]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 9) = 0
    rw [row9]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 10) = 0
    rw [row10]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 11) = 0
    rw [row11]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 12) = left x u y
    rw [row12]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 13) = 0
    rw [row13]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring
  · change (read x (sol x u y)).1 (a 14) = 0
    rw [row14]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS,show (4:S) = 0 by rw [show (4:S)=2+2 by ring,twoS,zero_add]]
  · change (read x (sol x u y)).1 (a 15) = right x u y
    rw [row15]
    simp [sol,left,right,R]
    <;> ring_nf
    <;> simp [hu,twoS,threeS]
    <;> ring

theorem forced (x : Fin 7 → S) (v w : V → S) (h0 : v 0 = w 0) (h4 : v 4 = w 4)
    (h : ∀ i : V, i ≠ 12 → i ≠ 15 → (read x v).1 (a i) = (read x w).1 (a i)) : v = w := by
  have h1 : v 1 = w 1 := by
    have he := h 0 (by decide) (by decide)
    rw [row0,row0,h0] at he
    linear_combination he
  have h2 : v 2 = w 2 := by
    have he := h 1 (by decide) (by decide)
    rw [row1,row1,h0,h1] at he
    linear_combination he
  have h3 : v 3 = w 3 := by
    have he := h 2 (by decide) (by decide)
    rw [row2,row2,h0,h2,h4] at he
    linear_combination he
  have h5 : v 5 = w 5 := by
    have he := h 4 (by decide) (by decide)
    rw [row4,row4,h0,h4] at he
    linear_combination he
  have h8 : v 8 = w 8 := by
    have he := h 3 (by decide) (by decide)
    rw [row3,row3,h0,h3,h5] at he
    linear_combination he
  have h9 : v 9 = w 9 := by
    have he := h 8 (by decide) (by decide)
    rw [row8,row8,h0,h8] at he
    linear_combination he
  have h6 : v 6 = w 6 := by
    have he := h 5 (by decide) (by decide)
    rw [row5,row5,h0,h5,h9] at he
    linear_combination he
  have h10 : v 10 = w 10 := by
    have he := h 9 (by decide) (by decide)
    rw [row9,row9,h0,h9] at he
    linear_combination he
  have h7 : v 7 = w 7 := by
    have he := h 6 (by decide) (by decide)
    rw [row6,row6,h0,h6,h10] at he
    linear_combination he
  have h12 : v 12 = w 12 := by
    have he := h 7 (by decide) (by decide)
    rw [row7,row7,h1,h2,h3,h4,h5,h6] at he
    linear_combination he
  have h11 : v 11 = w 11 := by
    have he := h 10 (by decide) (by decide)
    rw [row10,row10,h0,h10,h12] at he
    linear_combination he
  have h13 : v 13 = w 13 := by
    have he := h 11 (by decide) (by decide)
    rw [row11,row11,h0,h11] at he
    linear_combination he
  have h14 : v 14 = w 14 := by
    have he := h 13 (by decide) (by decide)
    rw [row13,row13,h1,h3,h5,h8,h9,h11] at he
    linear_combination he
  have h15 : v 15 = w 15 := by
    have he := h 14 (by decide) (by decide)
    rw [row14,row14,h2,h3,h6,h8,h10,h11] at he
    linear_combination he
  funext i;fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15

theorem eliminate (x : Fin 7 → S) (v : V → S) (u : S) (hu : u^2=0) (h : v 0 = u) :
    (∀ i, (read x v).1 (a i) = 0) ↔ v = sol x u (v 4) ∧ cond x u (v 4) := by
  constructor
  · intro hv
    have he : v = sol x u (v 4) := forced x v _ h rfl (fun i hi hj => by
      rw [hv,evaluate _ _ _ hu,residual,ite_eq_right hi,ite_eq_right hj])
    refine ⟨he,?_⟩
    have ht (i : V) := hv i
    rw [he] at ht
    exact ⟨(evaluate x u (v 4) hu 12).symm.trans (ht 12),
      (evaluate x u (v 4) hu 15).symm.trans (ht 15)⟩
  · rintro ⟨he,hl,hr⟩ i
    rw [he,evaluate _ _ _ hu,residual,hl,hr];simp
end
end NineB

namespace NineB
noncomputable section
open scoped Classical
variable {K S : Type} [CommRing K] [CharP K 2] [CommRing S] [CharP S 2]
variable {ι : K →+* S} {t : S} {B b σ p : K}
def test (ι : K →+* S) (t : S) (B : K) (z : S) :=
  ∀ c d : K, ∀ h l : K, z * (ι c + ι d * t) = ι h + ι l*t → l = B*c
def crit (ι : K →+* S) (t : S) (B : K) (x : Fin 7 → S) (v : V → S) :=
  (∀ i, (read x v).1 (a i) = 0) ∧ test ι t B ((read x v).2 3)
theorem pairTest (ht : t^2 = 0) (hu : ∀ z : S, ∃! v : K × K, z = ι v.1 + ι v.2*t)
    (B : K) (z : S) : test ι t B z ↔ z = ι B*t := by
  constructor
  · intro h
    obtain ⟨⟨c,d⟩,he,_⟩ := hu z
    change z = ι c + ι d*t at he
    have hd := h 1 0 c d (by simpa using he)
    have hc := h 0 1 0 c (by rw [he,map_zero,map_one];linear_combination ι d * ht)
    rw [he,hc,hd];simp
  · rintro rfl c d h l he
    have h1 : ι B*t * (ι c + ι d*t) = ι 0 + ι (B*c) * t := by
      rw [map_zero,map_mul];linear_combination ι B * ι d * ht
    exact congrArg Prod.snd ((hu (ι B*t * (ι c + ι d*t))).unique
      (y₁:=(h,l)) (y₂:=(0,B*c)) he h1)
theorem divisor (hB : IsUnit B) (he : b^2 - σ*b + p = 0) (hb : B * (2*b-σ) = 0) :
    σ = 0 ∧ p=b^2 ∧ ∀ q : K, q^2 - σ*q+p=(q-b)^2 := by
  have ht : (2:K) = 0 := by rw [← one_add_one_eq_two,CharTwo.add_self_eq_zero]
  rw [ht,zero_mul,zero_sub,mul_neg,neg_eq_zero] at hb
  have hs : σ = 0 := hB.mul_left_cancel (by rw [hb,mul_zero])
  rw [hs,zero_mul,sub_zero] at he
  have hp : p=b^2 := by rw [← sub_eq_zero,CharTwo.sub_eq_add,add_comm,he]
  refine ⟨hs,hp,fun q => ?_⟩
  rw [hs,hp,sub_sq,ht];ring
end
end NineB

namespace NineB
noncomputable section
open scoped Classical
variable {S : Type} [CommRing S] [CharP S 2]
def old (u w : S) : Rows S :=
  ((fun s => if s=a 0 then u else if s=a 3 ∨ s=a 4 then w else 0),0)
def moved (u w z : S) (i : V) :=
  ([111000,101010,110010].foldl (fun X r => action X (root r) z) (old u w)).1 (a i)
def mark (u w z : S) : V → S :=
  ![u,0,0,w+z*u,w+z*u,0,0,z^2*u,0,0,0,0,0,0,0,0]
theorem act_plus {s r : D} (hn : s ≠ r) (hr : rt (s-r)) (X : Rows S) (z : S) :
    (action X r z).1 s = X.1 s + z * X.1 (s-r) := by simp [action,hn,hr]
theorem act_no {s r : D} (hn : s ≠ r) (hr : ¬ rt (s-r)) (X : Rows S) (z : S) :
    (action X r z).1 s = X.1 s := by simp [action,hn,hr]
def stage (u w z : S) (n : ℕ) : Rows S :=
  ([111000,101010,110010].take n).foldl (fun X r => action X (root r) z) (old u w)
theorem moveStep0 (u w z : S) : stage u w z 1 =
    action (stage u w z 0) (root 111000) z := by rfl
theorem moveStep1 (u w z : S) : stage u w z 2 =
    action (stage u w z 1) (root 101010) z := by rfl
theorem moveStep2 (u w z : S) : stage u w z 3 =
    action (stage u w z 2) (root 110010) z := by rfl
theorem m0i0 (u w z : S) : (stage u w z 0).1 (a 0) = u := by
  change (old u w).1 (a 0) = _
  simp [old,ainj.eq_iff]
theorem m0i1 (u w z : S) : (stage u w z 0).1 (a 1) = 0 := by
  change (old u w).1 (a 1) = _
  simp [old,ainj.eq_iff]
theorem m0i2 (u w z : S) : (stage u w z 0).1 (a 2) = 0 := by
  change (old u w).1 (a 2) = _
  simp [old,ainj.eq_iff]
theorem m0i3 (u w z : S) : (stage u w z 0).1 (a 3) = w := by
  change (old u w).1 (a 3) = _
  simp [old,ainj.eq_iff]
theorem m0i4 (u w z : S) : (stage u w z 0).1 (a 4) = w := by
  change (old u w).1 (a 4) = _
  simp [old,ainj.eq_iff]
theorem m0i5 (u w z : S) : (stage u w z 0).1 (a 5) = 0 := by
  change (old u w).1 (a 5) = _
  simp [old,ainj.eq_iff]
theorem m0i6 (u w z : S) : (stage u w z 0).1 (a 6) = 0 := by
  change (old u w).1 (a 6) = _
  simp [old,ainj.eq_iff]
theorem m0i7 (u w z : S) : (stage u w z 0).1 (a 7) = 0 := by
  change (old u w).1 (a 7) = _
  simp [old,ainj.eq_iff]
theorem m0i8 (u w z : S) : (stage u w z 0).1 (a 8) = 0 := by
  change (old u w).1 (a 8) = _
  simp [old,ainj.eq_iff]
theorem m0i9 (u w z : S) : (stage u w z 0).1 (a 9) = 0 := by
  change (old u w).1 (a 9) = _
  simp [old,ainj.eq_iff]
theorem m0i10 (u w z : S) : (stage u w z 0).1 (a 10) = 0 := by
  change (old u w).1 (a 10) = _
  simp [old,ainj.eq_iff]
theorem m0i11 (u w z : S) : (stage u w z 0).1 (a 11) = 0 := by
  change (old u w).1 (a 11) = _
  simp [old,ainj.eq_iff]
theorem m0i12 (u w z : S) : (stage u w z 0).1 (a 12) = 0 := by
  change (old u w).1 (a 12) = _
  simp [old,ainj.eq_iff]
theorem m0i13 (u w z : S) : (stage u w z 0).1 (a 13) = 0 := by
  change (old u w).1 (a 13) = _
  simp [old,ainj.eq_iff]
theorem m0i14 (u w z : S) : (stage u w z 0).1 (a 14) = 0 := by
  change (old u w).1 (a 14) = _
  simp [old,ainj.eq_iff]
theorem m0i15 (u w z : S) : (stage u w z 0).1 (a 15) = 0 := by
  change (old u w).1 (a 15) = _
  simp [old,ainj.eq_iff]
theorem m1i0 (u w z : S) : (stage u w z 1).1 (a 0) = u := by
  rw [moveStep0,act_no (by decide) (by unfold rt;decide),m0i0]
theorem m1i1 (u w z : S) : (stage u w z 1).1 (a 1) = 0 := by
  rw [moveStep0,act_no (by decide) (by unfold rt;decide),m0i1]
theorem m1i2 (u w z : S) : (stage u w z 1).1 (a 2) = 0 := by
  rw [moveStep0,act_no (by decide) (by unfold rt;decide),m0i2]
theorem m1i3 (u w z : S) : (stage u w z 1).1 (a 3) = w := by
  rw [moveStep0,act_no (by decide) (by unfold rt;decide),m0i3]
theorem m1i4 (u w z : S) : (stage u w z 1).1 (a 4) = w + z * (u) := by
  rw [moveStep0,act_plus (by decide) (by unfold rt;decide),show a 4-root 111000 = a 0 by decide,m0i4,m0i0]
theorem m1i5 (u w z : S) : (stage u w z 1).1 (a 5) = 0 := by
  rw [moveStep0,act_no (by decide) (by unfold rt;decide),m0i5]
theorem m1i6 (u w z : S) : (stage u w z 1).1 (a 6) = 0 := by
  rw [moveStep0,act_no (by decide) (by unfold rt;decide),m0i6]
theorem m1i7 (u w z : S) : (stage u w z 1).1 (a 7) = 0 + z * (w) := by
  rw [moveStep0,act_plus (by decide) (by unfold rt;decide),show a 7-root 111000 = a 3 by decide,m0i7,m0i3]
theorem m1i8 (u w z : S) : (stage u w z 1).1 (a 8) = 0 := by
  rw [moveStep0,act_no (by decide) (by unfold rt;decide),m0i8]
theorem m1i9 (u w z : S) : (stage u w z 1).1 (a 9) = 0 := by
  rw [moveStep0,act_no (by decide) (by unfold rt;decide),m0i9]
theorem m1i10 (u w z : S) : (stage u w z 1).1 (a 10) = 0 := by
  rw [moveStep0,act_no (by decide) (by unfold rt;decide),m0i10]
theorem m1i11 (u w z : S) : (stage u w z 1).1 (a 11) = 0 := by
  rw [moveStep0,act_no (by decide) (by unfold rt;decide),m0i11]
theorem m1i12 (u w z : S) : (stage u w z 1).1 (a 12) = 0 + z * (0) := by
  rw [moveStep0,act_plus (by decide) (by unfold rt;decide),show a 12-root 111000 = a 8 by decide,m0i12,m0i8]
theorem m1i13 (u w z : S) : (stage u w z 1).1 (a 13) = 0 := by
  rw [moveStep0,act_no (by decide) (by unfold rt;decide),m0i13]
theorem m1i14 (u w z : S) : (stage u w z 1).1 (a 14) = 0 := by
  rw [moveStep0,act_no (by decide) (by unfold rt;decide),m0i14]
theorem m1i15 (u w z : S) : (stage u w z 1).1 (a 15) = 0 + z * (0) := by
  rw [moveStep0,act_plus (by decide) (by unfold rt;decide),show a 15-root 111000 = a 11 by decide,m0i15,m0i11]
theorem m2i0 (u w z : S) : (stage u w z 2).1 (a 0) = u := by
  rw [moveStep1,act_no (by decide) (by unfold rt;decide),m1i0]
theorem m2i1 (u w z : S) : (stage u w z 2).1 (a 1) = 0 := by
  rw [moveStep1,act_no (by decide) (by unfold rt;decide),m1i1]
theorem m2i2 (u w z : S) : (stage u w z 2).1 (a 2) = 0 := by
  rw [moveStep1,act_no (by decide) (by unfold rt;decide),m1i2]
theorem m2i3 (u w z : S) : (stage u w z 2).1 (a 3) = w + z * (u) := by
  rw [moveStep1,act_plus (by decide) (by unfold rt;decide),show a 3-root 101010 = a 0 by decide,m1i3,m1i0]
theorem m2i4 (u w z : S) : (stage u w z 2).1 (a 4) = w + z * (u) := by
  rw [moveStep1,act_no (by decide) (by unfold rt;decide),m1i4]
theorem m2i5 (u w z : S) : (stage u w z 2).1 (a 5) = 0 := by
  rw [moveStep1,act_no (by decide) (by unfold rt;decide),m1i5]
theorem m2i6 (u w z : S) : (stage u w z 2).1 (a 6) = 0 := by
  rw [moveStep1,act_no (by decide) (by unfold rt;decide),m1i6]
theorem m2i7 (u w z : S) : (stage u w z 2).1 (a 7) = 0 + z * (w) + z * (w + z * (u)) := by
  rw [moveStep1,act_plus (by decide) (by unfold rt;decide),show a 7-root 101010 = a 4 by decide,m1i7,m1i4]
theorem m2i8 (u w z : S) : (stage u w z 2).1 (a 8) = 0 := by
  rw [moveStep1,act_no (by decide) (by unfold rt;decide),m1i8]
theorem m2i9 (u w z : S) : (stage u w z 2).1 (a 9) = 0 := by
  rw [moveStep1,act_no (by decide) (by unfold rt;decide),m1i9]
theorem m2i10 (u w z : S) : (stage u w z 2).1 (a 10) = 0 := by
  rw [moveStep1,act_no (by decide) (by unfold rt;decide),m1i10]
theorem m2i11 (u w z : S) : (stage u w z 2).1 (a 11) = 0 := by
  rw [moveStep1,act_no (by decide) (by unfold rt;decide),m1i11]
theorem m2i12 (u w z : S) : (stage u w z 2).1 (a 12) = 0 + z * (0) := by
  rw [moveStep1,act_no (by decide) (by unfold rt;decide),m1i12]
theorem m2i13 (u w z : S) : (stage u w z 2).1 (a 13) = 0 + z * (0) := by
  rw [moveStep1,act_plus (by decide) (by unfold rt;decide),show a 13-root 101010 = a 9 by decide,m1i13,m1i9]
theorem m2i14 (u w z : S) : (stage u w z 2).1 (a 14) = 0 + z * (0) := by
  rw [moveStep1,act_plus (by decide) (by unfold rt;decide),show a 14-root 101010 = a 10 by decide,m1i14,m1i10]
theorem m2i15 (u w z : S) : (stage u w z 2).1 (a 15) = 0 + z * (0) := by
  rw [moveStep1,act_no (by decide) (by unfold rt;decide),m1i15]
theorem m3i0 (u w z : S) : (stage u w z 3).1 (a 0) = u := by
  rw [moveStep2,act_no (by decide) (by unfold rt;decide),m2i0]
theorem m3i1 (u w z : S) : (stage u w z 3).1 (a 1) = 0 := by
  rw [moveStep2,act_no (by decide) (by unfold rt;decide),m2i1]
theorem m3i2 (u w z : S) : (stage u w z 3).1 (a 2) = 0 := by
  rw [moveStep2,act_no (by decide) (by unfold rt;decide),m2i2]
theorem m3i3 (u w z : S) : (stage u w z 3).1 (a 3) = w + z * (u) := by
  rw [moveStep2,act_no (by decide) (by unfold rt;decide),m2i3]
theorem m3i4 (u w z : S) : (stage u w z 3).1 (a 4) = w + z * (u) := by
  rw [moveStep2,act_no (by decide) (by unfold rt;decide),m2i4]
theorem m3i5 (u w z : S) : (stage u w z 3).1 (a 5) = 0 + z * (0) := by
  rw [moveStep2,act_plus (by decide) (by unfold rt;decide),show a 5-root 110010 = a 1 by decide,m2i5,m2i1]
theorem m3i6 (u w z : S) : (stage u w z 3).1 (a 6) = 0 + z * (0) := by
  rw [moveStep2,act_plus (by decide) (by unfold rt;decide),show a 6-root 110010 = a 2 by decide,m2i6,m2i2]
theorem m3i7 (u w z : S) : (stage u w z 3).1 (a 7) = 0 + z * (w) + z * (w + z * (u)) := by
  rw [moveStep2,act_no (by decide) (by unfold rt;decide),m2i7]
theorem m3i8 (u w z : S) : (stage u w z 3).1 (a 8) = 0 := by
  rw [moveStep2,act_no (by decide) (by unfold rt;decide),m2i8]
theorem m3i9 (u w z : S) : (stage u w z 3).1 (a 9) = 0 := by
  rw [moveStep2,act_no (by decide) (by unfold rt;decide),m2i9]
theorem m3i10 (u w z : S) : (stage u w z 3).1 (a 10) = 0 := by
  rw [moveStep2,act_no (by decide) (by unfold rt;decide),m2i10]
theorem m3i11 (u w z : S) : (stage u w z 3).1 (a 11) = 0 + z * (0) := by
  rw [moveStep2,act_plus (by decide) (by unfold rt;decide),show a 11-root 110010 = a 8 by decide,m2i11,m2i8]
theorem m3i12 (u w z : S) : (stage u w z 3).1 (a 12) = 0 + z * (0) := by
  rw [moveStep2,act_no (by decide) (by unfold rt;decide),m2i12]
theorem m3i13 (u w z : S) : (stage u w z 3).1 (a 13) = 0 + z * (0) := by
  rw [moveStep2,act_no (by decide) (by unfold rt;decide),m2i13]
theorem m3i14 (u w z : S) : (stage u w z 3).1 (a 14) = 0 + z * (0) := by
  rw [moveStep2,act_no (by decide) (by unfold rt;decide),m2i14]
theorem m3i15 (u w z : S) : (stage u w z 3).1 (a 15) = 0 + z * (0) + z * (0 + z * (0)) := by
  rw [moveStep2,act_plus (by decide) (by unfold rt;decide),show a 15-root 110010 = a 12 by decide,m2i15,m2i12]
theorem move_mark (u w z : S) : moved u w z = mark u w z := by
  funext i
  revert i
  apply sixteen (fun i => (stage u w z 3).1 (a i)) (mark u w z)
  · change (stage u w z 3).1 (a 0) = u
    rw [m3i0] <;> ring
  · change (stage u w z 3).1 (a 1) = 0
    rw [m3i1] <;> ring
  · change (stage u w z 3).1 (a 2) = 0
    rw [m3i2] <;> ring
  · change (stage u w z 3).1 (a 3) = w+z*u
    rw [m3i3] <;> ring
  · change (stage u w z 3).1 (a 4) = w+z*u
    rw [m3i4] <;> ring
  · change (stage u w z 3).1 (a 5) = 0
    rw [m3i5] <;> ring
  · change (stage u w z 3).1 (a 6) = 0
    rw [m3i6] <;> ring
  · change (stage u w z 3).1 (a 7) = z^2*u
    rw [m3i7];ring_nf;simp [twoS]
  · change (stage u w z 3).1 (a 8) = 0
    rw [m3i8] <;> ring
  · change (stage u w z 3).1 (a 9) = 0
    rw [m3i9] <;> ring
  · change (stage u w z 3).1 (a 10) = 0
    rw [m3i10] <;> ring
  · change (stage u w z 3).1 (a 11) = 0
    rw [m3i11] <;> ring
  · change (stage u w z 3).1 (a 12) = 0
    rw [m3i12] <;> ring
  · change (stage u w z 3).1 (a 13) = 0
    rw [m3i13] <;> ring
  · change (stage u w z 3).1 (a 14) = 0
    rw [m3i14] <;> ring
  · change (stage u w z 3).1 (a 15) = 0
    rw [m3i15] <;> ring
end
end NineB

namespace NineB
noncomputable section
open scoped Classical
variable {K S : Type} [CommRing K] [CharP K 2] [CommRing S] [CharP S 2]
variable {ι : K →+* S} {t : S}
theorem critical_iff (ht : t^2=0) (hu : ∀ z : S, ∃! v : K × K, z = ι v.1 + ι v.2*t)
    (B : K) (x : Fin 7 → S) (v : V → S) :
    crit ι t B x v ↔ v 0 = ι B*t ∧ v = sol x (ι B*t) (v 4) ∧ cond x (ι B*t) (v 4) := by
  rw [crit,torRead,pairTest ht hu,and_comm]
  apply and_congr_right
  intro h
  exact eliminate x v _ (by rw [mul_pow,ht,mul_zero]) h
theorem solve_crit (ht : t^2=0) (hu : ∀ z : S, ∃! v : K × K, z = ι v.1 + ι v.2*t)
    (B : K) (x : Fin 7 → S) (y : S) (h : cond x (ι B*t) y) :
    ∃! v : V → S, crit ι t B x v ∧ v 4 = y := by
  refine ⟨sol x (ι B*t) y,⟨(critical_iff ht hu B x _).mpr ⟨rfl,rfl,h⟩,rfl⟩,?_⟩
  rintro v ⟨hv,rfl⟩
  exact ((critical_iff ht hu B x v).mp hv).2.1
theorem marked (ht : t^2=0) (hu : ∀ z : S, ∃! v : K × K, z = ι v.1 + ι v.2*t)
    (B : K) (x : Fin 7 → S) (η w : K)
    (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) (h4 : x 4 = 0) (h5 : x 5 = 0)
    (h6 : x 6 = 0) (h3 : x 3 * t = ι (η^2) * t) :
    crit ι t B x (moved (ι B*t) (ι w*t) (ι η)) ∧
      moved (ι B*t) (ι w*t) (ι η) 4 = ι (w+η*B)*t := by
  let u := ι B*t
  let y := ι w*t + ι η*u
  have hy : y = ι (w+η*B)*t := by unfold y u;rw [map_add,map_mul];ring
  have hy2 : y^2 = 0 := by rw [hy,mul_pow,ht,mul_zero]
  have hy3 : y^3 = 0 := by rw [pow_succ,hy2,zero_mul]
  have huy : u*y = 0 := by rw [hy];unfold u;linear_combination (ι B * ι (w+η*B))*ht
  have he : x 3*u = (ι η)^2*u := by
    rw [map_pow] at h3
    unfold u;linear_combination ι B*h3
  have hr : R x = 0 := by simp [R,h0,h1,h4]
  have hs : mark u (ι w*t) (ι η) = sol x u y := by
    simp only [mark,sol,h0,h1,h2,hr,hy2,huy,he,mul_zero,zero_mul,add_zero,zero_add,
      zero_pow (by decide : (2:ℕ) ≠ 0)]
    rfl
  have hc : cond x u y := by simp [cond,left,right,h0,h1,h2,h5,h6,hy2,hy3,hr]
  rw [move_mark]
  exact ⟨(critical_iff ht hu B x _).mpr ⟨rfl,hs,hc⟩,hy⟩
end
end NineB
