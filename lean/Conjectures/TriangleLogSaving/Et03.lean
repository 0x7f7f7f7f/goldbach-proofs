import Mathlib

/- The six disjoint paths saturate six row or column slots. The 24-edge witness below is checked by elementary arithmetic and Lucas primality certificates. -/

namespace Twelve
open Finset
abbrev E := (ℕ × ℕ) × (ℕ × ℕ)
abbrev Side := ℕ × Finset ℕ
abbrev T := Fin 3 → E
abbrev Cycle := Fin 12 → E
def used (t : T) := univ.image t
def sides (r : Cycle) := univ.image r
def V (H : Finset E) (x y : E → ℝ) (s q : E → Side) (t : T) :=
  (∀ i, t i ∈ H) ∧ x (t 0) = 1 ∧ y (t 0) = -1 ∧ (x (t 1) = 1 ∧ y (t 1) = 1) ∧
  x (t 2) = -1 ∧ y (t 2) = 1 ∧ s (t 0) = s (t 1) ∧ q (t 1) = q (t 2)
def ev (j : Fin 6) : Fin 12 := ⟨2*j.val,by omega⟩
def mid (j : Fin 3) : Fin 6 := ⟨2*j.val, by omega⟩

lemma match_unique {X Y : Type} [Fintype X] [Fintype Y] (R : X → Y → Prop)
    (hc : Fintype.card X = Fintype.card Y)
    (ex : ∀ a, ∃ b, R a b) (sep : ∀ a a' b, R a b → R a' b → a = a')
    (a : X) (b c : Y) (h : R a b) (k : R a c) : b = c := by
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x y he
    exact sep x y (f y) (he ▸ hf x) (hf y)
  have sur : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,hc⟩ |>.2
  have rep (z : Y) (hz : R a z) : f a = z := by
    obtain ⟨u,rfl⟩ := sur z
    rw [sep a u (f u) hz (hf u)]
  exact (rep _ h).symm.trans (rep _ k)

lemma lower (H : Finset E) (x y : E → ℝ) (s q : E → Side) (X : Finset T)
    (valid : ∀ t ∈ X, V H x y s q t)
    (dis : ∀ t ∈ X, ∀ u ∈ X, t ≠ u → Disjoint (used t) (used u))
    (card : X.card = 6) (r : Cycle)
    (sign : ∀ i, (x (r i) = if Nat.mod i.val 4 = 0 ∨ Nat.mod i.val 4 = 3 then 1 else -1) ∧
      (y (r i) = if Nat.mod i.val 4 < 2 then 1 else -1))
    (steps : ∀ i : Fin 12, if Nat.mod i.val 2 = 0 then q (r i) = q (r (i+1)) else s (r i) = s (r (i+1)))
    (si : Function.Injective (fun j => s (r (ev j))))
    (qi : Function.Injective (fun j => q (r (ev j))))
    (sub : sides r ⊆ H)
    (sep : ∀ t, V H x y s q t → ¬ Disjoint (used t) (sides r)) :
    24 ≤ H.card := by
  classical
  let a := fun i => r (ev (mid i))
  let b := fun i => r (ev (mid i)-1)
  let c := fun i => r (ev (mid i)+1)
  have sb (i : Fin 3) : s (b i) = s (a i) := by
    have h := steps (ev (mid i)-1)
    rw [if_neg (by fin_cases i <;> decide),sub_add_cancel] at h
    exact h
  have qc (i : Fin 3) : q (a i) = q (c i) := by
    simpa only [if_pos (show Nat.mod (ev (mid i)).val 2 = 0 by fin_cases i <;> decide)] using steps (ev (mid i))
  have key : Function.Injective mid := by
    intro i j e
    apply Fin.ext
    have h := congrArg Fin.val e
    simp only [mid] at h
    omega
  have typ (u : E) (hu : u ∈ sides r) :
      (x u = 1 → y u = 1 → ∃ i, u = a i) ∧
      (x u = 1 → y u = -1 → ∃ i, u = b i) ∧
      (x u = -1 → y u = 1 → ∃ i, u = c i) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨hx,hy⟩ := sign i
    refine ⟨fun h k => ?_,fun h k => ?_,fun h k => ?_⟩
    · have hi : Nat.mod i.val 4 = 0 := by
        by_contra he
        split_ifs at hx hy <;> first | linarith | omega
      obtain ⟨j,hj⟩ := (show ∀ i : Fin 12, Nat.mod i.val 4 = 0 → ∃ j, i = ev (mid j) by decide) i hi
      exact ⟨j,congrArg r hj⟩
    · have hi : Nat.mod i.val 4 = 3 := by
        by_contra he
        split_ifs at hx hy <;> first | linarith | omega
      obtain ⟨j,hj⟩ := (show ∀ i : Fin 12, Nat.mod i.val 4 = 3 → ∃ j, i = ev (mid j)-1 by decide) i hi
      exact ⟨j,congrArg r hj⟩
    · have hi : Nat.mod i.val 4 = 1 := by
        by_contra he
        split_ifs at hx hy <;> first | linarith | omega
      obtain ⟨j,hj⟩ := (show ∀ i : Fin 12, Nat.mod i.val 4 = 1 → ∃ j, i = ev (mid j)+1 by decide) i hi
      exact ⟨j,congrArg r hj⟩
  let L := fun t : T => fun e : E => e ∈ H ∧ x e = 1 ∧ y e = -1 ∧ s e = s (t 1)
  let R := fun t : T => fun e : E => e ∈ H ∧ x e = -1 ∧ y e = 1 ∧ q e = q (t 1)
  have l0 (t : ↥X) : L t.val (t.val 0) := by
    obtain ⟨h,u,v,_,_,_,e,_⟩ := valid _ t.property
    exact ⟨h _,u,v,e⟩
  have r2 (t : ↥X) : R t.val (t.val 2) := by
    obtain ⟨h,_,_,_,u,v,_,e⟩ := valid _ t.property
    exact ⟨h _,u,v,e.symm⟩
  let rel := fun (t : ↥X) (z : Bool × Fin 3) =>
    if z.1 then s (t.val 1) = s (a z.2) ∧
      (t.val 1 = a z.2 ∨ ∀ e, L t.val e → e = t.val 0)
    else q (t.val 1) = q (a z.2) ∧
      (t.val 1 = a z.2 ∨ ∀ e, R t.val e → e = t.val 2)
  have ex (t : ↥X) : ∃ z, rel t z := by
    obtain ⟨ht,_,_,pp,_⟩ := valid _ t.property
    by_cases hm : t.val 1 ∈ sides r
    · obtain ⟨i,hi⟩ := (typ _ hm).1 pp.1 pp.2
      exact ⟨(true,i),by simp [rel,hi]⟩
    by_cases hl : ∀ e, L t.val e → e ∈ sides r
    · obtain ⟨i,hi⟩ := (typ _ (hl _ (l0 t))).2.1 (l0 t).2.1 (l0 t).2.2.1
      have e := (l0 t).2.2.2.symm.trans ((congrArg s hi).trans (sb i))
      refine ⟨(true,i),?_⟩
      simp only [rel,↓reduceIte]
      refine ⟨e,.inr (fun u hu => ?_)⟩
      obtain ⟨j,hj⟩ := (typ _ (hl u hu)).2.1 hu.2.1 hu.2.2.1
      have ji : j = i := key (si ((sb j).symm.trans ((congrArg s hj.symm).trans (hu.2.2.2.trans e))))
      rw [hj,hi,ji]
    have hr : ∀ e, R t.val e → e ∈ sides r := by
      push Not at hl
      obtain ⟨u,hu,hn⟩ := hl
      intro v hv
      by_contra he
      let w : T := ![u,t.val 1,v]
      have val : V H x y s q w := by
        refine ⟨?_,hu.2.1,hu.2.2.1,pp,hv.2.1,hv.2.2.1,hu.2.2.2,hv.2.2.2.symm⟩
        intro i
        fin_cases i
        · exact hu.1
        · exact ht 1
        · exact hv.1
      apply sep w val
      rw [disjoint_left]
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      fin_cases i
      · exact hn
      · exact hm
      · exact he
    obtain ⟨i,hi⟩ := (typ _ (hr _ (r2 t))).2.2 (r2 t).2.1 (r2 t).2.2.1
    have e := (r2 t).2.2.2.symm.trans ((congrArg q hi).trans (qc i).symm)
    refine ⟨(false,i),?_⟩
    simp only [rel,Bool.false_eq_true,↓reduceIte]
    refine ⟨e,.inr (fun u hu => ?_)⟩
    obtain ⟨j,hj⟩ := (typ _ (hr u hu)).2.2 hu.2.1 hu.2.2.1
    have ji : j = i := key (qi ((qc j).trans ((congrArg q hj.symm).trans (hu.2.2.2.trans e))))
    rw [hj,hi,ji]
  have notsame (t u : ↥X) (i : Fin 3) (h : t.val i = u.val i) : t = u := by
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (dis _ t.property _ u.property hn) (mem_image_of_mem _ (mem_univ i))
      (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
  have one (t u : ↥X) (z : Bool × Fin 3) (ht : rel t z) (hu : rel u z) : t = u := by
    rcases z with ⟨b,i⟩
    cases b <;> simp only [rel,Bool.false_eq_true,↓reduceIte] at ht hu
    · have e := ht.1.trans hu.1.symm
      rcases ht.2 with h|h
      · rcases hu.2 with k|k
        · exact notsame _ _ 1 (h.trans k.symm)
        · exact notsame _ _ 2 (k _ ⟨(r2 t).1,(r2 t).2.1,(r2 t).2.2.1,(r2 t).2.2.2.trans e⟩)
      · exact notsame _ _ 2 (h _ ⟨(r2 u).1,(r2 u).2.1,(r2 u).2.2.1,(r2 u).2.2.2.trans e.symm⟩).symm
    · have e := ht.1.trans hu.1.symm
      rcases ht.2 with h|h
      · rcases hu.2 with k|k
        · exact notsame _ _ 1 (h.trans k.symm)
        · exact notsame _ _ 0 (k _ ⟨(l0 t).1,(l0 t).2.1,(l0 t).2.2.1,(l0 t).2.2.2.trans e⟩)
      · exact notsame _ _ 0 (h _ ⟨(l0 u).1,(l0 u).2.1,(l0 u).2.2.1,(l0 u).2.2.2.trans e.symm⟩).symm
  have fresh (t : ↥X) : t.val 1 ∉ sides r := by
    intro mem
    have pp := (valid _ t.property).2.2.2.1
    obtain ⟨i,hi⟩ := (typ _ mem).1 pp.1 pp.2
    have e := match_unique rel (by simp [card]) ex one t (true,i) (false,i)
      (by simp [rel,hi]) (by simp [rel,hi])
    exact (show true ≠ false by decide) (congrArg Prod.fst e)
  have size (t : T) (mt : t ∈ X) : (used t).card = 3 := by
    obtain ⟨_,h0,g0,⟨h1,g1⟩,h2,g2,_⟩ := valid t mt
    have a0 : t 0 ≠ t 1 := fun e => by rw [e] at g0; linarith
    have a1 : t 0 ≠ t 2 := fun e => by rw [e] at h0; linarith
    have a2 : t 1 ≠ t 2 := fun e => by rw [e] at h1; linarith
    have inj : Function.Injective t := by
      intro i j e
      fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (a0 e) | exact False.elim (a1 e) | exact False.elim (a2 e) | exact False.elim (a0 e.symm) | exact False.elim (a1 e.symm) | exact False.elim (a2 e.symm)
    rw [used,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let U := X.biUnion used
  let D := univ.image (fun j => r (ev j))
  have hu : U.card = 18 := by
    rw [card_biUnion (show (↑X : Set T).PairwiseDisjoint used from fun _ ht _ hv he => dis _ ht _ hv he)]
    rw [sum_congr rfl size, sum_const,card]
    rfl
  have hd : D.card = 6 := by
    rw [card_image_of_injective _ (show Function.Injective (fun j => r (ev j)) from
      fun _ _ he => si (congrArg s he)),card_univ,Fintype.card_fin]
  have diff : Disjoint U D := by
    rw [disjoint_left]
    intro e he hd'
    obtain ⟨t,ht,hu⟩ := mem_biUnion.mp he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,hj⟩ := mem_image.mp hd'
    have even : x (r (ev j)) = y (r (ev j)) := by
      rw [(sign _).1,(sign _).2]
      fin_cases j <;> rfl
    rw [hj] at even
    obtain ⟨_,h0,g0,_,h2,g2,_⟩ := valid t ht
    fin_cases i
    · exact (show (1:ℝ) ≠ -1 by norm_num) (h0.symm.trans (even.trans g0))
    · exact fresh ⟨t,ht⟩ (mem_image.mpr ⟨ev j,mem_univ _,hj⟩)
    · exact (show (-1:ℝ) ≠ 1 by norm_num) (h2.symm.trans (even.trans g2))
  have inc : U ∪ D ⊆ H := by
    apply union_subset
    · intro e he
      obtain ⟨t,ht,hu⟩ := mem_biUnion.mp he
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact (valid t ht).1 i
    · intro e he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact sub (mem_image_of_mem _ (mem_univ _))
  have h := card_le_card inc
  rw [card_union_of_disjoint diff,hu,hd] at h
  exact h
end Twelve

namespace Twelve
noncomputable section
open Finset Real
def N : ℕ := 50000000000000002
def L : ℝ := 1 + Real.log N
def margin := ⌊(N:ℝ)/L^12⌋₊
def J := Icc 1 N
def pool := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = N ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ N < p^2 ∧ N < q^2 ∧
  margin < a*p ∧ a*p+margin < N ∧ N < a^4 ∧ b^3 ≤ N ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
def c (a : ℕ) := -(∑ d ∈ (Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ N),
    (ArithmeticFunction.moebius d : ℝ))
def sig (u : ℕ) := (Icc 1 N).filter fun d => d^16 ≤ N ∧ d ∣ u
def sr (e : E) := (e.2.1, sig e.1.1)
def sc (e : E) := (e.2.2, sig e.1.2)
def pos (x : ℕ) := c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
def neg (x : ℕ) := c x = -1 ∧ sig x = {1}
def ok (e : E) := e ∈ pool ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
    (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
def x (e : E) := c e.1.1
def y (e : E) := c e.1.2

lemma growth : margin = 0 ∧ Real.exp (L^(3/50:ℝ)) < 4 := by
  have p : (0:ℝ) < N := by norm_num [N]
  have el : (27:ℝ)/10 < exp 1 := by linarith [Real.exp_one_gt_d9]
  have eu : exp 1 < (28:ℝ)/10 := by linarith [Real.exp_one_lt_d9]
  have low : 32 ≤ L := by
    have l : 31 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le p]
      have he : exp 31 = (exp 1)^31 := by simpa using Real.exp_nat_mul 1 31
      rw [he]
      exact (pow_le_pow_left₀ (exp_pos _).le eu.le 31).trans (by norm_num [N])
    unfold L
    linarith
  have hi : L ≤ 41 := by
    have l : Real.log N ≤ 40 := by
      rw [Real.log_le_iff_le_exp p]
      have he : exp 40 = (exp 1)^40 := by simpa using Real.exp_nat_mul 1 40
      rw [he]
      exact le_trans (by norm_num [N]) (pow_le_pow_left₀ (by norm_num) el.le 40)
    unfold L
    linarith
  constructor
  · apply Nat.floor_eq_zero.mpr
    rw [div_lt_iff₀ (by positivity),one_mul]
    exact lt_of_lt_of_le (by norm_num [N]) (pow_le_pow_left₀ (by norm_num) low 12)
  · have four : exp 4 = exp 1 ^ 4 := by simpa using Real.exp_nat_mul 1 4
    have ll : Real.log L ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by linarith),four]
      exact hi.trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) el.le 4))
    have v : L^(3/50:ℝ) < 4/3 := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < L)]
      have e := Real.add_one_le_exp (-(Real.log L*(3/50)))
      rw [Real.exp_neg] at e
      have m := (le_inv_comm₀ (by norm_num : (0:ℝ) < 19/25) (exp_pos (Real.log L*(3/50)))).mp
        (by linarith)
      linarith
    refine (exp_lt_exp.mpr v).trans ?_
    have he : exp (4/3) ^ 3 = exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have b : exp (4/3) ^ 3 < (4:ℝ)^3 := by
      rw [he,four]
      exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le eu.le 4) (by norm_num)
    by_contra! h
    exact b.not_ge (pow_le_pow_left₀ (by norm_num) h 3)

def labs (a : ℕ) := (Icc 1 11).filter fun d => d ∣ a
lemma sig_small (a : ℕ) : sig a = labs a := by
  ext i
  simp only [sig,labs,mem_filter,mem_Icc]
  have p : 11^16 ≤ N := by decide
  have q : N < 12^16 := by decide
  constructor
  · rintro ⟨⟨lo,_⟩,hi,div⟩
    refine ⟨⟨lo,?_⟩,div⟩
    by_contra! h
    exact q.not_ge ((Nat.pow_le_pow_left h 16).trans hi)
  · rintro ⟨⟨lo,hi⟩,div⟩
    exact ⟨⟨lo,hi.trans (by decide)⟩,(Nat.pow_le_pow_left hi 16).trans p,div⟩

lemma coeff (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ N) :
    c a = -∑ d ∈ sig a, (ArithmeticFunction.moebius d : ℝ) := by
  have e : ((Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ N)) = sig a := by
    ext d
    simp only [sig,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨h.1.1,h.1.2.trans hb⟩,h.2.2,h.2.1⟩,
      fun h => ⟨⟨h.1.1,Nat.le_of_dvd ha h.2.2⟩,h.2.2,h.2.1⟩⟩
  unfold c
  rw [e]

lemma certpos (a u v : ℕ) (ha : 1 ≤ a) (hb : a ≤ N)
    (hu : u.Prime) (hv : v.Prime) (lt : u < v) (e : labs a = {1,u,v}) : pos a := by
  rw [← sig_small] at e
  refine ⟨?_,u,v,hu,hv,lt,e⟩
  rw [coeff a ha hb,e]
  simp [hu.one_lt.ne,hv.one_lt.ne,lt.ne,ArithmeticFunction.moebius_apply_prime hu,
    ArithmeticFunction.moebius_apply_prime hv]
  <;> norm_num

lemma certneg (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ N) (e : labs a = {1}) : neg a := by
  rw [← sig_small] at e
  refine ⟨?_,e⟩
  simp [coeff a ha hb,e]
end
end Twelve

namespace Twelve
namespace Cert

def valPow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m+1, n => Nat.mod ((valPow p a m (n / 2)) ^ 2 * a ^ (Nat.mod n 2)) p

lemma value (p a m n : ℕ) (h : n < 2^m) :
    (valPow p a m n : ZMod p) = (a : ZMod p) ^ n := by
  induction m generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [valPow,this]
  | succ m ih =>
    have hh (a : ℕ) : (Nat.mod a p : ZMod p) = a := ZMod.natCast_mod a p
    rw [valPow, hh, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih _ (by rw [pow_succ] at h; omega),← pow_mul, ← pow_add]
    congr 1
    exact (congrArg (fun z => z + Nat.mod n 2) (Nat.mul_comm (n/2) 2)).trans (Nat.div_add_mod n 2)

def Good (p a m : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ m → (a : ZMod p)^((p-1)/q) ≠ 1

lemma nil {p a : ℕ} : Good p a 1 := by
  intro q h d
  exact (h.not_dvd_one d).elim

lemma step {p a q m : ℕ} (hp : 1 < p) (size : p < 2^42) (hq : Nat.Prime q)
    (test : (valPow p a 42 ((p-1)/q) == 1) = false)
    (tail : Good p a m) :
    Good p a (q*m) := by
  intro r hr d
  rcases hr.dvd_mul.mp d with e|e
  · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp e
    subst r
    rw [← value _ _ 42 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    intro he
    have lt : valPow p a 42 ((p-1)/q) < p := by
      rw [show 42 = 41+1 by rfl,valPow]
      exact Nat.mod_lt _ (by omega)
    rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt lt,
      Nat.mod_eq_of_lt hp] at he
    simp [he] at test
  · exact tail r hr e

lemma check (p a m : ℕ) (hp : 1 < p) (size : p < 2^42)
    (hm : m = p-1) (test : valPow p a 42 (p-1) = 1)
    (data : Good p a m) : Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · rw [← value _ _ 42 _ (by omega),test,Nat.cast_one]
  · rw [hm] at data
    exact data

lemma p2 : Nat.Prime 2 := by norm_num
lemma p5 : Nat.Prime 5 := by norm_num
lemma p23 : Nat.Prime 23 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p4600000001 : Nat.Prime 4600000001 := 
  check 4600000001 3 (2*(2*(2*(2*(2*(2*(2*(2*(2*(5*(5*(5*(5*(5*(5*(5*(5*(23*1)))))))))))))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p23 rfl (nil)))))))))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p230000000051 : Nat.Prime 230000000051 := 
  check 230000000051 2 (2*(5*(5*(4600000001*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p4600000001 rfl (nil)))))
lemma p37 : Nat.Prime 37 := by norm_num
lemma p3 : Nat.Prime 3 := by norm_num
lemma p499 : Nat.Prime 499 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p8263441 : Nat.Prime 8263441 := 
  check 8263441 11 (2*(2*(2*(2*(3*(3*(5*(23*(499*1))))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p23 rfl (step (by decide) (by decide) p499 rfl (nil))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1222989269 : Nat.Prime 1222989269 := 
  check 1222989269 2 (2*(2*(37*(8263441*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p37 rfl (step (by decide) (by decide) p8263441 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p61149463451 : Nat.Prime 61149463451 := 
  check 61149463451 2 (2*(5*(5*(1222989269*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p1222989269 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p122298926903 : Nat.Prime 122298926903 := 
  check 122298926903 5 (2*(61149463451*1)) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p61149463451 rfl (nil)))
lemma p41539 : Nat.Prime 41539 := by norm_num
lemma p17497 : Nat.Prime 17497 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1889677 : Nat.Prime 1889677 := 
  check 1889677 2 (2*(2*(3*(3*(3*(17497*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p17497 rfl (nil)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p7558709 : Nat.Prime 7558709 := 
  check 7558709 2 (2*(2*(1889677*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p1889677 rfl (nil))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p627962426303 : Nat.Prime 627962426303 := 
  check 627962426303 5 (2*(41539*(7558709*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p41539 rfl (step (by decide) (by decide) p7558709 rfl (nil))))
lemma p29 : Nat.Prime 29 := by norm_num
lemma p11 : Nat.Prime 11 := by norm_num
lemma p33521 : Nat.Prime 33521 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p6637159 : Nat.Prime 6637159 := 
  check 6637159 3 (2*(3*(3*(11*(33521*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p33521 rfl (nil))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1539820889 : Nat.Prime 1539820889 := 
  check 1539820889 3 (2*(2*(2*(29*(6637159*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p29 rfl (step (by decide) (by decide) p6637159 rfl (nil))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p36955701337 : Nat.Prime 36955701337 := 
  check 36955701337 5 (2*(2*(2*(3*(1539820889*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p1539820889 rfl (nil))))))
lemma p17 : Nat.Prime 17 := by norm_num
lemma p173 : Nat.Prime 173 := by norm_num
lemma p449 : Nat.Prime 449 := by norm_num
lemma p547 : Nat.Prime 547 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1048806350197 : Nat.Prime 1048806350197 := 
  check 1048806350197 2 (2*(2*(3*(11*(11*(17*(173*(449*(547*1))))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p17 rfl (step (by decide) (by decide) p173 rfl (step (by decide) (by decide) p449 rfl (step (by decide) (by decide) p547 rfl (nil))))))))))
lemma p2399 : Nat.Prime 2399 := by norm_num
lemma p315937 : Nat.Prime 315937 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p3159371 : Nat.Prime 3159371 := 
  check 3159371 2 (2*(5*(315937*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p315937 rfl (nil))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p6318743 : Nat.Prime 6318743 := 
  check 6318743 5 (2*(3159371*1)) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3159371 rfl (nil)))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p90951986743 : Nat.Prime 90951986743 := 
  check 90951986743 5 (2*(3*(2399*(6318743*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p2399 rfl (step (by decide) (by decide) p6318743 rfl (nil)))))
lemma p7 : Nat.Prime 7 := by norm_num
lemma p677 : Nat.Prime 677 := by norm_num
lemma p5717 : Nat.Prime 5717 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p9753430681 : Nat.Prime 9753430681 := 
  check 9753430681 13 (2*(2*(2*(3*(3*(5*(7*(677*(5717*1))))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p7 rfl (step (by decide) (by decide) p677 rfl (step (by decide) (by decide) p5717 rfl (nil))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p156054890897 : Nat.Prime 156054890897 := 
  check 156054890897 3 (2*(2*(2*(2*(9753430681*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p9753430681 rfl (nil))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p936329345383 : Nat.Prime 936329345383 := 
  check 936329345383 5 (2*(3*(156054890897*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p156054890897 rfl (nil))))
lemma p107 : Nat.Prime 107 := by norm_num
lemma p207287 : Nat.Prime 207287 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p15836312227 : Nat.Prime 15836312227 := 
  check 15836312227 2 (2*(3*(7*(17*(107*(207287*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p7 rfl (step (by decide) (by decide) p17 rfl (step (by decide) (by decide) p107 rfl (step (by decide) (by decide) p207287 rfl (nil)))))))
lemma p71 : Nat.Prime 71 := by norm_num
lemma p709 : Nat.Prime 709 := by norm_num
lemma p769 : Nat.Prime 769 := by norm_num
lemma p4517 : Nat.Prime 4517 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p699424764989 : Nat.Prime 699424764989 := 
  check 699424764989 2 (2*(2*(71*(709*(769*(4517*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p71 rfl (step (by decide) (by decide) p709 rfl (step (by decide) (by decide) p769 rfl (step (by decide) (by decide) p4517 rfl (nil)))))))
lemma p41 : Nat.Prime 41 := by norm_num
lemma p223 : Nat.Prime 223 := by norm_num
lemma p2819 : Nat.Prime 2819 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p257741171 : Nat.Prime 257741171 := 
  check 257741171 6 (2*(5*(41*(223*(2819*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p41 rfl (step (by decide) (by decide) p223 rfl (step (by decide) (by decide) p2819 rfl (nil))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1546447027 : Nat.Prime 1546447027 := 
  check 1546447027 3 (2*(3*(257741171*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p257741171 rfl (nil))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p139180232431 : Nat.Prime 139180232431 := 
  check 139180232431 3 (2*(3*(3*(5*(1546447027*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p1546447027 rfl (nil))))))
lemma p28433 : Nat.Prime 28433 := by norm_num
lemma p47 : Nat.Prime 47 := by norm_num
lemma p131 : Nat.Prime 131 := by norm_num
lemma p179 : Nat.Prime 179 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p2204207 : Nat.Prime 2204207 := 
  check 2204207 5 (2*(47*(131*(179*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p47 rfl (step (by decide) (by decide) p131 rfl (step (by decide) (by decide) p179 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p376033305787 : Nat.Prime 376033305787 := 
  check 376033305787 5 (2*(3*(28433*(2204207*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p28433 rfl (step (by decide) (by decide) p2204207 rfl (nil)))))
lemma p383 : Nat.Prime 383 := by norm_num
lemma p191 : Nat.Prime 191 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p702881 : Nat.Prime 702881 := 
  check 702881 3 (2*(2*(2*(2*(2*(5*(23*(191*1)))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p23 rfl (step (by decide) (by decide) p191 rfl (nil)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p4217287 : Nat.Prime 4217287 := 
  check 4217287 3 (2*(3*(702881*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p702881 rfl (nil))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p278340943 : Nat.Prime 278340943 := 
  check 278340943 3 (2*(3*(11*(4217287*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p4217287 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p213209162339 : Nat.Prime 213209162339 := 
  check 213209162339 2 (2*(383*(278340943*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p383 rfl (step (by decide) (by decide) p278340943 rfl (nil))))
lemma p53 : Nat.Prime 53 := by norm_num
lemma p2069 : Nat.Prime 2069 := by norm_num
lemma p14593 : Nat.Prime 14593 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p603858341 : Nat.Prime 603858341 := 
  check 603858341 2 (2*(2*(5*(2069*(14593*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p2069 rfl (step (by decide) (by decide) p14593 rfl (nil))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p384053904877 : Nat.Prime 384053904877 := 
  check 384053904877 5 (2*(2*(3*(53*(603858341*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p53 rfl (step (by decide) (by decide) p603858341 rfl (nil))))))
lemma p52501 : Nat.Prime 52501 := by norm_num
lemma p641 : Nat.Prime 641 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p2307601 : Nat.Prime 2307601 := 
  check 2307601 19 (2*(2*(2*(2*(3*(3*(5*(5*(641*1))))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p641 rfl (nil))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p726908160607 : Nat.Prime 726908160607 := 
  check 726908160607 3 (2*(3*(52501*(2307601*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p52501 rfl (step (by decide) (by decide) p2307601 rfl (nil)))))
lemma p14347 : Nat.Prime 14347 := by norm_num
lemma p233 : Nat.Prime 233 := by norm_num
lemma p7321 : Nat.Prime 7321 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p10234759 : Nat.Prime 10234759 := 
  check 10234759 13 (2*(3*(233*(7321*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p233 rfl (step (by decide) (by decide) p7321 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p881028524239 : Nat.Prime 881028524239 := 
  check 881028524239 6 (2*(3*(14347*(10234759*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p14347 rfl (step (by decide) (by decide) p10234759 rfl (nil)))))
lemma p109 : Nat.Prime 109 := by norm_num
lemma p272719 : Nat.Prime 272719 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p245447101 : Nat.Prime 245447101 := 
  check 245447101 2 (2*(2*(3*(3*(5*(5*(272719*1))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p272719 rfl (nil))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p107014936037 : Nat.Prime 107014936037 := 
  check 107014936037 2 (2*(2*(109*(245447101*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p109 rfl (step (by decide) (by decide) p245447101 rfl (nil)))))
lemma p13 : Nat.Prime 13 := by norm_num
lemma p1223 : Nat.Prime 1223 := by norm_num
lemma p31 : Nat.Prime 31 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p584971 : Nat.Prime 584971 := 
  check 584971 23 (2*(3*(5*(17*(31*(37*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p17 rfl (step (by decide) (by decide) p31 rfl (step (by decide) (by decide) p37 rfl (nil)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p167408170723 : Nat.Prime 167408170723 := 
  check 167408170723 2 (2*(3*(3*(13*(1223*(584971*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p13 rfl (step (by decide) (by decide) p1223 rfl (step (by decide) (by decide) p584971 rfl (nil)))))))
lemma p521 : Nat.Prime 521 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p5499677 : Nat.Prime 5499677 := 
  check 5499677 2 (2*(2*(7*(13*(29*(521*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p7 rfl (step (by decide) (by decide) p13 rfl (step (by decide) (by decide) p29 rfl (step (by decide) (by decide) p521 rfl (nil)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1468193771921 : Nat.Prime 1468193771921 := 
  check 1468193771921 3 (2*(2*(2*(2*(5*(47*(71*(5499677*1)))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p47 rfl (step (by decide) (by decide) p71 rfl (step (by decide) (by decide) p5499677 rfl (nil)))))))))
lemma p19 : Nat.Prime 19 := by norm_num
lemma p435641 : Nat.Prime 435641 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p3485129 : Nat.Prime 3485129 := 
  check 3485129 3 (2*(2*(2*(435641*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p435641 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p898305940267 : Nat.Prime 898305940267 := 
  check 898305940267 7 (2*(3*(7*(17*(19*(19*(3485129*1))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p7 rfl (step (by decide) (by decide) p17 rfl (step (by decide) (by decide) p19 rfl (step (by decide) (by decide) p19 rfl (step (by decide) (by decide) p3485129 rfl (nil))))))))
lemma p3389 : Nat.Prime 3389 := by norm_num
lemma p331207 : Nat.Prime 331207 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p134695262761 : Nat.Prime 134695262761 := 
  check 134695262761 14 (2*(2*(2*(3*(5*(3389*(331207*1))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p3389 rfl (step (by decide) (by decide) p331207 rfl (nil))))))))
lemma p43067 : Nat.Prime 43067 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p2855342101 : Nat.Prime 2855342101 := 
  check 2855342101 18 (2*(2*(3*(5*(5*(13*(17*(43067*1)))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p13 rfl (step (by decide) (by decide) p17 rfl (step (by decide) (by decide) p43067 rfl (nil)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p217005999677 : Nat.Prime 217005999677 := 
  check 217005999677 2 (2*(2*(19*(2855342101*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p19 rfl (step (by decide) (by decide) p2855342101 rfl (nil)))))
lemma p59 : Nat.Prime 59 := by norm_num
lemma p19889 : Nat.Prime 19889 := by norm_num
lemma p93377 : Nat.Prime 93377 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p657440004163 : Nat.Prime 657440004163 := 
  check 657440004163 2 (2*(3*(59*(19889*(93377*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p59 rfl (step (by decide) (by decide) p19889 rfl (step (by decide) (by decide) p93377 rfl (nil))))))
lemma p271 : Nat.Prime 271 := by norm_num
lemma p45631 : Nat.Prime 45631 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p5020596407 : Nat.Prime 5020596407 := 
  check 5020596407 5 (2*(7*(29*(271*(45631*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p7 rfl (step (by decide) (by decide) p29 rfl (step (by decide) (by decide) p271 rfl (step (by decide) (by decide) p45631 rfl (nil))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p251029820351 : Nat.Prime 251029820351 := 
  check 251029820351 7 (2*(5*(5*(5020596407*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5020596407 rfl (nil)))))
lemma p337 : Nat.Prime 337 := by norm_num
lemma p167911 : Nat.Prime 167911 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p174171729547 : Nat.Prime 174171729547 := 
  check 174171729547 2 (2*(3*(3*(3*(3*(19*(337*(167911*1)))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p19 rfl (step (by decide) (by decide) p337 rfl (step (by decide) (by decide) p167911 rfl (nil)))))))))
end Cert
end Twelve

namespace Twelve
noncomputable section
open Finset
def F : Fin 24 → E := ![
  ((50055,314699),(230000000051,122298926903)),
  ((27451,267883),(627962426303,122298926903)),
  ((63493,274079),(627962426303,36955701337)),
  ((38675,255371),(1048806350197,36955701337)),
  ((20335,315249),(1048806350197,90951986743)),
  ((21643,326931),(936329345383,90951986743)),
  ((47381,355877),(936329345383,15836312227)),
  ((63789,340003),(699424764989,15836312227)),
  ((35013,183295),(699424764989,139180232431)),
  ((35951,262115),(376033305787,139180232431)),
  ((34697,173317),(376033305787,213209162339)),
  ((27345,205013),(230000000051,213209162339)),
  ((17715,119581),(230000000051,384053904877)),
  ((19193,93863),(726908160607,384053904877)),
  ((26535,217679),(881028524239,122298926903)),
  ((26265,250991),(881028524239,107014936037)),
  ((24955,142329),(1048806350197,167408170723)),
  ((16901,150447),(1468193771921,167408170723)),
  ((33565,218229),(898305940267,90951986743)),
  ((27125,190307),(898305940267,134695262761)),
  ((28083,139895),(699424764989,217005999677)),
  ((31979,133525),(657440004163,217005999677)),
  ((51447,266455),(251029820351,139180232431)),
  ((31053,242317),(251029820351,174171729547))]
def H := univ.image F
def r (i : Fin 12) : E := F ⟨i.val,by omega⟩
def Tix : Fin 6 → Fin 3 → Fin 24 :=
  ![![11,12,13],![15,14,1],![3,16,17],![19,18,5],![7,20,21],![23,22,9]]
def ps (j : Fin 6) : T := fun i => F (Tix j i)
def fam := univ.image ps
def sx (i : Fin 24) := decide (Nat.mod i.val 4 = 0 ∨ Nat.mod i.val 4 = 3 ∨
  (12 ≤ i.val ∧ Nat.mod i.val 4 = 2))
def sy (i : Fin 24) := decide (Nat.mod i.val 4 < 2 ∨ (12 ≤ i.val ∧ Nat.mod i.val 4 = 2))
def label (u : ℕ) (s : Bool) := if s then pos u else neg u
def facts (e : E) (l h : Bool) : Prop := ok e ∧ label e.1.1 l ∧ label e.1.2 h

lemma edgeOK (a b p q : ℕ) (l h : Bool) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (he : a*p + b*q = N ∧ p ≠ q ∧ N < p^2 ∧ N < q^2 ∧ N < a^4 ∧ b^3 ≤ N ∧
      4*a < b ∧ 1 ≤ a ∧ a ≤ N ∧ 1 ≤ b ∧ b ≤ N ∧ 1 ≤ p ∧ p ≤ N ∧ 1 ≤ q ∧ q ≤ N ∧
      Nat.mod a 2 = 1 ∧ Nat.mod b 2 = 1) (ha : label a l) (hb : label b h) :
    facts ((a,b),(p,q)) l h := by
  obtain ⟨e,ne,p2,q2,a4,b3,gr,a1,an,b1,bn,p1,pn,q1,qn,oa,ob⟩ := he
  unfold facts ok
  rw [pool,mem_filter]
  refine ⟨⟨⟨?_,e,ne,hp,hq,p2,q2,?_,?_,a4,b3,?_⟩,
    Nat.odd_iff.mpr oa,Nat.odd_iff.mpr ob,?_,?_⟩,ha,hb⟩
  · simp only [J,mem_product,mem_Icc]
    exact ⟨⟨⟨a1,an⟩,⟨b1,bn⟩⟩,⟨⟨p1,pn⟩,⟨q1,qn⟩⟩⟩
  · rw [growth.1]; exact Nat.mul_pos a1 p1
  · change a*p+margin < N
    rw [growth.1,Nat.add_zero,← e]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos b1 q1)
  · change (a:ℝ) * Real.exp (L^(3/50:ℝ)) < b
    have gg : 4*(a:ℝ) < b := by exact_mod_cast gr
    rw [mul_comm]
    exact lt_trans (mul_lt_mul_of_pos_right growth.2 (by positivity)) gg
  · cases l
    · exact .inr ha
    · exact .inl ha
  · cases h
    · exact .inr hb
    · exact .inl hb

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
lemma tab (i : Fin 24) : facts (F i) (sx i) (sy i) := by
  fin_cases i
  · exact edgeOK 50055 314699 230000000051 122298926903 true true Cert.p230000000051 Cert.p122298926903 (by decide)
      (certpos 50055 3 5 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 314699 7 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 27451 267883 627962426303 122298926903 false true Cert.p627962426303 Cert.p122298926903 (by decide)
      (certneg 27451 (by decide) (by decide) (by decide))
      (certpos 267883 7 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 63493 274079 627962426303 36955701337 false false Cert.p627962426303 Cert.p36955701337 (by decide)
      (certneg 63493 (by decide) (by decide) (by decide))
      (certneg 274079 (by decide) (by decide) (by decide))
  · exact edgeOK 38675 255371 1048806350197 36955701337 true false Cert.p1048806350197 Cert.p36955701337 (by decide)
      (certpos 38675 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 255371 (by decide) (by decide) (by decide))
  · exact edgeOK 20335 315249 1048806350197 90951986743 true true Cert.p1048806350197 Cert.p90951986743 (by decide)
      (certpos 20335 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 315249 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 21643 326931 936329345383 90951986743 false true Cert.p936329345383 Cert.p90951986743 (by decide)
      (certneg 21643 (by decide) (by decide) (by decide))
      (certpos 326931 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 47381 355877 936329345383 15836312227 false false Cert.p936329345383 Cert.p15836312227 (by decide)
      (certneg 47381 (by decide) (by decide) (by decide))
      (certneg 355877 (by decide) (by decide) (by decide))
  · exact edgeOK 63789 340003 699424764989 15836312227 true false Cert.p699424764989 Cert.p15836312227 (by decide)
      (certpos 63789 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 340003 (by decide) (by decide) (by decide))
  · exact edgeOK 35013 183295 699424764989 139180232431 true true Cert.p699424764989 Cert.p139180232431 (by decide)
      (certpos 35013 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 183295 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 35951 262115 376033305787 139180232431 false true Cert.p376033305787 Cert.p139180232431 (by decide)
      (certneg 35951 (by decide) (by decide) (by decide))
      (certpos 262115 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 34697 173317 376033305787 213209162339 false false Cert.p376033305787 Cert.p213209162339 (by decide)
      (certneg 34697 (by decide) (by decide) (by decide))
      (certneg 173317 (by decide) (by decide) (by decide))
  · exact edgeOK 27345 205013 230000000051 213209162339 true false Cert.p230000000051 Cert.p213209162339 (by decide)
      (certpos 27345 3 5 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 205013 (by decide) (by decide) (by decide))
  · exact edgeOK 17715 119581 230000000051 384053904877 true true Cert.p230000000051 Cert.p384053904877 (by decide)
      (certpos 17715 3 5 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 119581 7 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 19193 93863 726908160607 384053904877 false true Cert.p726908160607 Cert.p384053904877 (by decide)
      (certneg 19193 (by decide) (by decide) (by decide))
      (certpos 93863 7 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 26535 217679 881028524239 122298926903 true true Cert.p881028524239 Cert.p122298926903 (by decide)
      (certpos 26535 3 5 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 217679 7 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 26265 250991 881028524239 107014936037 true false Cert.p881028524239 Cert.p107014936037 (by decide)
      (certpos 26265 3 5 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 250991 (by decide) (by decide) (by decide))
  · exact edgeOK 24955 142329 1048806350197 167408170723 true true Cert.p1048806350197 Cert.p167408170723 (by decide)
      (certpos 24955 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 142329 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 16901 150447 1468193771921 167408170723 false true Cert.p1468193771921 Cert.p167408170723 (by decide)
      (certneg 16901 (by decide) (by decide) (by decide))
      (certpos 150447 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 33565 218229 898305940267 90951986743 true true Cert.p898305940267 Cert.p90951986743 (by decide)
      (certpos 33565 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 218229 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 27125 190307 898305940267 134695262761 true false Cert.p898305940267 Cert.p134695262761 (by decide)
      (certpos 27125 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 190307 (by decide) (by decide) (by decide))
  · exact edgeOK 28083 139895 699424764989 217005999677 true true Cert.p699424764989 Cert.p217005999677 (by decide)
      (certpos 28083 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 139895 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 31979 133525 657440004163 217005999677 false true Cert.p657440004163 Cert.p217005999677 (by decide)
      (certneg 31979 (by decide) (by decide) (by decide))
      (certpos 133525 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 51447 266455 251029820351 139180232431 true true Cert.p251029820351 Cert.p139180232431 (by decide)
      (certpos 51447 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 266455 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 31053 242317 251029820351 174171729547 true false Cert.p251029820351 Cert.p174171729547 (by decide)
      (certpos 31053 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 242317 (by decide) (by decide) (by decide))

lemma xy (i : Fin 24) : (x (F i) = if sx i then 1 else -1) ∧
    (y (F i) = if sy i then 1 else -1) := by
  obtain ⟨_,h,k⟩ := tab i
  unfold label at h k
  constructor
  · split_ifs at h ⊢ <;> exact h.1
  · split_ifs at k ⊢ <;> exact k.1

lemma inj : Function.Injective F := by
  have h : ∀ i j, F i = F j → i = j := by decide
  exact fun _ _ => h _ _

lemma inH (i : Fin 24) : F i ∈ H := mem_image_of_mem _ (mem_univ _)
end
end Twelve

namespace Twelve
open Finset
def rs (e : E) := (e.2.1,labs e.1.1)
def cs (e : E) := (e.2.2,labs e.1.2)
lemma rsr (e : E) : sr e = rs e := by simp [sr,rs,sig_small]
lemma csc (e : E) : sc e = cs e := by simp [sc,cs,sig_small]
lemma psv (j : Fin 6) : V H x y sr sc (ps j) := by
  have a : ∀ j, sx (Tix j 0) = true ∧ sy (Tix j 0) = false ∧ sx (Tix j 1) = true ∧
      sy (Tix j 1) = true ∧ sx (Tix j 2) = false ∧ sy (Tix j 2) = true := by decide
  have b : ∀ j, rs (ps j 0) = rs (ps j 1) ∧ cs (ps j 1) = cs (ps j 2) := by decide
  obtain ⟨h,i,k,l,m,n⟩ := a j
  refine ⟨fun _ => inH _,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · simp only [ps,(xy _).1,h,↓reduceIte]
  · simp only [ps,(xy _).2,i,Bool.false_eq_true,↓reduceIte]
  · simp only [ps,(xy _).1,k,↓reduceIte]
  · simp only [ps,(xy _).2,l,↓reduceIte]
  · simp only [ps,(xy _).1,m,Bool.false_eq_true,↓reduceIte]
  · simp only [ps,(xy _).2,n,↓reduceIte]
  · simp only [rsr]; exact (b j).1
  · simp only [csc]; exact (b j).2

lemma apart (i j : Fin 6) (ne : i ≠ j) : Disjoint (used (ps i)) (used (ps j)) := by
  have h : ∀ i j k l, Tix i k = Tix j l → i = j := by decide
  rw [disjoint_left]
  intro e he he'
  obtain ⟨k,_,rfl⟩ := mem_image.mp he
  obtain ⟨l,_,hl⟩ := mem_image.mp he'
  exact ne (h _ _ k l (inj hl.symm))

lemma famcard : fam.card = 6 := by
  have pinj : Function.Injective ps := by
    intro i j e
    by_contra h
    have hd := apart i j h
    rw [e] at hd
    exact disjoint_left.mp hd (mem_image_of_mem _ (mem_univ 0)) (mem_image_of_mem _ (mem_univ 0))
  rw [fam,card_image_of_injective _ pinj,card_univ,Fintype.card_fin]

lemma cycle (i : Fin 12) : ok (r i) ∧
    (if Nat.mod i.val 4 = 0 ∨ Nat.mod i.val 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
    (if Nat.mod i.val 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
    (if Nat.mod i.val 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1))) := by
  have h := tab ⟨i.val, by omega⟩
  refine ⟨h.1,?_,?_,?_⟩
  · simpa [r,label,sx,show ¬12 ≤ i.val by omega] using h.2.1
  · simpa [r,label,sy,show ¬12 ≤ i.val by omega] using h.2.2
  · simp only [rsr,csc]
    clear h
    revert i
    decide

lemma rinj : Function.Injective (fun i => sr (r (ev i))) ∧
    Function.Injective (fun i => sc (r (ev i))) := by
  have pr : ∀ i j, (r (ev i)).2.1 = (r (ev j)).2.1 → i = j := by decide
  have qr : ∀ i j, (r (ev i)).2.2 = (r (ev j)).2.2 → i = j := by decide
  exact ⟨fun i j h => pr _ _ (congrArg (fun z : Side => z.1) h),fun i j h => qr _ _ (congrArg (fun z : Side => z.1) h)⟩

lemma hit (t : T) (h : V H x y sr sc t) : ¬Disjoint (used t) (sides r) := by
  intro dd
  obtain ⟨ht,xa,ya,⟨xb,yb⟩,xc,yc,eq,eq'⟩ := h
  have pick (i : Fin 3) : ∃ j : Fin 24, 12 ≤ j.val ∧ t i = F j := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (ht i)
    refine ⟨j,?_,hj.symm⟩
    by_contra! h
    exact disjoint_left.mp dd (mem_image_of_mem _ (mem_univ i))
      (mem_image.mpr ⟨⟨j.val,h⟩,mem_univ _,hj⟩)
  obtain ⟨i,hi,u⟩ := pick 0
  obtain ⟨j,hj,v⟩ := pick 1
  obtain ⟨k,hk,w⟩ := pick 2
  have ex : sy i = false := by
    rw [u,(xy _).2] at ya
    split at ya
    · norm_num at ya
    · exact Bool.eq_false_iff.mpr (by assumption)
  have ey : sx k = false := by
    rw [w,(xy _).1] at xc
    split at xc
    · norm_num at xc
    · exact Bool.eq_false_iff.mpr (by assumption)
  have all : ∀ j : Fin 24, 12 ≤ j.val →
      (∀ i : Fin 24, 12 ≤ i.val → sy i = false → (F i).2.1 ≠ (F j).2.1) ∨
      (∀ k : Fin 24, 12 ≤ k.val → sx k = false → (F j).2.2 ≠ (F k).2.2) := by decide
  rw [u,v] at eq
  rw [v,w] at eq'
  rcases all j hj with left|right
  · exact left i hi ex (congrArg (fun z : Side => z.1) eq)
  · exact right k hk ey (congrArg (fun z : Side => z.1) eq')
end Twelve

open Twelve in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
theorem Conjectures.TriangleLogSaving.Et03 : (open scoped Classical in
let witness := fun (n : ℕ) (H : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) =>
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
  let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
    (ArithmeticFunction.moebius d : ℝ))
  let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
  let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
  let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
  let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
  let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
  let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
   (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
  let isPP := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => c e.1.1 = 1 ∧ c e.1.2 = 1
  let isNN := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => c e.1.1 = -1 ∧ c e.1.2 = -1
  let walk12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
   ∀ i : Fin 12, allowed (r i) ∧
    (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
    (if i.val % 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
    (if i.val % 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))
  let ring12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => walk12 r ∧
   Function.Injective (fun j : Fin 6 => sr (r ⟨2*j.val, by omega⟩)) ∧
   Function.Injective (fun j : Fin 6 => sc (r ⟨2*j.val, by omega⟩))
  let edges12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image r
  let valid := fun t : (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => (∀ i, t i ∈ H) ∧
   c (t 0).1.1 = 1 ∧ c (t 0).1.2 = -1 ∧ isPP (t 1) ∧
   c (t 2).1.1 = -1 ∧ c (t 2).1.2 = 1 ∧ sr (t 0) = sr (t 1) ∧ sc (t 1) = sc (t 2)
  let used := fun t : (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image t
  let fam := fun X : Finset (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => (∀ t ∈ X, valid t) ∧
   ∀ t ∈ X, ∀ u ∈ X, t ≠ u → Disjoint (used t) (used u)
  let separated := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => ring12 r ∧ edges12 r ⊆ H ∧
   ∀ t : (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))), valid t → ¬ Disjoint (used t) (edges12 r)
  (∀ e ∈ H, allowed e) ∧ (∃ X, fam X ∧ X.card = 6) ∧ ∃ r, separated r
(∀ n : ℕ, 4 ≤ n → Even n → ∀ H, witness n H → 24 ≤ H.card) ∧
 ∃ n : ℕ, 4 ≤ n ∧ Even n ∧ 11^16 ≤ n ∧ n < 12^16 ∧ ∃ H, witness n H ∧ H.card = 24) := by
  classical
  intro witness
  constructor
  · intro n _ _ A hw
    unfold witness at hw
    extract_lets L' m J' E' c' sig' sr' sc' pos' neg' allowed isPP isNN walk ring edges valid used' fam' sep at hw
    obtain ⟨_,⟨X,⟨val,dis⟩,size⟩,r',⟨hwalk,hsi,hqi⟩,sub,hit'⟩ := hw
    refine lower A (fun e => c' e.1.1) (fun e => c' e.1.2) sr' sc' X val dis size r' ?_
      (fun i => (hwalk i).2.2.2) hsi hqi sub hit'
    intro i
    obtain ⟨_,h,k,_⟩ := hwalk i
    constructor
    · change (if Nat.mod i.val 4 = 0 ∨ Nat.mod i.val 4 = 3 then pos' (r' i).1.1 else neg' (r' i).1.1) at h
      split_ifs at h ⊢ <;> exact h.1
    · change (if Nat.mod i.val 4 < 2 then pos' (r' i).1.2 else neg' (r' i).1.2) at k
      split_ifs at k ⊢ <;> exact k.1
  · refine ⟨N,by decide,⟨25000000000000001,rfl⟩,by decide,by decide,H,?_,?_⟩
    · refine ⟨?_,⟨fam,⟨?_,?_⟩,famcard⟩,r,⟨cycle,rinj.1,rinj.2⟩,?_,hit⟩
      · intro e he
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
        exact (tab i).1
      · intro t ht
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
        exact psv i
      · intro t ht u hu hne
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
        exact apart _ _ (fun e => hne (congrArg ps e))
      · intro e he
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
        exact inH _
    · rw [H, Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
