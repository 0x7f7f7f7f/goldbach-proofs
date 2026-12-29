import Mathlib

namespace SA

lemma add_nil {R : Type} [Ring R] (x s : R) (hc : Commute x s) (h : x*x = 0)
    (n : ℕ) :
    (x+s)^(n+1) = ((n+1 : ℕ) : R) * (x * s^n) + s^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (x+s), ih, mul_add, ← mul_assoc, ← (Nat.cast_commute _ (x+s)).eq,
      mul_assoc]
    have ha : (x+s) * (x * s^n) = x * s^(n+1) := by
      rw [← mul_assoc, add_mul, h, zero_add, hc.symm.eq, mul_assoc, ← pow_succ']
    rw [ha, add_mul x s, ← pow_succ' s (n+1), Nat.cast_succ (n+1), add_mul,
        one_mul, ← add_assoc _ (x * s^(n+1))]

lemma pair_power {R α : Type} [Ring R] [DecidableEq α] (P : α → R)
    (hc : ∀ i j, Commute (P i) (P j)) (hz : ∀ i, P i * P i = 0)
    (l : List α) (hl : l.Nodup) :
    (∑ i ∈ l.toFinset, P i)^l.length = (l.length.factorial : R) * (l.map P).prod ∧
    (∑ i ∈ l.toFinset, P i)^(l.length+1) = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp hl
    obtain ⟨hs,he⟩ := ih hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hna), List.length_cons,
      List.map_cons, List.prod_cons]
    let s := ∑ i ∈ l.toFinset, P i
    have c : Commute (P a) s := Commute.sum_right _ _ _ (fun j _ => hc a j)
    constructor
    · rw [add_nil _ _ c (hz a), he, add_zero, hs, Nat.factorial_succ, Nat.cast_mul,
        ← mul_assoc (P a), ← (Nat.cast_commute _ (P a)).eq, mul_assoc, mul_assoc]
    · rw [add_nil _ _ c (hz a) (l.length+1), pow_succ s (l.length+1), he]
      simp

end SA


namespace SA

lemma perturb {A R : Type} [CommRing A] [Ring R] [Algebra A R]
    (D : ℕ → Submodule A R) (ho : (1:R) ∈ D 0)
    (hm : ∀ {i j : ℕ} {x y : R}, x ∈ D i → y ∈ D j → x*y ∈ D (i+j))
    (I : Ideal A) (k m : ℕ) (hnil : I^k=⊥) (L d : R) (hl : L ∈ D 2)
    (hd : d ∈ I • D 2)
    (hs : ∀ z ∈ D (2*k+m), ∃ y ∈ D m, L^k*y=z) :
    ∀ z ∈ D (2*k+m), ∃ y ∈ D m, (L+d)^k*y=z := by
  have hright {i j : ℕ} {x y : R} (hx : x ∈ D i) (hy : y ∈ I • D j) :
      x * y ∈ I • D (i+j) := by
    refine Submodule.smul_induction_on (p := fun z => x*z ∈ I • D (i+j)) hy ?_ ?_
    · intro a ha b hb
      rw [mul_smul_comm]
      exact Submodule.smul_mem_smul ha (hm hx hb)
    · intro u v hu hv
      rw [mul_add]
      exact Submodule.add_mem _ hu hv
  have hleft {i j : ℕ} {x y : R} (hx : x ∈ I • D i) (hy : y ∈ D j) :
      x * y ∈ I • D (i+j) := by
    refine Submodule.smul_induction_on (p := fun z => z*y ∈ I • D (i+j)) hx ?_ ?_
    · intro a ha b hb
      rw [smul_mul_assoc]
      exact Submodule.smul_mem_smul ha (hm hb hy)
    · intro u v hu hv
      rw [add_mul]
      exact Submodule.add_mem _ hu hv
  have hp (i : ℕ) : L^i ∈ D (2*i) ∧ L^i - (L+d)^i ∈ I • D (2*i) := by
    induction i with
    | zero => simpa using ho
    | succ i ih =>
      rw [Nat.mul_succ, pow_succ, pow_succ]
      refine ⟨hm ih.1 hl, ?_⟩
      rw [show L^i * L - (L+d)^i * (L+d) =
        (L^i - (L+d)^i) * (L+d) - L^i * d by noncomm_ring]
      exact Submodule.sub_mem _ (hleft ih.2 ((D 2).add_mem hl (Submodule.smul_le_right hd)))
        (hright ih.1 hd)
  let N := D (2*k+m)
  let V := (D m).map (LinearMap.mulLeft A ((L+d)^k))
  have hN : N ≤ V ⊔ I • N := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hs z hz
    apply Submodule.mem_sup.mpr
    exact ⟨_, ⟨y,hy,rfl⟩, _, hleft (hp k).2 hy, by
      change (L+d)^k*y + (L^k-(L+d)^k)*y = _
      rw [sub_mul, add_sub_cancel]⟩
  have hj (j : ℕ) : N ≤ V ⊔ I^j • N := by
    induction j with
    | zero => rw [pow_zero, Submodule.one_smul]; exact le_sup_right
    | succ j ih =>
      rw [pow_succ' I, Submodule.mul_smul]
      refine hN.trans (sup_le le_sup_left ?_)
      have hle : I • N ≤ I • (V ⊔ I^j • N) :=
        Submodule.smul_le.mpr fun _ ha _ hx => Submodule.smul_mem_smul ha (ih hx)
      rw [Submodule.smul_sup] at hle
      exact hle.trans (sup_le_sup_right Submodule.smul_le_right _)
  have hfinal := hj k
  rw [hnil, Submodule.bot_smul, sup_bot_eq] at hfinal
  exact fun _ hz => hfinal hz

end SA


namespace SA
noncomputable section

abbrev J (r : ℕ) := Fin r × Fin 2
abbrev E (A : Type) [CommRing A] (r : ℕ) := ExteriorAlgebra A (J r → A)

variable (A : Type) [CommRing A] {r : ℕ}

def u (i : J r) : E A r := ExteriorAlgebra.ι A (Pi.single i (1 : A) : J r → A)

def word (l : List (J r)) : E A r := (l.map (u A)).prod

def piece (r m : ℕ) : Submodule A (E A r) := Submodule.span A
  (Set.range fun v : Fin m → J r => (List.ofFn fun j => u A (v j)).prod)

lemma word_nil : word A ([] : List (J r)) = 1 := rfl

lemma word_cons (x : J r) (l : List (J r)) : word A (x::l) = u A x * word A l := by
  simp [word]

lemma word_append (l m : List (J r)) : word A (l++m) = word A l * word A m := by
  simp [word]

lemma word_mem (l : List (J r)) : word A l ∈ piece A r l.length := by
  apply Submodule.subset_span
  refine ⟨l.get, ?_⟩
  change (List.ofFn (u A ∘ l.get)).prod = (l.map (u A)).prod
  rw [← List.map_ofFn, List.ofFn_get]

lemma piece_one : (1 : E A r) ∈ piece A r 0 := word_mem A []

lemma piece_ind {m : ℕ} {p : E A r → Prop}
    (w : ∀ l : List (J r), l.length = m → p (word A l))
    (z : p 0) (a : ∀ x y, p x → p y → p (x+y))
    (s : ∀ (b : A) x, p x → p (b • x)) {x : E A r} (hx : x ∈ piece A r m) :
    p x := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨v,rfl⟩ := h
    simpa only [word, List.map_ofFn, Function.comp_def] using w (List.ofFn v) List.length_ofFn
  | zero => exact z
  | add x y _ _ ih jh => exact a x y ih jh
  | smul b x _ ih => exact s b x ih

lemma piece_mul {i j : ℕ} {x y : E A r}
    (hx : x ∈ piece A r i) (hy : y ∈ piece A r j) : x*y ∈ piece A r (i+j) := by
  refine piece_ind A (p := fun x => x*y ∈ piece A r (i+j)) ?_ ?_ ?_ ?_ hx
  · intro l hl
    refine piece_ind A (p := fun y => word A l*y ∈ piece A r (i+j)) ?_ ?_ ?_ ?_ hy
    · intro m hm
      rw [← word_append, ← hl, ← hm, ← List.length_append]
      exact word_mem A _
    · rw [mul_zero]
      exact Submodule.zero_mem _
    · intro b c hb hc
      rw [mul_add]
      exact Submodule.add_mem _ hb hc
    · intro a b hb
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ hb
  · rw [zero_mul]
    exact Submodule.zero_mem _
  · intro b c hb hc
    rw [add_mul]
    exact Submodule.add_mem _ hb hc
  · intro a b hb
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hb

lemma piece_pow {x : E A r} (hx : x ∈ piece A r 2) (k : ℕ) : x^k ∈ piece A r (2*k) := by
  induction k with
  | zero => simpa using (piece_one (r:=r) A)
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact piece_mul A ih hx

def pair (i : Fin r) := u A (i,0) * u A (i,1)
def block (s : Finset (Fin r)) := ∑ i ∈ s, pair A i

lemma two_mem (i j : J r) : u A i * u A j ∈ piece A r 2 := by
  simpa only [List.length_cons, List.length_nil, word_cons, word_nil, mul_one] using word_mem A [i,j]

lemma block_mem (s : Finset (Fin r)) : block A s ∈ piece A r 2 :=
  Submodule.sum_mem _ (fun i _ => two_mem A (i,0) (i,1))

lemma anticomm (i j : J r) : u A i * u A j = -(u A j * u A i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

lemma sq (i : J r) : u A i * u A i = 0 := ExteriorAlgebra.ι_sq_zero _

lemma pair_comm_u (i : Fin r) (x : J r) : Commute (pair A i) (u A x) := by
  unfold Commute SemiconjBy pair
  rw [mul_assoc, anticomm A (i,1) x, mul_neg, ← mul_assoc, anticomm A (i,0) x, neg_mul,
    neg_neg, mul_assoc]

lemma pair_kill (i : Fin r) (j : Fin 2) : pair A i * u A (i,j) = 0 := by
  fin_cases j
  · change pair A i * u A (i,0) = 0
    rw [(pair_comm_u A i (i,0)).eq, pair, ← mul_assoc, sq, zero_mul]
  · change pair A i * u A (i,1) = 0
    rw [pair, mul_assoc, sq, mul_zero]

lemma pair_comm (i j : Fin r) : Commute (pair A i) (pair A j) :=
  (pair_comm_u A i (j,0)).mul_right (pair_comm_u A i (j,1))

lemma pair_sq (i : Fin r) : pair A i * pair A i = 0 := by
  change pair A i * (u A (i,0) * u A (i,1)) = 0
  rw [← mul_assoc, pair_kill, zero_mul]

lemma block_comm (s t : Finset (Fin r)) : Commute (block A s) (block A t) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => pair_comm A i j

end
end SA

namespace SA
noncomputable section
variable (A : Type) [CommRing A] {r : ℕ}

lemma word_perm {l m : List (J r)} (h : l.Perm m) :
    word A l = word A m ∨ word A l = -word A m := by
  induction h with
  | nil => exact Or.inl rfl
  | cons x _ ih =>
    rw [word_cons, word_cons]
    rcases ih with hl|hl
    · exact Or.inl (by rw [hl])
    · exact Or.inr (by rw [hl, mul_neg])
  | swap x y l =>
    right
    simp only [word_cons, ← mul_assoc]
    rw [anticomm A y x, neg_mul]
  | trans _ _ ih jh =>
    rcases ih with hi|hi <;> rcases jh with hj|hj <;> simp [hi,hj]

lemma word_zero {l : List (J r)} (h : ¬ l.Nodup) : word A l = 0 := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hx : x ∈ l
    · have he : word A (x::x::l.erase x) = 0 := by
        rw [word_cons, word_cons, ← mul_assoc, sq, zero_mul]
      rcases word_perm A ((List.perm_cons_erase hx).cons x) with e|e <;> simp [e,he]
    · rw [word_cons, ih (by simpa [hx] using h), mul_zero]

def flat : List (Fin r) → List (J r)
  | [] => []
  | i::t => (i,0)::(i,1)::flat t

lemma flat_length (t : List (Fin r)) : (flat t).length = 2*t.length := by
  induction t with
  | nil => simp [flat]
  | cons x t ih => simp [flat,ih,Nat.mul_succ]

lemma in_flat (x : J r) (t : List (Fin r)) (hx : x.1 ∈ t) : x ∈ flat t := by
  induction t with
  | nil => simp at hx
  | cons i t ih =>
    rcases List.mem_cons.mp hx with h|h
    · subst i
      obtain ⟨a,b⟩ := x
      fin_cases b <;> simp [flat]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))

lemma pairperm (x y : J r) (hf : y.1 = x.1) (hne : x ≠ y) :
    [x,y].Perm [(x.1,0),(x.1,1)] := by
  obtain ⟨i,b⟩ := x
  obtain ⟨j,c⟩ := y
  change j = i at hf
  subst j
  fin_cases b <;> fin_cases c
  · exact False.elim (hne rfl)
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ []
  · exact False.elim (hne rfl)

lemma split_word (l : List (J r)) (hl : l.Nodup) :
    ∃ (t : List (Fin r)) (s : List (J r)), l.Perm (flat t ++ s) ∧ t.Nodup ∧
      (s.map Prod.fst).Nodup ∧ List.Disjoint t (s.map Prod.fst) := by
  induction l with
  | nil => exact ⟨[],[],List.Perm.refl _,by simp, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨t,s,hp,ht,hs,hd⟩ := ih hl
    have hxt : x.1 ∉ t :=
      fun h => hx (hp.mem_iff.mpr (List.mem_append_left s (in_flat x t h)))
    by_cases hxs : x.1 ∈ s.map Prod.fst
    · obtain ⟨y,hy,hyx⟩ := List.mem_map.mp hxs
      have hne : x ≠ y := fun e => hx (e.symm ▸ hp.mem_iff.mpr (List.mem_append_right _ hy))
      have hys := List.perm_cons_erase hy
      have hp' : l.Perm (y::(flat t ++ s.erase y)) :=
        (hp.trans (hys.append_left _)).trans
          (List.perm_cons_append_cons y (List.Perm.refl _)).symm
      have hsm : (s.map Prod.fst).Perm (x.1::(s.erase y).map Prod.fst) := by
        simpa only [List.map_cons,hyx] using hys.map Prod.fst
      obtain ⟨hns,hds⟩ := List.nodup_cons.mp (hsm.nodup_iff.mp hs)
      refine ⟨x.1::t,s.erase y, (hp'.cons x).trans
        ((pairperm x y hyx hne).append_right (flat t ++ s.erase y)),
        List.nodup_cons.mpr ⟨hxt,ht⟩, hds, ?_⟩
      intro a ha hb
      rcases List.mem_cons.mp ha with h|h
      · exact hns (h ▸ hb)
      · exact hd h (hsm.mem_iff.mpr (List.mem_cons_of_mem _ hb))
    · refine ⟨t,x::s,List.perm_cons_append_cons x hp,ht,List.nodup_cons.mpr ⟨hxs,hs⟩,?_⟩
      intro a ha hb
      rcases List.mem_cons.mp hb with h|h
      · exact hxt (h ▸ ha)
      · exact hd ha h

lemma flat_word (t : List (Fin r)) : word A (flat t) = (t.map (pair A)).prod := by
  induction t with
  | nil => simp [flat,word]
  | cons x t ih => simp only [flat,word_cons,ih,List.map_cons,List.prod_cons,pair,mul_assoc]

lemma pair_kill_word (s : List (J r)) (i : Fin r) (hi : i ∈ s.map Prod.fst) :
    pair A i * word A s = 0 := by
  induction s with
  | nil => simp at hi
  | cons x s ih =>
    rw [word_cons, ← mul_assoc]
    rcases List.mem_cons.mp hi with h|h
    · subst i
      rw [pair_kill,zero_mul]
    · rw [(pair_comm_u A i x).eq,mul_assoc,ih h,mul_zero]

lemma block_kill (s : List (J r)) : block A (s.map Prod.fst).toFinset * word A s = 0 := by
  rw [block,Finset.sum_mul]
  exact Finset.sum_eq_zero fun i hi => pair_kill_word A s i (List.mem_toFinset.mp hi)

end
end SA

namespace SA
noncomputable section
variable (A : Type) [CommRing A] {r : ℕ}

lemma lift_chain {L P : E A r} (hl : L ∈ piece A r 2) (hp : P ∈ piece A r 2)
    (hc : Commute L P) (h a s : ℕ) (ha : a ≤ h) {z : E A r} (hz : z ∈ piece A r s)
    (h0 : (L-P)^(a+1) * z = 0) :
    ∃ y ∈ piece A r (s + 2*a), L^(h-a) * y = P^h * z := by
  induction h generalizing a s z with
  | zero =>
    have he : a = 0 := by omega
    subst a
    exact ⟨z,by simpa using hz, by simp⟩
  | succ h ih =>
    rcases eq_or_lt_of_le ha with he|hlt
    · subst a
      exact ⟨P^(h+1)*z, Nat.add_comm _ _ ▸ piece_mul A (piece_pow A hp _) hz,
        by rw [Nat.sub_self, pow_zero, one_mul]⟩
    have hal : a ≤ h := by omega
    obtain ⟨y,hy,ey⟩ := ih a s hal hz h0
    have hz' : ∃ x ∈ piece A r (s + 2*a), L^(h+1-a) * x = P^h * ((L-P)*z) := by
      cases a with
      | zero =>
        rw [pow_one] at h0
        exact ⟨0,Submodule.zero_mem _, by rw [h0,mul_zero,mul_zero]⟩
      | succ a =>
        have hm := piece_mul A (Submodule.sub_mem _ hl hp) hz
        have h0' : (L-P)^(a+1) * ((L-P)*z) = 0 := by
          rw [← mul_assoc, ← pow_succ]
          exact h0
        obtain ⟨x,hx,ex⟩ := ih a (2+s) (by omega) hm h0'
        exact ⟨x,by rw [show s + 2*(a+1) = 2+s+2*a by omega]; exact hx,
          by rw [show h+1-(a+1) = h-a by omega]; exact ex⟩
    obtain ⟨x,hx,ex⟩ := hz'
    refine ⟨y-x, Submodule.sub_mem _ hy hx, ?_⟩
    rw [mul_sub, ex, show h+1-a = h-a+1 by omega, pow_succ' L, mul_assoc, ey,
      sub_mul, mul_sub, ← mul_assoc L, (hc.pow_right _).eq, mul_assoc, sub_sub_cancel,
      ← mul_assoc, ← pow_succ]

lemma power_blocked {R : Type} [Ring R] {C Q z : R} (hc : Commute C Q)
    (hz : C*z=0) (k : ℕ) : (C+Q)^k * z = Q^k * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hq : Commute (C+Q) Q := hc.add_left (Commute.refl _)
    rw [pow_succ, mul_assoc, add_mul, hz, zero_add, ← mul_assoc, (hq.pow_left _).eq,
      mul_assoc, ih, ← mul_assoc, ← pow_succ']

lemma remove_factorial [Algebra ℚ A] {L y z : E A r} {n : ℕ} (hy : y ∈ piece A r n)
    (h : ℕ) (he : L*y = (h.factorial : E A r)*z) :
    ∃ x ∈ piece A r n, L*x = z := by
  let c : A := algebraMap ℚ A ((h.factorial : ℚ)⁻¹)
  have hc : c * (h.factorial : A) = 1 := by
    unfold c
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  refine ⟨c • y,Submodule.smul_mem _ _ hy, ?_⟩
  rw [mul_smul_comm, he, ← map_natCast (algebraMap A (E A r)), ← Algebra.smul_def,
    smul_smul, hc, one_smul]

end
end SA

namespace SA
noncomputable section

variable (A : Type) [CommRing A] {r : ℕ}

lemma block_zero (R : Finset (Fin r)) : (block A R)^(R.card+1) = 0 := by
  simpa only [block, Finset.toList_toFinset, Finset.length_toList] using
    (pair_power (pair A) (pair_comm A) (pair_sq A) R.toList R.nodup_toList).2

lemma block_power (t : List (Fin r)) (ht : t.Nodup) :
    (block A t.toFinset)^t.length = (t.length.factorial : E A r) * word A (flat t) := by
  rw [flat_word]
  exact (pair_power (pair A) (pair_comm A) (pair_sq A) t ht).1

lemma rest_block (T S : Finset (Fin r)) (hd : Disjoint T S) :
    block A Finset.univ - block A T = block A S + block A (T ∪ S)ᶜ := by
  have he := Finset.sum_add_sum_compl (T ∪ S) (pair A)
  rw [Finset.sum_union hd] at he
  unfold block
  rw [← he]
  abel

variable [Algebra ℚ A]

lemma lift_flat {n : ℕ} (hn : r ≤ n) (t : List (Fin r)) (s : List (J r))
    (he : 2*t.length + s.length = n) (ht : t.Nodup) (hs : (s.map Prod.fst).Nodup)
    (hd : List.Disjoint t (s.map Prod.fst)) :
    ∃ y ∈ piece A r (2*r-n), block A Finset.univ ^ (n-r) * y = word A (flat t ++ s) := by
  let T := t.toFinset
  let S := (s.map Prod.fst).toFinset
  let R := (T ∪ S)ᶜ
  have hdis : Disjoint T S := Finset.disjoint_left.mpr fun _ ha hb =>
    hd (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
  have hr : R.card + (t.length + s.length) = r := by
    have hc : R.card + (T ∪ S).card = r := by
      simpa only [R,Fintype.card_fin] using Finset.card_compl_add_card (T ∪ S)
    rw [Finset.card_union_of_disjoint hdis, List.toFinset_card_of_nodup ht,
      List.toFinset_card_of_nodup hs,List.length_map] at hc
    exact hc
  have h0 : (block A Finset.univ - block A T)^(R.card+1) * word A s = 0 := by
    rw [rest_block A _ _ hdis, power_blocked (block_comm A S R) (block_kill A s),
      block_zero, zero_mul]
  obtain ⟨y,hy,ey⟩ := lift_chain A (block_mem A Finset.univ) (block_mem A T)
    (block_comm A _ _) t.length R.card s.length (by omega) (word_mem A s) h0
  rw [show s.length+2*R.card=2*r-n by omega] at hy
  rw [show t.length-R.card=n-r by omega, block_power A t ht, mul_assoc, ← word_append] at ey
  exact remove_factorial A hy _ ey

lemma pure {n : ℕ} (hn : r ≤ n) :
    ∀ z ∈ piece A r n, ∃ y ∈ piece A r (2*r-n), block A Finset.univ ^ (n-r) * y = z := by
  intro z hz
  refine piece_ind A (p := fun z => ∃ y ∈ piece A r (2*r-n),
    block A Finset.univ ^ (n-r) * y = z) ?_ ?_ ?_ ?_ hz
  · intro l hl
    by_cases h : l.Nodup
    · obtain ⟨t,s,hp,ht,hs,hd⟩ := split_word l h
      have he : 2*t.length + s.length = n := by
        simpa only [List.length_append,flat_length] using hp.length_eq.symm.trans hl
      obtain ⟨y,hy,ey⟩ := lift_flat A hn t s he ht hs hd
      rcases word_perm A hp with e|e
      · exact ⟨y,hy,ey.trans e.symm⟩
      · exact ⟨-y,Submodule.neg_mem _ hy, by rw [mul_neg, ey, e]⟩
    · exact ⟨0,Submodule.zero_mem _, by rw [word_zero A h,mul_zero]⟩
  · exact ⟨0,Submodule.zero_mem _,mul_zero _⟩
  · rintro x y ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,Submodule.add_mem _ ha hb, mul_add _ _ _⟩
  · rintro b x ⟨a,ha,rfl⟩
    exact ⟨b • a,Submodule.smul_mem _ b ha,mul_smul_comm _ _ _⟩

end
end SA

theorem Conjectures.LanglandsBridges.SymplecticArtinAbelVanishing : (by
  classical
  exact
    ∀ (A : Type) [CommRing A] [Algebra ℚ A] (I : Ideal A)
      (g n : ℕ), 1 < g →
      let w := 2 * g - 2
      let r := 124 * w
      let b := 2 * r
      let J := Fin r × Fin 2
      let V := J → A
      let E := ExteriorAlgebra A V
      let u := fun i : J => ExteriorAlgebra.ι A (Pi.single i (1 : A) : V)
      let piece := fun m : ℕ => Submodule.span A
        (Set.range fun v : Fin m → J => (List.ofFn fun j => u (v j)).prod)
      30 * w < n → r < n → n ≤ b → I ^ (n - r) = ⊥ →
      ∀ q : J → J → A, (∀ i j, q i j ∈ I) →
        let ω : E := (∑ i : Fin r, u (i, 0) * u (i, 1)) +
          ∑ i : J, ∑ j : J, q i j • (u i * u j)
        (∀ z ∈ piece n, ∃ y ∈ piece (b - n), ω ^ (n - r) * y = z) ∧
        ∀ (Y Z : Type) [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]
          (f : E →ₗ[A] Y) (p : Y →ₗ[A] Z),
          (∀ j : ℕ, 1 ≤ j → 2 * j ≤ n → I ^ j = ⊥ →
            ∀ x ∈ piece (n - 2 * j), f (ω ^ j * x) = 0) →
          ∀ x ∈ piece n, f x = 0 ∧ p (f x) = 0) := by
  intro A _ _ I g n _ w r b J V E u piece _ hr hb hnil q hq ω
  change n ≤ 2*r at hb
  have he : 2*(n-r)+(b-n) = n := by unfold b; omega
  let d : E := ∑ i : J, ∑ j : J, q i j • (u i * u j)
  have hd : d ∈ I • SA.piece A r 2 := by
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem_smul (hq i j) (SA.two_mem A i j)
  have h0 : ∀ z ∈ SA.piece A r (2*(n-r)+(b-n)), ∃ y ∈ SA.piece A r (b-n),
      SA.block A Finset.univ ^ (n-r) * y = z := by
    rw [he]
    exact SA.pure A hr.le
  have h := SA.perturb (SA.piece A r) (SA.piece_one A) (SA.piece_mul A)
    I (n-r) (b-n) hnil (SA.block A Finset.univ) d (SA.block_mem A _) hd h0
  rw [he] at h
  have hs : ∀ z ∈ piece n, ∃ y ∈ piece (b-n), ω ^ (n-r) * y = z := h
  refine ⟨hs,?_⟩
  intro Y Z _ _ _ _ f p hf x hx
  obtain ⟨y,hy,ey⟩ := hs x hx
  have hy' : y ∈ piece (n-2*(n-r)) := by
    rw [show n-2*(n-r)=b-n by omega]
    exact hy
  have hf' := hf (n-r) (by omega) (by omega) hnil y hy'
  rw [ey] at hf'
  exact ⟨hf', by rw [hf',map_zero]⟩
