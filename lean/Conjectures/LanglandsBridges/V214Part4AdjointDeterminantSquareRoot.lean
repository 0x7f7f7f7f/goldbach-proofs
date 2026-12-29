import Mathlib

private theorem first_part : (by
  classical
  exact
    ∀ (k S : Type) [Field k] [CharZero k] [AddCommGroup S] [Module k S]
      [FiniteDimensional k S] (n : ℕ)
      (a b : Fin n → Module.End k S)
      (B : S →ₗ[k] S →ₗ[k] k),
      let E := Module.End k S
      let prod := fun {m : ℕ} {W : Type} [AddCommGroup W] [Module k W]
        (u : Fin m → Module.End k W) => (List.ofFn u).prod
      let ker := fun {m : ℕ} {W : Type} [AddCommGroup W] [Module k W]
        (u : Fin m → Module.End k W) => ⨅ i, LinearMap.ker (u i)
      let adj := fun f : E => ∀ x y, B (f x) y = B x (f y)
      let zeroPair := fun f g : E => f*g + g*f = 0
      Module.finrank k S = 2^n →
      (∀ x, (∀ y, B x y = 0) → x = 0) →
      (∀ i, adj (a i) ∧ adj (b i)) →
      (∀ i j, zeroPair (a i) (a j) ∧ zeroPair (b i) (b j) ∧
        a i * b j + b j * a i = if i = j then 1 else 0) →
      Module.finrank k ↥(ker a) = 1 ∧
      (∀ v ∈ ker a, v ≠ 0 → B v (prod b v) ≠ 0)) := by
  classical
  intro k S _ _ _ _ _ n a b B E prod ker adj zeroPair hdim hB hadj hp
  have aa (i j : Fin n) (x : S) : a i (a j x) = -a j (a i x) :=
    eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (hp i j).1 x)
  have sq (i : Fin n) (x : S) : a i (a i x) = 0 := by
    have h : (2:k) • a i (a i x) = 0 := by
      rw [two_smul]
      exact LinearMap.congr_fun (hp i i).1 x
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have ab (i j : Fin n) (hne : i ≠ j) (x : S) : a i (b j x) = -b j (a i x) := by
    have h := (hp i j).2.2
    rw [ite_eq_right hne] at h
    exact eq_neg_of_add_eq_zero_left (LinearMap.congr_fun h x)
  have one (i : Fin n) (x : S) : a i (b i x) + b i (a i x) = x := by
    have h := (hp i i).2.2
    rw [ite_eq_left rfl] at h
    exact LinearMap.congr_fun h x
  let K (l : List (Fin n)) : Submodule k S := ⨅ i ∈ l, LinearMap.ker (a i)
  have mem (l : List (Fin n)) (x : S) : x ∈ K l ↔ ∀ i ∈ l, a i x = 0 := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
  have cons (i : Fin n) (l : List (Fin n)) (x : S) :
      x ∈ K (i::l) ↔ a i x = 0 ∧ x ∈ K l := by
    simp [mem]
  have half (i : Fin n) (l : List (Fin n)) (hi : i ∉ l) :
      2 * Module.finrank k (K (i::l)) = Module.finrank k (K l) := by
    let f := (a i).domRestrict (K l)
    have hle : K (i::l) ≤ K l := fun x hx => ((cons _ _ _).mp hx).2
    have hk : LinearMap.ker f = (K (i::l)).comap (K l).subtype := by
      ext x
      change a i x.val = 0 ↔ x.val ∈ K (i::l)
      rw [cons, and_iff_left x.property]
    have hr : LinearMap.range f = K (i::l) := by
      ext x
      rw [cons]
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨sq i y.val, (mem _ _).mpr ?_⟩
        intro j hj
        change a j (a i y.val) = 0
        rw [aa, (mem l _).mp y.property j hj, map_zero, neg_zero]
      · rintro ⟨hx, hxl⟩
        have hb : b i x ∈ K l := by
          apply (mem _ _).mpr
          intro j hj
          have hne : j ≠ i := by rintro rfl; exact hi hj
          rw [ab j i hne, (mem _ _).mp hxl j hj, map_zero, neg_zero]
        refine ⟨⟨b i x, hb⟩, ?_⟩
        change a i (b i x) = x
        simpa only [hx, map_zero, add_zero] using one i x
    have h := f.finrank_range_add_finrank_ker
    rw [hr, hk, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, ← two_mul] at h
    exact h
  have rank (l : List (Fin n)) (hl : l.Nodup) :
      2 ^ l.length * Module.finrank k (K l) = Module.finrank k S := by
    induction l with
    | nil =>
      have he : K [] = ⊤ := by ext x; simp [mem]
      rw [he, finrank_top]
      simp
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      rw [List.length_cons, pow_succ, mul_assoc, half i l hi, ih hl]
  have hK : K (List.finRange n) = ker a := by
    ext x
    simp only [mem, List.mem_finRange, forall_const, ker, Submodule.mem_iInf, LinearMap.mem_ker]
  have hdim' : Module.finrank k (ker a) = 1 := by
    have h := rank _ (List.nodup_finRange n)
    rw [List.length_finRange, hK, hdim] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) n) (h.trans (mul_one _).symm)
  refine ⟨hdim', ?_⟩
  intro v hv hn
  have get (l : List (Fin n)) (hl : l.Nodup) (L : S →ₗ[k] k)
      (hL : ∀ i ∈ l, ∀ y, L (a i y) = 0)
      (x : S) (hx : L x ≠ 0) (hk : ∀ j, j ∉ l → a j x = 0) :
      ∃ y ∈ ker a, L ((l.map b).prod y) ≠ 0 := by
    induction l generalizing L x with
    | nil =>
      exact ⟨x, (Submodule.mem_iInf _).mpr (fun j => hk j (by simp)), hx⟩
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      have hL' : ∀ j ∈ l, ∀ y, (L.comp (b i)) (a j y) = 0 := by
        intro j hj y
        have hne : j ≠ i := by rintro rfl; exact hi hj
        have h := hL j (List.mem_cons_of_mem _ hj) (b i y)
        rw [ab j i hne, map_neg, neg_eq_zero] at h
        exact h
      have hx' : (L.comp (b i)) (a i x) ≠ 0 := by
        have h := congrArg L (one i x)
        rw [map_add, hL i (by simp), zero_add] at h
        exact h.trans_ne hx
      have hk' (j) (hj : j ∉ l) : a j (a i x) = 0 := by
        by_cases he : j = i
        · subst j
          exact sq i x
        · rw [aa j i, hk j (by simp [he, hj]), map_zero, neg_zero]
      obtain ⟨y, hy, hy'⟩ := ih hl _ hL' _ hx' hk'
      exact ⟨y, hy, hy'⟩
  have hex : ∃ x, B v x ≠ 0 := by
    by_contra! h
    exact hn (hB _ h)
  obtain ⟨x, hx⟩ := hex
  have hL (i) (_ : i ∈ List.finRange n) (y) : B v (a i y) = 0 := by
    have hvi : a i v = 0 := (Submodule.mem_iInf _).mp hv i
    rw [← (hadj i).1, hvi, map_zero]
    rfl
  obtain ⟨y, hy, hne⟩ := get _ (List.nodup_finRange n) (B v) hL x hx
    (fun j hj => (hj (List.mem_finRange _)).elim)
  have hv' : (⟨v, hv⟩ : ker a) ≠ 0 := fun h => hn (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv').mp hdim' ⟨y, hy⟩
  have hcy : c • v = y := congrArg Subtype.val hc
  intro h
  apply hne
  unfold prod at h
  rw [List.ofFn_eq_map] at h
  rw [← hcy, map_smul, map_smul, h, smul_zero]

private theorem shiftL {R : Type} [Ring R] (x : R) (L : List R)
    (hc : ∀ y ∈ L, x*y+y*x=0) :
    L.prod*x = if L.length % 2 = 0 then x*L.prod else -(x*L.prod) := by
  induction L with
  | nil => simp
  | cons y L ih =>
    have hy := eq_neg_of_add_eq_zero_left (hc y (by simp))
    rw [List.prod_cons, List.length_cons, mul_assoc, ih (fun z hz => hc z (by simp [hz]))]
    by_cases he : L.length % 2 = 0
    · rw [ite_eq_left he, ite_eq_right (by omega), ← mul_assoc, ← mul_assoc, hy, neg_mul, neg_neg]
    · rw [ite_eq_right he, ite_eq_left (by omega), mul_neg, ← mul_assoc, ← mul_assoc, hy, neg_mul]

private theorem revL {R : Type} [Ring R] (L : List R)
    (hc : ∀ x ∈ L, ∀ y ∈ L, x*y+y*x=0) :
    L.reverse.prod = if L.length % 4 < 2 then L.prod else -L.prod := by
  induction L with
  | nil => simp
  | cons y L ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons, List.length_cons,
      ih (fun x hx z hz => hc x (by simp [hx]) z (by simp [hz]))]
    have hs := shiftL y L (fun z hz => hc y (by simp) z (by simp [hz]))
    by_cases he : L.length % 4 < 2
    · rw [ite_eq_left he, hs]
      split <;> split <;> first | rfl | omega
    · rw [ite_eq_right he, neg_mul, hs]
      split <;> split <;> first | rfl | omega | rw [neg_neg]

private theorem revFour {R : Type} [Ring R] (h : ℕ) (c : Fin (4*h) → R)
    (hc : ∀ i j, c i*c j + c j*c i = 0) : (List.ofFn c).reverse.prod = (List.ofFn c).prod := by
  rw [revL]
  · rw [ite_eq_left (by rw [List.length_ofFn]; omega)]
  · intro x hx y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    exact hc i j

private theorem adjFour {k S : Type} [Field k] [AddCommGroup S] [Module k S]
    (B : S →ₗ[k] S →ₗ[k] k) (h : ℕ) (c : Fin (4*h) → Module.End k S)
    (ha : ∀ i x y, B (c i x) y = B x (c i y))
    (hc : ∀ i j, c i*c j + c j*c i = 0) (x y : S) :
    B ((List.ofFn c).prod x) y = B x ((List.ofFn c).prod y) := by
  have aux (L : List (Module.End k S)) (hl : ∀ f ∈ L, ∀ u v, B (f u) v = B u (f v)) (z : S) :
      B (L.prod x) z = B x (L.reverse.prod z) := by
    induction L generalizing z with
    | nil => rfl
    | cons f L ih =>
      rw [List.prod_cons, mul_apply_eq_comp, hl f (by simp), List.reverse_cons,
        List.prod_append, List.prod_singleton, mul_apply_eq_comp]
      exact ih (fun g hg => hl g (by simp [hg])) _
  have he := aux (List.ofFn c) (by
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact ha i) y
  rw [revFour h c hc] at he
  exact he

private theorem killFour {k S : Type} [Field k] [CharZero k] [AddCommGroup S] [Module k S]
    {m : ℕ} (c : Fin m → Module.End k S)
    (hc : ∀ i j, c i*c j + c j*c i = 0) (i : Fin m) (x : S) :
    c i ((List.ofFn c).prod x) = 0 := by
  rw [← mul_apply_eq_comp]
  suffices aux : c i * (List.ofFn c).prod = 0 by rw [aux]; rfl
  have hsq : c i*c i = 0 := by
    have hh : (2 : k) • (c i*c i) = 0 := by rw [two_smul]; exact hc i i
    exact (smul_eq_zero.mp hh).resolve_left two_ne_zero
  suffices aux : ∀ L : List (Fin m), i ∈ L → c i * (L.map c).prod = 0 by
    rw [List.ofFn_eq_map]
    exact aux _ (List.mem_finRange _)
  intro L hi
  induction L with
  | nil => contradiction
  | cons j L ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    rcases List.mem_cons.mp hi with he|he
    · subst j; rw [hsq,zero_mul]
    · rw [eq_neg_of_add_eq_zero_left (hc i j), neg_mul,mul_assoc,ih he,mul_zero,neg_zero]

private theorem cancelFour {k S : Type} [Field k] [AddCommGroup S] [Module k S]
    (h : ℕ) (c d : Fin (4*h) → Module.End k S)
    (hd : ∀ i j, d i*d j + d j*d i = 0)
    (he : ∀ i j, c i*d j + d j*c i = if i = j then 1 else 0)
    (x : S) (hx : ∀ i, d i x = 0) :
    (List.ofFn d).prod ((List.ofFn c).prod x) = x := by
  have aux (L : List (Fin (4*h))) (hl : L.Nodup) :
      (L.map d).reverse.prod ((L.map c).prod x) = x := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      obtain ⟨hi,hL⟩ := List.nodup_cons.mp hl
      have hz : d i ((L.map c).prod x) = 0 := by
        have hh := shiftL (d i) (L.map c) (by
          intro y hy
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
          rw [add_comm,he,ite_eq_right (by rintro rfl; contradiction)])
        have hh' := DFunLike.congr_fun hh x
        rw [mul_apply_eq_comp,hx,map_zero] at hh'
        split at hh'
        · exact hh'.symm
        · rw [LinearMap.neg_apply,eq_comm,neg_eq_zero] at hh'
          exact hh'
      have hmi := DFunLike.congr_fun (he i i) ((L.map c).prod x)
      rw [ite_eq_left rfl,LinearMap.add_apply,mul_apply_eq_comp,hz,map_zero,zero_add,
        mul_apply_eq_comp] at hmi
      rw [List.map_cons,List.map_cons,List.reverse_cons,List.prod_append,List.prod_singleton,
        List.prod_cons,mul_apply_eq_comp,mul_apply_eq_comp,hmi]
      exact ih hL
  rw [← revFour h d hd,List.ofFn_eq_map,List.ofFn_eq_map]
  exact aux _ (List.nodup_finRange _)

private theorem commFour {R : Type} [Ring R] (x : R) (h : ℕ) (c : Fin (4*h) → R)
    (hc : ∀ j, x*c j + c j*x = 0) : x*(List.ofFn c).prod = (List.ofFn c).prod*x := by
  have hh := shiftL x (List.ofFn c) (by
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact hc i)
  rw [ite_eq_left (by rw [List.length_ofFn]; omega)] at hh
  exact hh.symm

private theorem final_part : (by
  classical
  exact
    ∀ (k S : Type) [Field k] [CharZero k] [AddCommGroup S] [Module k S]
      [FiniteDimensional k S] (n : ℕ)
      (a b : Fin n → Module.End k S)
      (B : S →ₗ[k] S →ₗ[k] k),
      let E := Module.End k S
      let prod := fun {m : ℕ} {W : Type} [AddCommGroup W] [Module k W]
        (u : Fin m → Module.End k W) => (List.ofFn u).prod
      let ker := fun {m : ℕ} {W : Type} [AddCommGroup W] [Module k W]
        (u : Fin m → Module.End k W) => ⨅ i, LinearMap.ker (u i)
      let adj := fun f : E => ∀ x y, B (f x) y = B x (f y)
      let zeroPair := fun f g : E => f*g + g*f = 0
      Module.finrank k S = 2^n →
      (∀ x, (∀ y, B x y = 0) → x = 0) →
      (∀ i, adj (a i) ∧ adj (b i)) →
      (∀ i j, zeroPair (a i) (a j) ∧ zeroPair (b i) (b j) ∧
        a i * b j + b j * a i = if i = j then 1 else 0) →
      ∀ (h l : ℕ) (c d : Fin (4*h) → E)
        (T : Type) [AddCommGroup T] [Module k T] [FiniteDimensional k T]
        (ι : T →ₗ[k] S) (A D : Fin l → E)
        (u w : Fin l → Module.End k T)
        (C : T →ₗ[k] T →ₗ[k] k),
        (∀ i, adj (c i) ∧ adj (d i)) →
        (∀ i j, zeroPair (c i) (c j) ∧ zeroPair (d i) (d j) ∧
          c i * d j + d j * c i = if i = j then 1 else 0) →
        (∀ i j, zeroPair (A i) (c j) ∧ zeroPair (A i) (d j) ∧
          zeroPair (D i) (c j) ∧ zeroPair (D i) (d j)) →
        Function.Injective ι → LinearMap.range ι = ker d →
        (∀ i x, A i (ι x) = ι (u i x) ∧ D i (ι x) = ι (w i x)) →
        (∀ x y, C x y = B (ι x) (prod c (ι y))) →
        (∀ x ∈ ker u,
          prod c (ι x) ∈ ker A ⊓ ker c ∧ prod d (prod c (ι x)) = ι x ∧
          B (prod c (ι x)) (prod D (prod d (prod c (ι x)))) = C x (prod w x)) ∧
        (∀ y ∈ ker A ⊓ ker c, ∃! x : T, x ∈ ker u ∧ prod c (ι x) = y)) := by
  classical
  intro k S _ _ _ _ _ n a b B E prod ker adj zeroPair _ _ _ _
    h l c d T _ _ _ ι A D u w C hadj hcd hAD hi hr hu hC
  have cc (i j) : c i*c j + c j*c i = 0 := (hcd i j).1
  have dd (i j) : d i*d j + d j*d i = 0 := (hcd i j).2.1
  have cd (i j) : c i*d j + d j*c i = if i=j then 1 else 0 := (hcd i j).2.2
  have hdx (x : T) : ι x ∈ ker d := by rw [← hr]; exact ⟨x,rfl⟩
  have hcx (x : T) : prod d (prod c (ι x)) = ι x :=
    cancelFour h c d dd cd _ (fun i => ((Submodule.mem_iInf _).mp (hdx x) i))
  have hcy (y : S) (hy : y ∈ ker c) : prod c (prod d y) = y :=
    cancelFour h d c cc (by
      intro i j
      rw [add_comm,cd]
      simp [eq_comm]) _ (fun i => ((Submodule.mem_iInf _).mp hy i))
  have htrans (x : T) : prod D (ι x) = ι (prod w x) := by
    have aux (L : List (Fin l)) : (L.map D).prod (ι x) = ι ((L.map w).prod x) := by
      induction L with
      | nil => rfl
      | cons i L ih =>
        rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
          mul_apply_eq_comp,mul_apply_eq_comp,ih]
        exact (hu i _).2
    unfold prod
    rw [List.ofFn_eq_map,List.ofFn_eq_map]
    exact aux _
  constructor
  · intro x hx
    refine ⟨⟨?_,(Submodule.mem_iInf _).mpr (fun i => killFour (k := k) c cc i (ι x))⟩,hcx x,?_⟩
    · refine (Submodule.mem_iInf _).mpr fun i => ?_
      have hiu : u i x = 0 := (Submodule.mem_iInf _).mp hx i
      change A i ((List.ofFn c).prod (ι x)) = 0
      rw [← mul_apply_eq_comp, commFour (A i) h c (fun j => (hAD i j).1),mul_apply_eq_comp,
        (hu i x).1,hiu,map_zero,map_zero]
    · rw [hcx,htrans,hC]
      exact adjFour B h c (fun i => (hadj i).1) cc _ _
  · rintro y ⟨hay,hcy'⟩
    have hy : prod d y ∈ LinearMap.range ι := by
      rw [hr]
      exact (Submodule.mem_iInf _).mpr (fun i => killFour (k := k) d dd i y)
    obtain ⟨x,hx⟩ := hy
    refine ⟨x,⟨?_,by rw [hx]; exact hcy y hcy'⟩,?_⟩
    · refine (Submodule.mem_iInf _).mpr fun i => ?_
      apply LinearMap.mem_ker.mpr
      apply hi
      have hiA : A i y = 0 := (Submodule.mem_iInf _).mp hay i
      rw [← (hu i x).1,hx,map_zero]
      change A i ((List.ofFn d).prod y) = 0
      rw [← mul_apply_eq_comp,commFour (A i) h d (fun j => (hAD i j).2.1),mul_apply_eq_comp,
        hiA,map_zero]
    · rintro z ⟨_,hz⟩
      apply hi
      rw [hx,← hz,hcx]

section
variable {k S : Type} [Field k] [AddCommGroup S] [Module k S]

private theorem removeOne (v : S) (a : Module.End k S) (ha : a v = 0)
    {m : ℕ} (t : Fin (m+1) → Module.End k S) (p : Fin (m+1) → k)
    (hp : ∀ j, a * t j + t j * a = p j • (1 : Module.End k S)) :
    a ((List.ofFn t).prod v) = ∑ j : Fin (m+1),
      ((-1 : k)^j.val * p j) • (List.ofFn (fun i => t (j.succAbove i))).prod v := by
  have step (j) (x : S) : a (t j x) = p j • x - t j (a x) := by
    apply eq_sub_of_add_eq
    exact DFunLike.congr_fun (hp j) x

  induction m with
  | zero =>
    rw [Fin.sum_univ_succ]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_apply_eq_comp, one_apply_eq_self, step, ha, map_zero, sub_zero,
      Fin.sum_univ_zero,add_zero, Fin.val_zero, pow_zero, one_mul]
  | succ m ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, step,
      ih (fun i => t i.succ) (fun i => p i.succ) (fun i => hp i.succ) (fun i => step i.succ), map_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.zero_succAbove]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [List.ofFn_succ (f := fun i => t (j.succ.succAbove i)),
      List.prod_cons, mul_apply_eq_comp, map_smul]
    simp [Fin.succ_succAbove_succ, pow_succ]

private theorem contractDet (v : S) {n : ℕ}
    (a t : Fin n → Module.End k S) (P : Matrix (Fin n) (Fin n) k)
    (hv : ∀ i, a i v = 0)
    (hp : ∀ i j, a i * t j + t j * a i = P i j • (1 : Module.End k S)) :
    (List.ofFn a).reverse.prod ((List.ofFn t).prod v) = P.det • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ (f := a), List.reverse_cons, List.prod_append, List.prod_singleton,
      mul_apply_eq_comp,removeOne v (a 0) (hv 0) t (P 0) (hp 0),
      map_sum, Matrix.det_succ_row_zero, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, ih (fun i => a i.succ) (fun i => t (j.succAbove i))
      (P.submatrix Fin.succ j.succAbove) (fun i => hv i.succ)
      (fun i r => hp i.succ (j.succAbove r)), ← mul_smul]

private theorem adjList (B : S →ₗ[k] S →ₗ[k] k)
    (l : List (Module.End k S))
    (h : ∀ f ∈ l, ∀ x y, B (f x) y = B x (f y)) (x y : S) :
    B (l.prod x) y = B x (l.reverse.prod y) := by
  induction l generalizing y with
  | nil => simp
  | cons c l ih =>
    rw [List.prod_cons, mul_apply_eq_comp, h c (by simp),
      ih (fun f hf => h f (List.mem_cons_of_mem _ hf)),List.reverse_cons,
      List.prod_append,List.prod_singleton,mul_apply_eq_comp]

private theorem revList {n : ℕ} (f : Fin n → Module.End k S) :
    (List.ofFn (fun i : Fin n => f i.rev)).reverse = List.ofFn f := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev,List.length_ofFn]
  simp only [List.length_ofFn] at hj
  omega

end

theorem Conjectures.LanglandsBridges.V214Part4AdjointDeterminantSquareRoot : (by
  classical
  exact
    ∀ (k S : Type) [Field k] [CharZero k] [AddCommGroup S] [Module k S]
      [FiniteDimensional k S] (n : ℕ)
      (a b : Fin n → Module.End k S)
      (B : S →ₗ[k] S →ₗ[k] k),
      let E := Module.End k S
      let prod := fun {m : ℕ} {W : Type} [AddCommGroup W] [Module k W]
        (u : Fin m → Module.End k W) => (List.ofFn u).prod
      let ker := fun {m : ℕ} {W : Type} [AddCommGroup W] [Module k W]
        (u : Fin m → Module.End k W) => ⨅ i, LinearMap.ker (u i)
      let adj := fun f : E => ∀ x y, B (f x) y = B x (f y)
      let zeroPair := fun f g : E => f*g + g*f = 0
      Module.finrank k S = 2^n →
      (∀ x, (∀ y, B x y = 0) → x = 0) →
      (∀ i, adj (a i) ∧ adj (b i)) →
      (∀ i j, zeroPair (a i) (a j) ∧ zeroPair (b i) (b j) ∧
        a i * b j + b j * a i = if i = j then 1 else 0) →
      Module.finrank k ↥(ker a) = 1 ∧
      (∀ v ∈ ker a, v ≠ 0 → B v (prod b v) ≠ 0) ∧
      (∀ (v : S) (P Q : Matrix (Fin n) (Fin n) k),
        let t := fun i : Fin n => (∑ j, P j i • b j) + ∑ j, Q j i • a j
        v ∈ ker a → B v (prod t v) = P.det * B v (prod b v)) ∧
      ∀ (h l : ℕ) (c d : Fin (4*h) → E)
        (T : Type) [AddCommGroup T] [Module k T] [FiniteDimensional k T]
        (ι : T →ₗ[k] S) (A D : Fin l → E)
        (u w : Fin l → Module.End k T)
        (C : T →ₗ[k] T →ₗ[k] k),
        (∀ i, adj (c i) ∧ adj (d i)) →
        (∀ i j, zeroPair (c i) (c j) ∧ zeroPair (d i) (d j) ∧
          c i * d j + d j * c i = if i = j then 1 else 0) →
        (∀ i j, zeroPair (A i) (c j) ∧ zeroPair (A i) (d j) ∧
          zeroPair (D i) (c j) ∧ zeroPair (D i) (d j)) →
        Function.Injective ι → LinearMap.range ι = ker d →
        (∀ i x, A i (ι x) = ι (u i x) ∧ D i (ι x) = ι (w i x)) →
        (∀ x y, C x y = B (ι x) (prod c (ι y))) →
        (∀ x ∈ ker u,
          prod c (ι x) ∈ ker A ⊓ ker c ∧ prod d (prod c (ι x)) = ι x ∧
          B (prod c (ι x)) (prod D (prod d (prod c (ι x)))) = C x (prod w x)) ∧
        (∀ y ∈ ker A ⊓ ker c, ∃! x : T, x ∈ ker u ∧ prod c (ι x) = y)) := by
  classical
  intro k S _ _ _ _ _ n a b B E prod ker adj zeroPair hdim hB hadj hp
  obtain ⟨dim,ne⟩ := first_part k S n a b B hdim hB hadj hp
  refine ⟨dim, ne, ?_, final_part k S n a b B hdim hB hadj hp⟩
  intro v P Q t hv
  have h0 (i : Fin n) : a i v = 0 := (Submodule.mem_iInf _).mp hv i
  have hb (i j : Fin n) : a i * b j + b j * a i =
      (1 : Matrix (Fin n) (Fin n) k) i j • (1 : Module.End k S) := by
    rw [(hp i j).2.2,Matrix.one_apply]
    split <;> simp
  have hT (i j : Fin n) : a i * t j + t j * a i = P i j • (1 : Module.End k S) := by
    unfold t
    rw [mul_add,add_mul,add_add_add_comm]
    simp only [Finset.mul_sum, Finset.sum_mul,← Finset.sum_add_distrib,
      mul_smul_comm, smul_mul_assoc, ← smul_add]
    have aa (l : Fin n) : a i * a l + a l * a i = 0 := (hp i l).1
    simp [aa,hb,Matrix.one_apply]
  let w := (List.ofFn (fun i : Fin n => b i.rev)).prod v
  have hw : (List.ofFn a).prod w = v := by
    have h := contractDet v (fun i : Fin n => a i.rev) (fun i : Fin n => b i.rev)
      1 (fun i => h0 i.rev) (fun i j => by
        rw [hb]; simp only [Matrix.one_apply,Fin.rev_inj])
    rw [revList, Matrix.det_one, one_smul] at h
    exact h
  have pair (y : S) : B v y = B w ((List.ofFn a).reverse.prod y) := by
    have H := adjList B (List.ofFn a) (by
      intro f hf
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
      exact (hadj i).1) w y
    rwa [hw] at H
  change B v ((List.ofFn t).prod v) = P.det * B v ((List.ofFn b).prod v)
  rw [pair, pair ((List.ofFn b).prod v), contractDet v a t P h0 hT,
    contractDet v a b 1 h0 hb, Matrix.det_one,one_smul,map_smul,smul_eq_mul]
