import Mathlib

private theorem derange {E V : Type} [DecidableEq E] [DecidableEq V]
    (D : Finset E) (r c : E → V) (forbid : E → Finset V)
    (hf : ∀ e ∈ D, (forbid e).card ≤ 3)
    (hu : ∀ e ∈ D, ∀ d ∈ D, r e = r d → c e = c d → e = d) :
    ∃ A : Finset E, A ⊆ D ∧ (D \ A).card ≤ 3 * (D.image r).card ∧
      ∃ f : E → E, Set.InjOn f ↑A ∧ ∀ e ∈ A, f e ∈ D ∧ r (f e) = r e ∧ c (f e) ∉ forbid e := by
  classical
  let ok := fun A : Finset E => ∃ f : E → E, Set.InjOn f ↑A ∧
    ∀ e ∈ A, f e ∈ D ∧ r (f e) = r e ∧ c (f e) ∉ forbid e
  let fam := D.powerset.filter ok
  have h0 : ∅ ∈ fam := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), id, Set.injOn_id _, by simp⟩
  obtain ⟨A,hA,hm⟩ := fam.exists_max_image Finset.card ⟨∅,h0⟩
  obtain ⟨had,f,hi,hf'⟩ := Finset.mem_filter.mp hA
  have hsub := Finset.mem_powerset.mp had
  refine ⟨A,hsub,?_,f,hi,hf'⟩
  have blocked (x : E) (hx : x ∈ D \ A) (y : E) (hy : y ∈ D) (hxy : r y = r x)
      (hny : y ∉ A.image f) : c y ∈ forbid x := by
    by_contra hbad
    obtain ⟨hxd,hxa⟩ := Finset.mem_sdiff.mp hx
    have hnew : insert x A ∈ fam := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxd hsub),
        Function.update f x y, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.injOn_insert (show x ∉ (A : Set E) from hxa)]
        have he (z : E) (hz : z ∈ (A : Set E)) : Function.update f x y z = f z :=
          Function.update_of_ne (show z ≠ x from fun h => hxa (h ▸ hz)) _ _
        constructor
        · intro u hu v hv huv
          rw [he u hu, he v hv] at huv
          exact hi hu hv huv
        · rintro ⟨z,hz,heq⟩
          rw [he z hz, Function.update_self] at heq
          exact hny (Finset.mem_image.mpr ⟨z,hz,heq⟩)
      · intro z hz
        by_cases he : z = x
        · subst z
          rw [Function.update_self]
          exact ⟨hy,hxy,hbad⟩
        rw [Function.update_of_ne he]
        exact hf' _ (Finset.mem_of_mem_insert_of_ne hz he)
    have hlt := hm _ hnew
    rw [Finset.card_insert_of_notMem hxa] at hlt
    exact Nat.not_succ_le_self _ hlt
  have hrow (v : V) (hv : v ∈ (D \ A).image r) :
      ((D \ A).filter (fun x => r x = v)).card ≤ 3 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    let R := D.filter fun y => r y = r x
    let M := A.filter fun y => r y = r x
    have hr : M ⊆ R := Finset.filter_subset_filter _ hsub
    have him : M.image f ⊆ R := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hza,hzr⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(hf' z hza).1,(hf' z hza).2.1.trans hzr⟩
    have hcard : (R \ M.image f).card ≤ (forbid x).card := by
      refine Finset.card_le_card_of_injOn c ?_ ?_
      · intro y hy
        obtain ⟨hyr,hny⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨hyd,hyx⟩ := Finset.mem_filter.mp hyr
        apply blocked x hx y hyd hyx
        intro h
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
        exact hny (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
          ⟨hz, (hf' z hz).2.1.symm.trans hyx⟩, rfl⟩)
      · intro y hy z hz h
        obtain ⟨hyd,hyx⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1
        obtain ⟨hzd,hzx⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1
        exact hu _ hyd _ hzd (hyx.trans hzx.symm) h
    have he : ((D \ A).filter fun y => r y = r x) = R \ M := by
      ext y
      simp only [R, M, Finset.mem_filter, Finset.mem_sdiff]
      grind
    rw [he, Finset.card_sdiff_of_subset hr]
    rw [Finset.card_sdiff_of_subset him] at hcard
    exact (Nat.sub_le_sub_left Finset.card_image_le _).trans
      (hcard.trans (hf x (Finset.mem_sdiff.mp hx).1))
  have ht := Finset.sum_le_sum hrow
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] at ht
  rw [Finset.card_eq_sum_card_image r (D \ A)]
  exact ht.trans (Nat.mul_le_mul_left _ (Finset.card_le_card
    (Finset.image_mono r Finset.sdiff_subset)))

private theorem joint {n a b p q a' b' : ℕ}
    (h : a*p+b*q=n) (h' : a'*p+b'*q=n) (hne : p ≠ q) (hp : p.Prime) (hq : q.Prime)
    (hp2 : n < p^2) (hq2 : n < q^2) : a = a' ∧ b = b' := by
  have hprod : n < q * p := by
    rcases le_total p q with hle | hle
    · rw [pow_two] at hp2
      exact hp2.trans_le (Nat.mul_le_mul_right p hle)
    · rw [pow_two] at hq2
      exact hq2.trans_le (Nat.mul_le_mul_left q hle)
  have bound (u v : ℕ) (hu : u*p+v*q=n) : u < q :=
    Nat.lt_of_mul_lt_mul_right (((Nat.le_add_right _ _).trans_eq hu).trans_lt hprod)
  have modn (u v : ℕ) (hu : u*p+v*q=n) : Nat.ModEq q (u*p) n := by
    unfold Nat.ModEq
    rw [← hu, Nat.add_mul_mod_self_right]
  have hm := (modn a b h).trans (modn a' b' h').symm
  have hc : Nat.gcd q p = 1 := (Nat.coprime_primes hq hp).mpr (Ne.symm hne)
  have ha := (hm.cancel_right_of_coprime hc).eq_of_lt_of_lt (bound _ _ h) (bound _ _ h')
  subst a'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq.pos (Nat.add_left_cancel (h.trans h'.symm))⟩

private theorem innerLink : (open scoped Classical in
∀ n : ℕ, 4 ≤ n → Even n →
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
let walk12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 ∀ i : Fin 12, allowed (r i) ∧
  (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
  (if i.val % 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
  (if i.val % 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))
let ring12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => walk12 r ∧
 Function.Injective (fun j : Fin 6 => sr (r ⟨2*j.val, by omega⟩)) ∧
 Function.Injective (fun j : Fin 6 => sc (r ⟨2*j.val, by omega⟩))
let edges12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image r
let pack12 := fun R : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 (∀ r ∈ R, ring12 r) ∧ ∀ r ∈ R, ∀ t ∈ R, r ≠ t → Disjoint (edges12 r) (edges12 t)
let links := fun H : (Finset ((ℕ × ℕ) × (ℕ × ℕ))) => H.filter fun e => c e.1.1 = -1 ∧ c e.1.2 = -1
let body := fun H : (Finset ((ℕ × ℕ) × (ℕ × ℕ))) => H \ links H
let dr := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (x : (ℕ × Finset ℕ)) => (A.filter fun e => sr e = x).card
∀ r, ring12 r → (links (edges12 r)).card ≤ 3 ∧
  ∀ i, sig (r i).1.2 = {1} → sc (r i) ∈ (links (edges12 r)).image sc) := by
  classical
  intro n _ _ L m J E c sig sr sc pos neg allowed walk12 ring12 edges12 pack12 links body dr r hr
  have hlink (i : Fin 12) :
      (c (r i).1.1 = -1 ∧ c (r i).1.2 = -1) ↔ i.val % 4 = 2 := by
    obtain ⟨_, h1, h2, _⟩ := hr.1 i
    have hne : (1 : ℝ) ≠ -1 := by norm_num
    split_ifs at h1 h2 <;> rw [h1.1, h2.1] <;> simp only [hne,
      false_and, and_false, and_self, true_iff, false_iff] <;> omega
  constructor
  · let K := Finset.univ.filter fun i : Fin 12 => i.val % 4 = 2
    have hk : K.card = 3 := by decide
    have hsub : links (edges12 r) ⊆ K.image r := by
      intro e he
      obtain ⟨h, hn⟩ := Finset.mem_filter.mp he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlink i).mp hn⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hk.le)
  · intro i hi
    have hmod : ¬ i.val % 4 < 2 := by
      intro h
      have hp := (hr.1 i).2.2.1
      rw [ite_eq_left h] at hp
      obtain ⟨u, v, hu, _, _, he⟩ := hp.2
      have hm : u ∈ sig (r i).1.2 := by rw [he]; simp
      rw [hi, Finset.mem_singleton] at hm
      exact hu.ne_one hm
    have prev : ∀ a : Fin 12, ¬ a.val % 4 < 2 →
        ∃ j : Fin 12, j.val % 4 = 2 ∧ (j = a ∨ (j.val % 2 = 0 ∧ j + 1 = a)) := by decide
    obtain ⟨j, hj, ha⟩ := prev i hmod
    refine Finset.mem_image.mpr ⟨r j, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, (hlink j).mpr hj⟩, ?_⟩
    rcases ha with rfl | ⟨he, rfl⟩
    · rfl
    · have hs := (hr.1 j).2.2.2
      rwa [ite_eq_left he] at hs

private theorem colors {X V : Type} [DecidableEq V] (F : Finset X)
    (S : X → Finset V) (c : X → V → Bool) (hs : ∀ x ∈ F, (S x).card ≤ 6) :
    ∃ G : Finset X, G ⊆ F ∧ F.card ≤ 2^6 * G.card ∧ ∃ b : V → Bool, ∀ x ∈ G,
      (∀ v ∈ S x, b v = c x v) := by
  classical
  let U := F.biUnion S
  let b := fun (T : Finset V) v => decide (v ∈ T)
  let good := fun x T => (∀ v ∈ S x, b T v = c x v)
  have hcount (x : X) (hx : x ∈ F) :
      U.powerset.card ≤ 2^6 * (U.powerset.filter (good x)).card := by
    have hsub : S x ⊆ U := Finset.subset_biUnion_of_mem S hx
    let C := fun d : V → Bool => U.powerset.filter fun T => ∀ v ∈ S x, b T v = d v
    have hC (d : V → Bool) : 2^(U \ S x).card ≤ (C d).card := by
      rw [← Finset.card_powerset]
      let D := (S x).filter fun v => d v
      refine Finset.card_le_card_of_injOn (fun T => T ∪ D) ?_ ?_
      · intro T hT
        have ht := Finset.mem_powerset.mp hT
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset (ht.trans Finset.sdiff_subset)
            ((Finset.filter_subset _ _).trans hsub)), ?_⟩
        intro v hv
        have ht' : v ∉ T := fun h => (Finset.mem_sdiff.mp (ht h)).2 hv
        cases hd : d v <;> simp [b, D, ht', hv, hd]
      · intro T hT W hW he
        have ht := Finset.mem_powerset.mp hT
        have hw := Finset.mem_powerset.mp hW
        ext v
        by_cases hv : v ∈ S x
        · have hvT : v ∉ T := fun h => (Finset.mem_sdiff.mp (ht h)).2 hv
          have hvW : v ∉ W := fun h => (Finset.mem_sdiff.mp (hw h)).2 hv
          simp [hvT, hvW]
        · have h := congrArg (fun Y : Finset V => v ∈ Y) he
          simpa [D, hv] using h
    have hle : 2^(U \ S x).card ≤ (U.powerset.filter (good x)).card := hC (c x)
    refine le_trans ?_ (Nat.mul_le_mul_left _ hle)
    rw [Finset.card_powerset, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by
      have := hs x hx
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega)
  let G := fun T => F.filter fun x => good x T
  have hsum : (∑ T ∈ U.powerset, (G T).card) =
      ∑ x ∈ F, (U.powerset.filter (good x)).card := by
    unfold G
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hex : ∃ T ∈ U.powerset, F.card ≤ 2^6 * (G T).card := by
    by_contra! h
    have hne : U.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne h
    have hle := Finset.sum_le_sum hcount
    rw [← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hlt
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm, ← Finset.mul_sum] at hle
    exact (not_lt_of_ge hle) hlt
  obtain ⟨T,_,hT⟩ := hex
  exact ⟨G T, Finset.filter_subset _ _, hT, b T, fun x hx => (Finset.mem_filter.mp hx).2⟩

set_option maxHeartbeats 1100000 in
theorem Conjectures.TriangleLogSaving.El05 : (open scoped Classical in
∀ n : ℕ, 4 ≤ n → Even n →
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
let walk12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 ∀ i : Fin 12, allowed (r i) ∧
  (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
  (if i.val % 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
  (if i.val % 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))
let ring12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => walk12 r ∧
 Function.Injective (fun j : Fin 6 => sr (r ⟨2*j.val, by omega⟩)) ∧
 Function.Injective (fun j : Fin 6 => sc (r ⟨2*j.val, by omega⟩))
let edges12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image r
let pack12 := fun R : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 (∀ r ∈ R, ring12 r) ∧ ∀ r ∈ R, ∀ t ∈ R, r ≠ t → Disjoint (edges12 r) (edges12 t)
let links := fun H : (Finset ((ℕ × ℕ) × (ℕ × ℕ))) => H.filter fun e => c e.1.1 = -1 ∧ c e.1.2 = -1
let body := fun H : (Finset ((ℕ × ℕ) × (ℕ × ℕ))) => H \ links H
let dr := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (x : (ℕ × Finset ℕ)) => (A.filter fun e => sr e = x).card
∀ R, pack12 R →
 let D := links (R.biUnion edges12)
 ∃ P, P ⊆ R ∧ ∃ B, B ⊆ D ∧
  R.card ≤ 64 * P.card + 3 * (D.image sr).card ∧
  (∀ x, dr B x = dr (links (P.biUnion edges12)) x) ∧
  Disjoint (B.image sc) ((body (P.biUnion edges12)).image sc)) := by
  classical
  intro n hn heven L m J E c sig sr sc pos neg allowed walk12 ring12 edges12 pack12 links body dr R hR D
  let T := (ℕ × ℕ) × (ℕ × ℕ)
  let W := Fin 12 → T
  let I := fun r : W => links (edges12 r)
  have mem (P : Finset W) (e : T) :
      e ∈ links (P.biUnion edges12) ↔ ∃ r ∈ P, e ∈ I r := by
    simp only [links, I, Finset.mem_filter, Finset.mem_biUnion]
    grind
  have hex (e : T) : ∃ r : W, e ∈ D → r ∈ R ∧ e ∈ I r := by
    by_cases h : e ∈ D
    · obtain ⟨r,hr,hi⟩ := (mem R e).mp h
      exact ⟨r,fun _ => ⟨hr,hi⟩⟩
    exact ⟨default,fun he => (h he).elim⟩
  choose owner ho using hex
  have own (r : W) (hr : r ∈ R) (e : T) (hi : e ∈ I r) : owner e = r := by
    have h := ho e ((mem R e).mpr ⟨r,hr,hi⟩)
    by_contra hne
    exact Finset.disjoint_left.mp (hR.2 _ h.1 r hr hne)
      (Finset.mem_filter.mp h.2).1 (Finset.mem_filter.mp hi).1
  have edge (e : T) (hd : e ∈ D) : e ∈ E ∧ sig e.1.2 = {1} := by
    obtain ⟨r,hr,hi⟩ := (mem R e).mp hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).1
    have h := ((hR.1 r hr).1 i).1
    refine ⟨h.1,?_⟩
    rcases h.2.2.2.2 with hp|hm
    · linarith [hp.1,(Finset.mem_filter.mp hi).2.2]
    exact hm.2
  have unique (e : T) (he : e ∈ D) (d : T) (hd : d ∈ D) (h : sr e = sr d)
      (k : sc e = sc d) : e = d := by
    have h1 := (Finset.mem_filter.mp (edge e he).1).2
    have h2 := (Finset.mem_filter.mp (edge d hd).1).2
    have hp : e.2.1 = d.2.1 := congrArg (fun x : ℕ × Finset ℕ => x.1) h
    have hq : e.2.2 = d.2.2 := congrArg (fun x : ℕ × Finset ℕ => x.1) k
    have heq : d.1.1 * e.2.1 + d.1.2 * e.2.2 = n := by rw [hp,hq]; exact h2.1
    obtain ⟨ha,hb⟩ := joint h1.1 heq h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1
    exact Prod.ext (Prod.ext ha hb) (Prod.ext hp hq)
  have hi (r) (hr : r ∈ R) : (I r).card ≤ 3 := (innerLink n hn heven r (hR.1 r hr)).1
  let C := fun r => (I r).image sc
  obtain ⟨A,ha,hloss,f,hf,hf'⟩ := derange D sr sc (fun e => C (owner e))
    (fun e he => Finset.card_image_le.trans (hi _ (ho e he).1)) unique
  let Q := R.filter (fun r => I r ⊆ A)
  have hq : Q ⊆ R := Finset.filter_subset _ _
  have hbound : R.card ≤ Q.card + 3 * (D.image sr).card := by
    have hsub : R \ Q ⊆ (D \ A).image owner := by
      intro r hr
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hr
      have h3 : ¬ I r ⊆ A := fun h => h2 (Finset.mem_filter.mpr ⟨h1,h⟩)
      obtain ⟨e,hi',hne⟩ := Finset.not_subset.mp h3
      exact Finset.mem_image.mpr ⟨e,Finset.mem_sdiff.mpr ⟨(mem R e).mpr ⟨r,h1,hi'⟩,hne⟩,
        own r h1 e hi'⟩
    have h := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hloss)
    have := Finset.card_sdiff_add_card_eq_card hq
    omega
  let U := fun r => (I r).image (fun e => sc (f e))
  have hsize (r) (hr : r ∈ Q) : (C r ∪ U r).card ≤ 6 := by
    have t := hi r (hq hr)
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans t) (Finset.card_image_le.trans t))
  obtain ⟨P,hp,hc,b,hb⟩ := colors Q (fun r => C r ∪ U r) (fun r v => decide (v ∈ C r)) hsize
  let Z := links (P.biUnion edges12)
  have hz : Z ⊆ A := by
    intro e he
    obtain ⟨r,hr,hi'⟩ := (mem P e).mp he
    exact (Finset.mem_filter.mp (hp hr)).2 hi'
  refine ⟨P,hp.trans hq,Z.image f,?_,hbound.trans (Nat.add_le_add_right hc _),?_,?_⟩
  · intro d hd
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
    exact (hf' e (hz he)).1
  · intro x
    have eq : (Z.image f).filter (fun e => sr e = x) = (Z.filter (fun e => sr e = x)).image f := by
      ext d
      constructor
      · intro h
        obtain ⟨hd,hx⟩ := Finset.mem_filter.mp h
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
        exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,(hf' e (hz he)).2.1.symm.trans hx⟩,rfl⟩
      intro h
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hz',hx⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz',(hf' e (hz hz')).2.1.trans hx⟩
    unfold dr
    rw [eq,Finset.card_image_of_injOn]
    exact hf.mono (fun _ h => hz (Finset.mem_filter.mp h).1)
  · refine Finset.disjoint_left.mpr ?_
    intro y h1 h2
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨r,hr,hi'⟩ := (mem P e).mp he
    have hf0 := hf' e (hz he)
    have hn' : sc (f e) ∉ C r := by rw [← own r (hq (hp hr)) e hi']; exact hf0.2.2
    have h0 := hb r hr (sc (f e)) (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun z => sc (f z)) hi'))
    simp only [hn',decide_false] at h0
    obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp h2
    obtain ⟨s,hs,hd'⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hd).1
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd'
    have hs' : sig (s i).1.2 = {1} :=
      (congrArg Prod.snd eq).trans (edge (f e) hf0.1).2
    have hy : sc (f e) ∈ C s := eq ▸ (innerLink n hn heven s (hR.1 s (hq (hp hs)))).2 i hs'
    have h1 := hb s hs _ (Finset.mem_union_left _ hy)
    simp [hy,h0] at h1
