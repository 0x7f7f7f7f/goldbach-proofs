import Mathlib

private theorem fourQuarter {D : Type} [DecidableEq D] (A B : Finset D) (x y : D → ℝ)
    (hd : Disjoint A B) (hab : ∀ e ∈ A ∪ B, |x e| = 1 ∧ |y e| = 1)
    (h1 : ∀ e ∈ A, x e * y e = 1) (h2 : ∀ e ∈ B, x e * y e = -1)
    (hx : ∀ s, (A.filter fun e => x e = s).card = (B.filter fun e => x e = s).card)
    (hy : ∀ t, (A.filter fun e => y e = t).card = (B.filter fun e => y e = t).card) :
    ∀ s t : ℝ, |s| = 1 → |t| = 1 →
      4 * ((A ∪ B).filter fun e => x e = s ∧ y e = t).card = (A ∪ B).card := by
  intro s t hs ht
  have hn : s ≠ -s := by
    intro h
    have : s = 0 := by linarith
    simp [this] at hs
  have sign (e : D) (h : e ∈ A ∪ B) : x e = s ∨ x e = -s :=
    abs_eq_abs.mp ((hab e h).1.trans hs.symm)
  have sq (e : D) (h : e ∈ A ∪ B) : x e * x e = 1 := by
    simpa using abs_eq_iff_mul_self_eq.mp ((hab e h).1.trans abs_one.symm)
  have ha (e : D) (h : e ∈ A) : y e = x e := by
    have hh := sq e (Finset.mem_union_left _ h)
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hh) ((h1 e h).trans hh.symm)
  have hb (e : D) (h : e ∈ B) : y e = -x e := by
    have hh := sq e (Finset.mem_union_right _ h)
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hh)
    rw [h2 e h, mul_neg, hh]
  have count (C : Finset D) (hc : C ⊆ A ∪ B) :
      (C.filter fun e => x e = s).card + (C.filter fun e => x e = -s).card = C.card := by
    have h : (C.filter fun e => x e = -s) = C.filter fun e => ¬ x e = s := by
      apply Finset.filter_congr
      intro e he
      rcases sign e (hc he) with h | h
      · simp [h, hn]
      · simp [h, Ne.symm hn]
    rw [h, Finset.card_filter_add_card_filter_not]
  have hca := count A Finset.subset_union_left
  have hcb := count B Finset.subset_union_right
  have hc := hy s
  have ha' : (A.filter fun e => y e = s) = A.filter fun e => x e = s := by
    apply Finset.filter_congr
    intro e he
    rw [ha e he]
  have hb' : (B.filter fun e => y e = s) = B.filter fun e => x e = -s := by
    apply Finset.filter_congr
    intro e he
    rw [hb e he, neg_eq_iff_eq_neg]
  rw [ha', hb'] at hc
  have hxs := hx s
  have hxn := hx (-s)
  rw [Finset.card_union_of_disjoint hd]
  rcases abs_eq_abs.mp (ht.trans hs.symm) with rfl | rfl
  · have eq : ((A ∪ B).filter fun e => x e = t ∧ y e = t) = A.filter fun e => x e = t := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, h1, h2⟩
        · exact ⟨h, h1⟩
        · exact (hn (h2.symm.trans ((hb e h).trans (congrArg Neg.neg h1)))).elim
      · rintro ⟨h, he⟩
        exact ⟨Or.inl h, he, (ha e h).trans he⟩
    rw [eq]
    omega
  · have eq : ((A ∪ B).filter fun e => x e = s ∧ y e = -s) = B.filter fun e => x e = s := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, h1, h2⟩
        · exact (hn (((ha e h).trans h1).symm.trans h2)).elim
        · exact ⟨h, h1⟩
      · rintro ⟨h, he⟩
        exact ⟨Or.inr h, he, (hb e h).trans (congrArg Neg.neg he)⟩
    rw [eq]
    omega

private theorem gcdSig (n a b p q : ℕ) (hn : 4 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he : a*p + b*q = n) (hp : p.Prime) (hq : q.Prime) (h1 : n < p^2) (h2 : n < q^2) :
    let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
    let K := fun x : ℕ => (sig x).lcm id
    let g := fun x : ℕ => Nat.gcd n (K x)
    g a = g b ∧ g a = Nat.gcd (K a) (K b) := by
  intro sig K g
  have hn0 : 0 < n := by omega
  have hk (x : ℕ) : K x ∣ x := Finset.lcm_dvd fun d hd => (Finset.mem_filter.mp hd).2.2
  have cross (x y u v : ℕ) (hx : 1 ≤ x) (heq : x*u + y*v = n)
      (hv : v.Prime) (hv2 : n < v^2) : g x ∣ K y := by
    have short (d : ℕ) (hd : d ∈ sig x) : Nat.gcd n d ∣ K y := by
      obtain ⟨hi,hpow,hdx⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd0,hdn⟩ := Finset.mem_Icc.mp hi
      have hgd := Nat.gcd_dvd_right n d
      have hle := Nat.le_of_dvd hd0 hgd
      have hg := Nat.gcd_pos_of_pos_left d hn0
      have hdv : d < v := by
        by_contra! h
        exact (not_le_of_gt hv2) ((Nat.pow_le_pow_left h 2).trans
          ((Nat.pow_le_pow_right hd0 (show 2 ≤ 16 by decide)).trans hpow))
      have hcop : (Nat.gcd n d).Coprime v := by
        apply Nat.Coprime.symm
        apply hv.coprime_iff_not_dvd.mpr
        exact fun h => (not_le_of_gt hdv) ((Nat.le_of_dvd hg h).trans hle)
      have hdiv : Nat.gcd n d ∣ y*v := by
        have h : Nat.gcd n d ∣ x*u + y*v := heq.symm ▸ Nat.gcd_dvd_left n d
        exact (Nat.dvd_add_right ((hgd.trans hdx).mul_right u)).mp h
      have hmem : Nat.gcd n d ∈ sig y := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hg, hle.trans hdn⟩,
        (Nat.pow_le_pow_left hle 16).trans hpow, hcop.dvd_of_dvd_mul_right hdiv⟩
      exact Finset.dvd_lcm (f := id) hmem
    obtain ⟨t,ht⟩ := Nat.dvd_lcm_left n (K x)
    have hgt : g x * t = K x := by
      apply Nat.eq_of_mul_eq_mul_left hn0
      rw [mul_left_comm, ← ht]
      exact Nat.gcd_mul_lcm n (K x)
    have ht0 : 0 < t := by
      by_contra! h
      have hx0 := hk x
      rw [← hgt, show t = 0 by omega, mul_zero, zero_dvd_iff] at hx0
      omega
    apply Nat.dvd_of_mul_dvd_mul_right ht0
    rw [hgt]
    apply Finset.lcm_dvd
    intro d hd
    change d ∣ K y * t
    have hdl : Nat.lcm n d ∣ Nat.lcm n (K x) := Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
      ((show d ∣ K x from Finset.dvd_lcm (f := id) hd).trans (Nat.dvd_lcm_right _ _))
    apply Nat.dvd_of_mul_dvd_mul_left hn0
    rw [mul_left_comm n (K y) t, ← ht, ← Nat.gcd_mul_lcm n d]
    exact mul_dvd_mul (short d hd) hdl
  have hab := cross a b p q ha he hq h2
  have hba := cross b a q p hb ((Nat.add_comm _ _).trans he) hp h1
  have hdiv : Nat.gcd (K a) (K b) ∣ n := by
    rw [← he]
    exact Nat.dvd_add (((Nat.gcd_dvd_left _ _).trans (hk a)).mul_right p)
      (((Nat.gcd_dvd_right _ _).trans (hk b)).mul_right q)
  exact ⟨Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hab)
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hba),
    Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hab)
      (Nat.dvd_gcd hdiv (Nat.gcd_dvd_left _ _))⟩

private theorem degSum {E V : Type} [DecidableEq V] (F : Finset E) (r : E → V) (A : Finset V) :
    (∑ x ∈ A, (F.filter fun e => r e = x).card) = (F.filter fun e => r e ∈ A).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

private theorem eqFilter {D W : Type} [DecidableEq D] [DecidableEq W]
    (U V : Finset D) (f : D → W)
    (h : ∀ z, (U.filter fun e => f e = z).card = (V.filter fun e => f e = z).card)
    (P : D → Prop) [DecidablePred P] (R : W → Prop)
    (hp : ∀ e ∈ U ∪ V, P e ↔ R (f e)) : (U.filter P).card = (V.filter P).card := by
  classical
  let S := ((U ∪ V).image f).filter R
  have he (T : Finset D) (ht : T ⊆ U ∪ V) :
      (T.filter P).card = ∑ w ∈ S, (T.filter fun e => f e = w).card := by
    rw [degSum]
    congr 1
    refine Finset.filter_congr fun e he => ?_
    exact (hp e (ht he)).trans (by simp [S,Finset.mem_image_of_mem f (ht he)])
  rw [he U Finset.subset_union_left, he V Finset.subset_union_right]
  exact Finset.sum_congr rfl fun z _ => h z

set_option maxHeartbeats 1800000 in
theorem Conjectures.TriangleLogSaving.Ep01 : (open scoped Classical in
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
let w := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => c e.1.1 * c e.1.2
let row := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, c e.1.1)
let col := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, c e.1.2)
let bal := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 ∀ t : ℕ × ℝ, ((U.filter fun e => row e = t).card = (V.filter fun e => row e = t).card) ∧
  ((U.filter fun e => col e = t).card = (V.filter fun e => col e = t).card)
let pair := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧ bal U V ∧
 ∀ e ∈ U ∪ V, |c e.1.1| = 1 ∧ |c e.1.2| = 1
let flip := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 pair U V ∧ (∀ e ∈ U, w e = 1) ∧ (∀ e ∈ V, w e = -1)
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let full := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 ∀ t : ℕ × Finset ℕ, ((U.filter fun e => sr e = t).card = (V.filter fun e => sr e = t).card) ∧
  ((U.filter fun e => sc e = t).card = (V.filter fun e => sc e = t).card)
let odd := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) => ∀ e ∈ U ∪ V, Odd e.1.1 ∧ Odd e.1.2
let K := fun x : ℕ => (sig x).lcm id
let g := fun x : ℕ => Nat.gcd n (K x)
∀ U V, flip U V → odd U V → full U V →
 (∀ e ∈ U ∪ V, g e.1.1 = g e.1.2 ∧ g e.1.1 = Nat.gcd (K e.1.1) (K e.1.2)) ∧
 ∀ d : ℕ,
  let A := U.filter fun e => g e.1.1 = d
  let B := V.filter fun e => g e.1.1 = d
  flip A B ∧ odd A B ∧ full A B ∧
  ∀ s t : ℝ, |s| = 1 → |t| = 1 →
   4 * ((A ∪ B).filter fun e => c e.1.1 = s ∧ c e.1.2 = t).card = (A ∪ B).card) := by
  classical
  intro n hn _ L m J E c w row col bal pair flip sig sr sc full odd K g U V hflip ho hf
  obtain ⟨⟨hu,hv,hd,_,ha⟩,h1,h2⟩ := hflip
  have hE := Finset.union_subset hu hv
  have hg : ∀ e ∈ U ∪ V, g e.1.1 = g e.1.2 ∧ g e.1.1 = Nat.gcd (K e.1.1) (K e.1.2) := by
    intro e he
    obtain ⟨hm,heq,_,hp,hq,hp2,hq2,_⟩ := Finset.mem_filter.mp (hE he)
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp (Finset.mem_product.mp hm).1
    exact gcdSig n _ _ _ _ hn (Finset.mem_Icc.mp hA).1 (Finset.mem_Icc.mp hB).1 heq hp hq hp2 hq2
  refine ⟨hg, ?_⟩
  intro d A B
  have hA : A ⊆ U := Finset.filter_subset _ _
  have hB : B ⊆ V := Finset.filter_subset _ _
  have hs := Finset.union_subset_union hA hB
  have hd' := Disjoint.mono hA hB hd
  have hfull : full A B := by
    intro t
    unfold A B
    simp only [Finset.filter_filter]
    constructor
    · exact eqFilter U V sr (fun z => (hf z).1) _
        (fun z => Nat.gcd n (z.2.lcm id) = d ∧ z = t) (fun _ _ => Iff.rfl)
    · apply eqFilter U V sc (fun z => (hf z).2) _
        (fun z => Nat.gcd n (z.2.lcm id) = d ∧ z = t)
      intro e he
      rw [(hg e he).1]
  let v := fun S : Finset ℕ => -(∑ t ∈ S, (ArithmeticFunction.moebius t : ℝ))
  have hc (a : ℕ) (h : a ∈ J) : c a = v (sig a) := by
    have hle := Finset.mem_Icc.mp h
    have he : (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n) = sig a := by
      ext i
      simp only [sig, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun h => ⟨⟨h.1.1,h.1.2.trans hle.2⟩, h.2.2,h.2.1⟩,
        fun h => ⟨⟨h.1.1,Nat.le_of_dvd hle.1 h.2.2⟩,h.2.2,h.2.1⟩⟩
    unfold c
    rw [he]
  have hm (e) (he : e ∈ A ∪ B) :
      c e.1.1 = v (sig e.1.1) ∧ c e.1.2 = v (sig e.1.2) := by
    obtain ⟨h,h'⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (hE (hs he))).1).1
    exact ⟨hc _ h,hc _ h'⟩
  have hbal : bal A B := by
    intro t
    constructor
    · apply eqFilter A B sr (fun z => (hfull z).1) _ (fun z => (z.1,v z.2) = t)
      intro e he
      unfold row sr
      rw [(hm e he).1]
    · apply eqFilter A B sc (fun z => (hfull z).2) _ (fun z => (z.1,v z.2) = t)
      intro e he
      unfold col sc
      rw [(hm e he).2]
  have hsign := fun e he => ha e (hs he)
  have hw1 := fun e he => h1 e (hA he)
  have hw2 := fun e he => h2 e (hB he)
  refine ⟨⟨⟨hA.trans hu,hB.trans hv,hd',hbal,hsign⟩,hw1,hw2⟩,
    fun e he => ho e (hs he), hfull, ?_⟩
  apply fourQuarter A B (fun e => c e.1.1) (fun e => c e.1.2) hd' hsign hw1 hw2
  · intro s
    exact eqFilter A B row (fun z => (hbal z).1) _ (fun z => z.2 = s) (fun _ _ => Iff.rfl)
  · intro t
    exact eqFilter A B col (fun z => (hbal z).2) _ (fun z => z.2 = t) (fun _ _ => Iff.rfl)
