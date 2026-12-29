import Mathlib

private theorem sigLarge (n a : ℕ) (_hn : 4 ≤ n) (ha : 1 ≤ a) (han : a ≤ n)
    (hc : -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
      (ArithmeticFunction.moebius d : ℝ)) = 1) :
    let s := (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ a
    let T := ((Finset.Icc 1 n).filter fun j => j^16 ≤ n).card
    T+1 ≤ s.lcm id ∧ s.lcm id ∣ a := by
  intro s T
  let L := s.lcm id
  have hd : L ∣ a := Finset.lcm_dvd fun d h => (Finset.mem_filter.mp h).2.2
  have hp : 0 < L := Nat.pos_of_dvd_of_pos hd ha
  refine ⟨?_, hd⟩
  have hbig : n < L^16 := by
    by_contra! hsmall
    have he : (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n) = L.divisors := by
      ext d
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        have hs : d ∈ s := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans han⟩, h4, h3⟩
        exact ⟨Finset.dvd_lcm (f := id) hs, hp.ne'⟩
      · rintro ⟨h1, _⟩
        have hd' := h1.trans hd
        exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hp, Nat.le_of_dvd ha hd'⟩, hd',
          (Nat.pow_le_pow_left (Nat.le_of_dvd hp h1) 16).trans hsmall⟩
    rw [he, ← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at hc
    split at hc <;> norm_num at hc
  have hsub : ((Finset.Icc 1 n).filter fun j => j^16 ≤ n) ⊆ Finset.Ico 1 L := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h1).1, ?_⟩
    by_contra! h
    exact hbig.not_ge ((Nat.pow_le_pow_left h 16).trans h2)
  have hT : T ≤ L - 1 := by simpa only [Nat.card_Ico] using Finset.card_le_card hsub
  change T + 1 ≤ L
  omega

private theorem colorSpacing (n A B T : ℕ) (_hn : 4 ≤ n) (ha : T+1 ≤ A) (hb : T+1 ≤ B)
    (S : Finset ℕ) (hs : ∀ x ∈ S, 1 ≤ x ∧ x < n ∧ A ∣ x ∧ B ∣ n-x)
    (hne : S.Nonempty) (hT : (T+1)^2 ≤ n*2) :
    (T+1)^2 * S.card ≤ 2*n*Nat.gcd A B := by
  let L := Nat.lcm A B
  have hL : 0 < L := Nat.lcm_pos (by omega) (by omega)
  have hmono (x : ℕ) (hx : x ∈ S) (y : ℕ) (hy : y ∈ S) (hxy : x < y) :
      x / L < y / L := by
    obtain ⟨_,hxn,hax,hbx⟩ := hs x hx
    obtain ⟨_,hyn,hay,hby⟩ := hs y hy
    have hd : L ∣ y - x := by
      apply Nat.lcm_dvd (Nat.dvd_sub hay hax)
      rw [show y-x = (n-x)-(n-y) by omega]
      exact Nat.dvd_sub hbx hby
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hd
    have h : (x + L) / L ≤ y / L := Nat.div_le_div_right (show x + L ≤ y by omega)
    rw [Nat.add_div_right _ hL] at h
    exact h
  have hcard : S.card ≤ n/L + 1 := by
    rw [← Finset.card_range (n / L + 1)]
    refine Finset.card_le_card_of_injOn (fun x => x / L) ?_ ?_
    · intro x hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs x hx).2.1.le))
    · intro x hx y hy he
      rcases lt_trichotomy x y with h|h|h
      · exact False.elim ((hmono x hx y hy h).ne he)
      · exact h
      · exact False.elim ((hmono y hy x hx h).ne he.symm)
  by_cases hd : n/L = 0
  · have he : S.card = 1 := by have := hne.card_pos; omega
    have hg : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left _ (by omega)
    rw [he, mul_one]
    exact hT.trans ((Nat.mul_comm n 2).le.trans (Nat.le_mul_of_pos_right _ hg))
  have hc : S.card ≤ 2 * (n / L) := by omega
  have he : (T+1)^2 ≤ Nat.gcd A B * L := by
    rw [pow_two, show L = Nat.lcm A B from rfl, Nat.gcd_mul_lcm]
    exact Nat.mul_le_mul ha hb
  calc
    _ ≤ (Nat.gcd A B * L) * (2 * (n/L)) := Nat.mul_le_mul he hc
    _ = 2 * (n/L * L) * Nat.gcd A B := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

private theorem sumDivisorCharge {α : Type} (n : ℕ) (hn : 4 ≤ n) (P : Finset α)
    (x g : α → ℕ) (hi : Set.InjOn x ↑P)
    (hg : ∀ e ∈ P, 1 ≤ x e ∧ x e ≤ n ∧ g e ∣ n ∧ g e ∣ x e) :
    (∑ e ∈ P, g e) ≤ n * n.divisors.card := by
  have hm : ∀ e ∈ P, g e ∈ n.divisors := fun e h =>
    Nat.mem_divisors.mpr ⟨(hg e h).2.2.1,by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _ ∈ n.divisors, n := by
      refine Finset.sum_le_sum fun d hd => ?_
      let S := P.filter fun e => g e = d
      have hcard : S.card ≤ n / d := by
        rw [← Nat.card_multiples']
        apply Finset.card_le_card_of_injOn x
        · intro e he
          obtain ⟨h,hg'⟩ := Finset.mem_filter.mp he
          obtain ⟨h1,h2,_,h3⟩ := hg e h
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hg' ▸ h3⟩
        exact hi.mono (Finset.filter_subset _ P)
      calc
        _ = ∑ _ ∈ S, d := Finset.sum_congr rfl fun e h => (Finset.mem_filter.mp h).2
        _ = S.card * d := by simp
        _ ≤ _ := (Nat.mul_le_mul_right d hcard).trans (Nat.div_mul_le_self n d)
    _ = _ := by simp [Nat.mul_comm]

private theorem bigFactor (n a b p q : ℕ) (h : a*p = b*q) (hp : p.Prime) (hq : q.Prime)
    (h1 : 0 < a*p) (h2 : a*p ≤ n) (h3 : n < p^2) (h4 : n < q^2) :
    a = b ∧ p = q := by
  have he : p = q := by
    by_contra hn
    have hdiv : p ∣ b := (hp.dvd_mul.mp (show p ∣ b*q by rw [← h]; exact dvd_mul_left _ _)).resolve_right
      (fun t => hn ((Nat.prime_dvd_prime_iff_eq hp hq).mp t))
    have hle : p ≤ b := Nat.le_of_dvd (by by_contra! h0; rw [h,Nat.eq_zero_of_le_zero h0,Nat.zero_mul] at h1; omega) hdiv
    have hpq := (Nat.mul_le_mul_right q hle).trans (h.ge.trans h2)
    rcases le_total p q with he|he <;> nlinarith
  subst q
  exact ⟨Nat.eq_of_mul_eq_mul_right hp.pos h,rfl⟩

set_option maxHeartbeats 1800000 in
theorem Conjectures.TriangleLogSaving.Ep02 : (open scoped Classical in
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
let color := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (sig e.1.1, sig e.1.2)
let T := ((Finset.Icc 1 n).filter fun j => j^16 ≤ n).card
let P := E.filter fun e => Odd e.1.1 ∧ Odd e.1.2 ∧ c e.1.1 = 1 ∧ c e.1.2 = 1
(T+1)^2 * (∑ z ∈ P.image color, ((P.filter fun e => color e = z).card)^2) ≤
 2 * n^2 * n.divisors.card) := by
  classical
  intro n hn _ L m J E c sig color T P
  let D := ((ℕ × ℕ) × (ℕ × ℕ))
  let x := fun e : D => e.1.1 * e.2.1
  let y := fun e : D => e.1.2 * e.2.2
  let A := fun e : D => (sig e.1.1).lcm id
  let B := fun e : D => (sig e.1.2).lcm id
  let g := fun e : D => Nat.gcd (A e) (B e)
  have spec (e : D) (he : e ∈ P) :
      x e + y e = n ∧ 0 < x e ∧ 0 < y e ∧
      e.2.1.Prime ∧ e.2.2.Prime ∧ n < e.2.1^2 ∧ n < e.2.2^2 ∧
      T+1 ≤ A e ∧ T+1 ≤ B e ∧ A e ∣ x e ∧ B e ∣ y e := by
    obtain ⟨h,_,_,hc,hc'⟩ := Finset.mem_filter.mp he
    obtain ⟨hmem,heq,_,hp,hq,hp2,hq2,_⟩ := Finset.mem_filter.mp h
    obtain ⟨hab,_⟩ := Finset.mem_product.mp hmem
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨ha1,ha2⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1,hb2⟩ := Finset.mem_Icc.mp hb
    obtain ⟨hu,hd⟩ := sigLarge n _ hn ha1 ha2 hc
    obtain ⟨hv,hd'⟩ := sigLarge n _ hn hb1 hb2 hc'
    exact ⟨heq,Nat.mul_pos ha1 hp.pos,Nat.mul_pos hb1 hq.pos,hp,hq,hp2,hq2,hu,hv,
      dvd_mul_of_dvd_left hd _,dvd_mul_of_dvd_left hd' _⟩
  have hin : Set.InjOn x ↑P := by
    intro e he f hf h
    obtain ⟨heq,hx,hy,hp,hq,hp2,hq2,_⟩ := spec e he
    obtain ⟨heq',_,_,hp',hq',hp2',hq2',_⟩ := spec f hf
    obtain ⟨ha,hp0⟩ := bigFactor n _ _ _ _ h hp hp' hx (by change x e ≤ n; omega) hp2 hp2'
    obtain ⟨hb,hq0⟩ := bigFactor n e.1.2 f.1.2 e.2.2 f.2.2
      (show y e = y f by omega) hq hq' hy (by change y e ≤ n; omega) hq2 hq2'
    exact Prod.ext (Prod.ext ha hb) (Prod.ext hp0 hq0)
  have hg : (∑ e ∈ P, g e) ≤ n * n.divisors.card := by
    apply sumDivisorCharge n hn P x g hin
    intro e he
    obtain ⟨heq,hx,hy,_,_,_,_,_,_,hd,hd'⟩ := spec e he
    have ha : g e ∣ x e := dvd_trans (Nat.gcd_dvd_left _ _) hd
    have hb : g e ∣ y e := dvd_trans (Nat.gcd_dvd_right _ _) hd'
    exact ⟨hx,by omega,heq ▸ dvd_add ha hb,ha⟩
  have hT : (T+1)^2 ≤ n*2 := by
    by_cases ht : T ≤ 1
    · nlinarith
    have hpow : T^16 ≤ n := by
      by_contra! h
      have hs : ((Finset.Icc 1 n).filter fun j => j^16 ≤ n) ⊆ Finset.Ico 1 T := by
        intro i hi
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h1).1,lt_of_not_ge fun h3 =>
          h.not_ge ((Nat.pow_le_pow_left h3 16).trans h2)⟩
      have hle : T ≤ (Finset.Ico 1 T).card := Finset.card_le_card hs
      rw [Nat.card_Ico] at hle
      omega
    have ht' : T+1 ≤ T^2 := by nlinarith
    have hh := Nat.pow_le_pow_left ht' 2
    rw [← pow_mul] at hh
    exact hh.trans ((Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 2*2 ≤ 16)).trans
      (hpow.trans (by omega)))
  let fiber := fun z => P.filter fun e => color e = z
  have hbound (e : D) (he : e ∈ P) : (T+1)^2 * (fiber (color e)).card ≤ 2*n*g e := by
    obtain ⟨_,_,_,_,_,_,_,hu,hv,_⟩ := spec e he
    let S := fiber (color e)
    have hs : S ⊆ P := Finset.filter_subset _ _
    rw [← Finset.card_image_of_injOn (hin.mono (show (↑S : Set D) ⊆ ↑P from hs))]
    refine colorSpacing n (A e) (B e) T hn hu hv _ ?_ ⟨x e, Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨he,rfl⟩)⟩ hT
    rintro _ h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hfp,heq⟩ := Finset.mem_filter.mp hf
    obtain ⟨hxy,hx,hy,_,_,_,_,_,_,hd,hd'⟩ := spec f hfp
    have he1 : A f = A e := congrArg (fun p : Finset ℕ × Finset ℕ => p.1.lcm id) heq
    have he2 : B f = B e := congrArg (fun p : Finset ℕ × Finset ℕ => p.2.lcm id) heq
    rw [← he1,← he2,show n-x f = y f by omega]
    exact ⟨hx,by omega,hd,hd'⟩
  have count : (∑ z ∈ P.image color, (fiber z).card ^ 2) = ∑ e ∈ P, (fiber (color e)).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e he => Finset.mem_image_of_mem color he)]
    refine Finset.sum_congr rfl fun z _ => ?_
    change (fiber z).card ^ 2 = ∑ e ∈ fiber z, (fiber (color e)).card
    rw [Finset.sum_congr (Finset.Subset.antisymm (Finset.Subset.refl (fiber z)) (Finset.Subset.refl _))
      (g := fun _ => (fiber z).card) (fun e h => by rw [(Finset.mem_filter.mp h).2])]
    simp [sq]
  change (T+1)^2 * (∑ z ∈ P.image color, (fiber z).card ^ 2) ≤ _
  rw [count,Finset.mul_sum]
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [← Finset.mul_sum]
  exact (Nat.mul_le_mul_left _ hg).trans (by ring_nf; exact le_rfl)
