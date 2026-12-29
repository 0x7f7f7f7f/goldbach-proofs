import Mathlib

private theorem scProjection {K S : Type} [CommRing K] [CharP K 2] [CommRing S] [CharP S 2] [Algebra K S]
    (n r : ℕ) (e : Fin r → S →ₐ[K] K) (d : Fin r → S →ₗ[K] K)
    (G : ℕ → Submodule K S) :
    let I := Fin r
    let len := fun j : ℕ => if j = 1 then n+1 else (2*j-1)*n
    let test := fun (j : ℕ) (x : S) =>
      if j = 8 then (∀ i : I, (i.val < 7*n → e i x = 0)) ∧
        (∀ i : I, (i.val < 8*n → d i x = 0))
      else ∀ i : I, (i.val < len j → e i x = 0)
    (∀ j : ℕ, (1 ≤ j → j ≤ 11 →
      ∀ x : S, ∃! y : S, y ∈ G j ∧ test j (x-y))) →
    ∃ N : ℕ → S →ₗ[K] S,
      (∀ j : ℕ, (1 ≤ j → j ≤ 11 → ∀ x : S,
        x - N j x ∈ G j ∧ test j (N j x) ∧ N j (N j x) = N j x ∧
        (N j x = 0 ↔ x ∈ G j))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 11 → ∀ x : S, test j x → N j x = x) := by
  classical
  intro I len test h
  have tzero (j : ℕ) : test j 0 := by
    unfold test
    split <;> simp
  have tadd (j : ℕ) {x y : S} (hx : test j x) (hy : test j y) : test j (x + y) := by
    unfold test at hx hy ⊢
    split_ifs at hx hy ⊢
    · exact ⟨fun i hi => by rw [map_add, hx.1 i hi, hy.1 i hi, add_zero],
        fun i hi => by rw [map_add, hx.2 i hi, hy.2 i hi, add_zero]⟩
    · exact fun i hi => by rw [map_add, hx i hi, hy i hi, add_zero]
  have tsmul (j : ℕ) (c : K) {x : S} (hx : test j x) : test j (c • x) := by
    unfold test at hx ⊢
    split_ifs at hx ⊢
    · exact ⟨fun i hi => by rw [map_smul, hx.1 i hi, smul_zero],
        fun i hi => by rw [map_smul, hx.2 i hi, smul_zero]⟩
    · exact fun i hi => by rw [map_smul, hx i hi, smul_zero]
  have aux (j : ℕ) : ∃ N : S →ₗ[K] S, 1 ≤ j → j ≤ 11 →
      ∀ x : S, x - N x ∈ G j ∧ test j (N x) ∧
        (∀ y : S, x-y ∈ G j → test j y → N x = y) := by
    by_cases hj : 1 ≤ j ∧ j ≤ 11
    · have hu := h j hj.1 hj.2
      let f (x : S) := x - (hu x).choose
      have hf (x : S) : x - f x ∈ G j ∧ test j (f x) := by
        exact ⟨by rw [show x - f x = (hu x).choose from sub_sub_cancel _ _]
                  exact (hu x).choose_spec.1.1, (hu x).choose_spec.1.2⟩
      have uniq (x y : S) (hx : x-y ∈ G j) (hy : test j y) : f x = y := by
        have he := (hu x).unique (hu x).choose_spec.1
          (show (x-y) ∈ G j ∧ test j (x-(x-y)) from ⟨hx, by rwa [sub_sub_cancel]⟩)
        unfold f
        rw [he, sub_sub_cancel]
      let N : S →ₗ[K] S :=
        { toFun := f
          map_add' := by
            intro x y
            apply uniq
            · rw [add_sub_add_comm]
              exact (G j).add_mem (hf x).1 (hf y).1
            · exact tadd j (hf x).2 (hf y).2
          map_smul' := by
            intro c x
            change f (c • x) = c • f x
            apply uniq
            · rw [← smul_sub]
              exact (G j).smul_mem c (hf x).1
            · exact tsmul j c (hf x).2 }
      exact ⟨N, fun _ _ x => ⟨(hf x).1, (hf x).2, uniq x⟩⟩
    · exact ⟨0, fun h₁ h₂ => (hj ⟨h₁,h₂⟩).elim⟩
  choose N hN using aux
  have fixed (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ 11) (x : S) (hx : test j x) : N j x = x :=
    (hN j h₁ h₂ x).2.2 x (by rw [sub_self]; exact (G j).zero_mem) hx
  refine ⟨N, ?_, fixed⟩
  intro j h₁ h₂ x
  obtain ⟨hg, ht, he⟩ := hN j h₁ h₂ x
  refine ⟨hg, ht, fixed j h₁ h₂ _ ht, ?_, ?_⟩
  · intro hz
    rwa [hz, sub_zero] at hg
  · intro hx
    exact he 0 (by rwa [sub_zero]) (tzero j)

private def scF {S : Type} [CommRing S] (c : S) (x : Fin 16 → S) : Fin 16 → S :=
  (![x 0^2+x 1, x 0*x 1+x 2, x 0*x 2+x 3+x 4,
     x 0*x 3+x 5+x 8, x 0*x 4+x 5, x 0*x 5+x 6+x 9,
     c*x 0+x 0*x 6+x 10+x 7, c*x 1+x 1*x 6+x 12+x 2*x 5+x 3*x 4,
     x 0*x 8+x 9, x 0*x 9+x 10, x 0*x 10+x 11+x 12,
     x 0*x 11+x 13, x 1*x 10+x 13+x 2*x 9+x 4*x 8,
     x 1*x 11+x 14+x 3*x 9+x 5*x 8,
     c*x 8+x 10*x 3+x 11*x 2+x 15+x 6*x 8,
     c*x 9+x 10*x 5+x 11*x 4+x 6*x 9] : Fin 16 → S)

private def scChart {S : Type} [CommRing S] (c u y : S) : Fin 16 → S :=
  let t := y^2+c*u^2+u^4*y
  ![u, u^2, u^3, u^4+y, y, u*y, u^2*y+u^6, c*u+u^3*y, u^5, u^6, u^7,
    t, t+u^8, u*t, u^2*t+u^10, c*u^5+u^3*t]

private def scHt : Fin 16 → ℕ := ![1,2,3,4,4,5,6,7,5,6,7,8,8,9,10,11]

private theorem scValues {S : Type} [CommRing S] [CharP S 2] (c u y : S) :
    let Q := y^2 + c*u^2
    scF c (scChart c u y) =
      ![0,0,0,0,0,0,0,0,0,0,0,0,u*Q,0,0,u^4*Q+y*Q+u^12] := by
  intro Q
  have h4 : (4 : S) = 0 := by
    rw [show (4 : S) = 2 + 2 by norm_num, CharTwo.add_self_eq_zero]
  funext i
  fin_cases i <;> simp [scF, scChart, Q] <;> ring_nf <;> simp [CharTwo.two_eq_zero, h4]

private theorem scUnique {K S : Type} [CommRing K] [CharP K 2] [CommRing S] [CharP S 2] [Algebra K S]
    (N : ℕ → S →ₗ[K] S) (c : S) (x y : Fin 16 → S)
    (hx : ∀ i, N (scHt i) (x i) = x i) (hy : ∀ i, N (scHt i) (y i) = y i)
    (h0 : x 0 = y 0) (h4 : x 4 = y 4)
    (h : ∀ i, i ≠ 12 → i ≠ 15 →
      N (scHt i + 1) (scF c x i) = N (scHt i + 1) (scF c y i)) : x = y := by
  have h1 : x 1 = y 1 := by
    have hi := h 0 (by decide) (by decide)
    change N (scHt 1) (x 0^2+x 1) =
      N (scHt 1) (y 0^2+y 1) at hi
    simpa only [map_add, h0, hx 1, hy 1, add_left_inj, add_right_inj] using hi
  have h2 : x 2 = y 2 := by
    have hi := h 1 (by decide) (by decide)
    change N (scHt 2) (x 0*x 1+x 2) =
      N (scHt 2) (y 0*y 1+y 2) at hi
    simpa only [map_add, h0, h1, hx 2, hy 2, add_left_inj, add_right_inj] using hi
  have h3 : x 3 = y 3 := by
    have hi := h 2 (by decide) (by decide)
    change N (scHt 3) (x 0*x 2+x 3+x 4) =
      N (scHt 3) (y 0*y 2+y 3+y 4) at hi
    simpa only [map_add, h0, h4, h2, hx 3, hy 3, add_left_inj, add_right_inj] using hi
  have h5 : x 5 = y 5 := by
    have hi := h 4 (by decide) (by decide)
    change N (scHt 5) (x 0*x 4+x 5) =
      N (scHt 5) (y 0*y 4+y 5) at hi
    simpa only [map_add, h0, h4, hx 5, hy 5, add_left_inj, add_right_inj] using hi
  have h8 : x 8 = y 8 := by
    have hi := h 3 (by decide) (by decide)
    change N (scHt 8) (x 0*x 3+x 5+x 8) =
      N (scHt 8) (y 0*y 3+y 5+y 8) at hi
    simpa only [map_add, h0, h3, h5, hx 8, hy 8, add_left_inj, add_right_inj] using hi
  have h9 : x 9 = y 9 := by
    have hi := h 8 (by decide) (by decide)
    change N (scHt 9) (x 0*x 8+x 9) =
      N (scHt 9) (y 0*y 8+y 9) at hi
    simpa only [map_add, h0, h8, hx 9, hy 9, add_left_inj, add_right_inj] using hi
  have h6 : x 6 = y 6 := by
    have hi := h 5 (by decide) (by decide)
    change N (scHt 6) (x 0*x 5+x 6+x 9) =
      N (scHt 6) (y 0*y 5+y 6+y 9) at hi
    simpa only [map_add, h0, h5, h9, hx 6, hy 6, add_left_inj, add_right_inj] using hi
  have h10 : x 10 = y 10 := by
    have hi := h 9 (by decide) (by decide)
    change N (scHt 10) (x 0*x 9+x 10) =
      N (scHt 10) (y 0*y 9+y 10) at hi
    simpa only [map_add, h0, h9, hx 10, hy 10, add_left_inj, add_right_inj] using hi
  have h7 : x 7 = y 7 := by
    have hi := h 6 (by decide) (by decide)
    change N (scHt 7) (c*x 0+x 0*x 6+x 10+x 7) =
      N (scHt 7) (c*y 0+y 0*y 6+y 10+y 7) at hi
    simpa only [map_add, h0, h6, h10, hx 7, hy 7, add_left_inj, add_right_inj] using hi
  have h12 : x 12 = y 12 := by
    have hi := h 7 (by decide) (by decide)
    change N (scHt 12) (c*x 1+x 1*x 6+x 12+x 2*x 5+x 3*x 4) =
      N (scHt 12) (c*y 1+y 1*y 6+y 12+y 2*y 5+y 3*y 4) at hi
    simpa only [map_add, h4, h1, h2, h3, h5, h6, hx 12, hy 12, add_left_inj, add_right_inj] using hi
  have h11 : x 11 = y 11 := by
    have hi := h 10 (by decide) (by decide)
    change N (scHt 11) (x 0*x 10+x 11+x 12) =
      N (scHt 11) (y 0*y 10+y 11+y 12) at hi
    simpa only [map_add, h0, h10, h12, hx 11, hy 11, add_left_inj, add_right_inj] using hi
  have h13 : x 13 = y 13 := by
    have hi := h 11 (by decide) (by decide)
    change N (scHt 13) (x 0*x 11+x 13) =
      N (scHt 13) (y 0*y 11+y 13) at hi
    simpa only [map_add, h0, h11, hx 13, hy 13, add_left_inj, add_right_inj] using hi
  have h14 : x 14 = y 14 := by
    have hi := h 13 (by decide) (by decide)
    change N (scHt 14) (x 1*x 11+x 14+x 3*x 9+x 5*x 8) =
      N (scHt 14) (y 1*y 11+y 14+y 3*y 9+y 5*y 8) at hi
    simpa only [map_add, h1, h3, h5, h8, h9, h11, hx 14, hy 14, add_left_inj, add_right_inj] using hi
  have h15 : x 15 = y 15 := by
    have hi := h 14 (by decide) (by decide)
    change N (scHt 15) (c*x 8+x 10*x 3+x 11*x 2+x 15+x 6*x 8) =
      N (scHt 15) (c*y 8+y 10*y 3+y 11*y 2+y 15+y 6*y 8) at hi
    simpa only [map_add, h2, h3, h8, h6, h10, h11, hx 15, hy 15, add_left_inj, add_right_inj] using hi
  funext i
  fin_cases i <;> assumption

private theorem scProduct {K S : Type} [CommRing K] [CharP K 2] [CommRing S] [CharP S 2] [Algebra K S]
    {r m l : ℕ} (e : Fin r → S →ₐ[K] K) (d : Fin r → S →ₗ[K] K)
    (q : Fin m → S →ₐ[K] K) (p : Fin l → S →ₐ[K] K)
    (hd : ∀ i x y, d i (x*y) = e i x * d i y + e i y * d i x)
    (hin : Function.Injective (fun x : S =>
      ((fun i => e i x),(fun i => d i x),(fun j => q j x),(fun j => p j x))))
    (c u y : S) (B : Fin r → K)
    (hu : ∀ i, e i u = 0 ∧ d i u = B i) (hq : ∀ j, q j u = 0) :
    let Q := y^2 + c*u^2
    (u*Q = 0 ∧ y*Q + u^12 = 0) ↔
    (∀ i, B i * (e i y)^2 = 0 ∧ (e i y)^3 = 0 ∧ (e i y)^2 * d i y = 0) ∧
    (∀ j, (q j y)^3 = 0) ∧
    ∀ j, let P := (p j y)^2 + p j c * (p j u)^2
         p j u * P = 0 ∧ p j y * P + (p j u)^12 = 0 := by
  intro Q
  have joint (a : S) : a = 0 ↔
      (∀ i, e i a = 0) ∧ (∀ i, d i a = 0) ∧ (∀ j, q j a = 0) ∧ (∀ j, p j a = 0) := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨he, hd', hq', hp⟩
      apply hin
      exact Prod.ext (funext fun i => (he i).trans (map_zero _).symm)
        (Prod.ext (funext fun i => (hd' i).trans (map_zero _).symm)
          (Prod.ext (funext fun j => (hq' j).trans (map_zero _).symm)
            (funext fun j => (hp j).trans (map_zero _).symm)))
  have htwo : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have hsq (i : Fin r) (a : S) : d i (a^2) = 0 := by
    rw [pow_two, hd, ← two_mul, htwo, zero_mul]
  have h12 (i : Fin r) : d i (u^12) = 0 := by
    rw [show u^12 = (u^6)^2 by rw [← pow_mul], hsq]
  have heQ (i : Fin r) : e i Q = (e i y)^2 := by simp [Q, (hu i).1]
  have hdQ (i : Fin r) : d i Q = 0 := by
    unfold Q
    rw [map_add, hsq, hd, hsq, map_pow, (hu i).1]
    simp
  have hqQ (j : Fin m) : q j Q = (q j y)^2 := by simp [Q, hq j]
  have hpQ (j : Fin l) : p j Q = (p j y)^2 + p j c * (p j u)^2 := by simp [Q]
  have he1 (i : Fin r) : e i (u*Q) = 0 := by rw [map_mul, (hu i).1, zero_mul]
  have hd1 (i : Fin r) : d i (u*Q) = B i * (e i y)^2 := by
    rw [hd, (hu i).1, zero_mul, zero_add, heQ, (hu i).2, mul_comm]
  have he2 (i : Fin r) : e i (y*Q + u^12) = (e i y)^3 := by
    rw [map_add, map_mul, heQ, map_pow, (hu i).1]
    simp [pow_succ']
  have hd2 (i : Fin r) : d i (y*Q + u^12) = (e i y)^2 * d i y := by
    rw [map_add, hd, hdQ, heQ, h12, mul_zero, zero_add, add_zero]
  have hq1 (j : Fin m) : q j (u*Q) = 0 := by rw [map_mul, hq, zero_mul]
  have hq2 (j : Fin m) : q j (y*Q + u^12) = (q j y)^3 := by
    rw [map_add, map_mul, hqQ, map_pow, hq]
    simp [pow_succ']
  have hp1 (j : Fin l) : p j (u*Q) = p j u * ((p j y)^2 + p j c * (p j u)^2) := by
    rw [map_mul, hpQ]
  have hp2 (j : Fin l) : p j (y*Q + u^12) =
      p j y * ((p j y)^2 + p j c * (p j u)^2) + (p j u)^12 := by
    rw [map_add, map_mul, map_pow, hpQ]
  rw [joint (u*Q), joint (y*Q + u^12)]
  simp only [he1, hd1, he2, hd2, hq1, hq2, hp1, hp2]
  constructor
  · rintro ⟨⟨_, hd', _, hp'⟩, he', hd'', hq', hp''⟩
    exact ⟨fun i => ⟨hd' i, he' i, hd'' i⟩, hq', fun j => ⟨hp' j, hp'' j⟩⟩
  · rintro ⟨hi, hq', hp'⟩
    exact ⟨⟨fun _ => True.intro, fun i => (hi i).1, fun _ => True.intro, fun j => (hp' j).1⟩,
      fun i => (hi i).2.1, fun i => (hi i).2.2, hq', fun j => (hp' j).2⟩

private theorem scNormal {K S : Type} [CommRing K] [CharP K 2] [CommRing S] [CharP S 2] [Algebra K S]
    (n r : ℕ) (e : Fin r → S →ₐ[K] K) (d : Fin r → S →ₗ[K] K)
    (hd : ∀ i x y, d i (x*y) = e i x * d i y + e i y * d i x)
    (N : ℕ → S →ₗ[K] S) (c u y : S)
    (heu : ∀ i, e i u = 0) (hey : ∀ i : Fin r, i.val < 7*n → e i y = 0) :
    let I := Fin r
    let len := fun j : ℕ => if j = 1 then n+1 else (2*j-1)*n
    let test := fun (j : ℕ) (x : S) =>
      if j = 8 then (∀ i : I, (i.val < 7*n → e i x = 0)) ∧
        (∀ i : I, (i.val < 8*n → d i x = 0))
      else ∀ i : I, (i.val < len j → e i x = 0)
    (∀ j : ℕ, 1 ≤ j → j ≤ 11 → ∀ x : S, test j x → N j x = x) →
    ∀ i, N (scHt i) (scChart c u y i) = scChart c u y i := by
  intro I len test hn
  have hs (i : Fin r) (z : S) : d i (z^2) = 0 := by
    rw [sq, hd, CharTwo.add_self_eq_zero]
  have h4 (i : Fin r) : d i (u^4) = 0 := by rw [show 4 = 2*2 by rfl, pow_mul, hs]
  have h8 (i : Fin r) : d i (u^8) = 0 := by rw [show 8 = 4*2 by rfl, pow_mul, hs]
  intro i
  apply hn
  · fin_cases i <;> simp [scHt]
  · fin_cases i <;> simp [scHt]
  fin_cases i <;>
    simp [scHt, test, len, scChart, heu, hd, hs, h4, h8] <;>
    intro i hi <;> simp [hey i hi]

private theorem scReduced {K S : Type} [CommRing K] [CharP K 2] [CommRing S] [CharP S 2] [Algebra K S]
    {r m l : ℕ} (e : Fin r → S →ₐ[K] K) (d : Fin r → S →ₗ[K] K)
    (q : Fin m → S →ₐ[K] K) (p : Fin l → S →ₐ[K] K)
    (hd : ∀ i x y, d i (x*y) = e i x * d i y + e i y * d i x)
    (hin : Function.Injective (fun x : S =>
      ((fun i => e i x),(fun i => d i x),(fun j => q j x),(fun j => p j x))))
    (c u y : S) (hred : ∀ a : K, IsNilpotent a → a = 0)
    (hu : ∀ i, e i u = 0) (hq : ∀ j, q j u = 0)
    (hy : ∀ i, (e i y)^3 = 0) (hqy : ∀ j, (q j y)^3 = 0)
    (hp : ∀ j, let P := (p j y)^2 + p j c * (p j u)^2
               p j u * P = 0 ∧ p j y * P + (p j u)^12 = 0) :
    scChart c u y = ![u,0,0,y,y,0,0,c*u,0,0,0,0,0,0,0,0] ∧
    (∀ j, q j y = 0) ∧ (∀ j, p j u = 0 ∧ p j y = 0) := by
  have hey (i : Fin r) : e i y = 0 := hred _ ⟨3, hy i⟩
  have hqy' (j : Fin m) : q j y = 0 := hred _ ⟨3, hqy j⟩
  have hp' (j : Fin l) : p j u = 0 ∧ p j y = 0 := by
    obtain ⟨h1, h2⟩ := hp j
    have h0 : p j u = 0 := by
      refine hred _ ⟨13, ?_⟩
      calc
        p j u ^ 13 = p j u * (p j y * ((p j y)^2 + p j c*(p j u)^2) + (p j u)^12) -
            p j y * (p j u * ((p j y)^2 + p j c*(p j u)^2)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    refine ⟨h0, hred _ ⟨3, ?_⟩⟩
    simpa [h0, pow_succ', sq] using h2
  have hnil (z : S) (he : ∀ i, e i z = 0) (hq : ∀ j, q j z = 0) (hp : ∀ j, p j z = 0) :
      z^2 = 0 := by
    apply hin
    simp [sq, he, hq, hp, hd]
  have hu2 := hnil u hu hq (fun j => (hp' j).1)
  have hy2 := hnil y hey hqy' (fun j => (hp' j).2)
  have hprod : u*y = 0 := by
    apply hin
    simp [hu, hey, hq, fun j => (hp' j).1, hd]
  have hpow (k : ℕ) (hk : 2 ≤ k) : u^k = 0 := by
    rw [← Nat.add_sub_of_le hk, pow_add, hu2, zero_mul]
  refine ⟨?_, hqy', hp'⟩
  simp [scChart, hprod, hy2, hu2, hpow 3 (by decide), hpow 4 (by decide),
    hpow 5 (by decide), hpow 6 (by decide), hpow 7 (by decide), hpow 8 (by decide),
    hpow 10 (by decide)]

private theorem scShort {S : Type} [CommRing S] [CharP S 2]
    (c u y : S) (i : Fin 16) (hi : i ≠ 12) (hj : i ≠ 15) :
    scF c (scChart c u y) i = 0 := by
  rw [scValues]
  fin_cases i <;> simp at hi hj ⊢

private theorem scFull {S : Type} [CommRing S] [CharP S 2]
    (c u y : S) (h : u*(y^2+c*u^2) = 0 ∧ y*(y^2+c*u^2)+u^12 = 0) :
    scF c (scChart c u y) = 0 := by
  have h4 : u^4*(y^2+c*u^2) = 0 := by
    rw [show 4 = 3+1 by rfl, pow_succ, mul_assoc, h.1, mul_zero]
  rw [scValues, h.1, h4, zero_add, h.2]
  funext i
  fin_cases i <;> rfl

theorem Conjectures.LanglandsBridges.SecantRadicalGlobalCriticalProduct : (by
  classical
  exact
    ∀ (K S : Type) [CommRing K] [CharP K 2] [CommRing S] [CharP S 2] [Algebra K S]
      (n r l : ℕ), 0 < n → 23*n ≤ r → n+1 ≤ l →
      let I := Fin r
      let J := Fin (n+1)
      let D := Fin (l-(n+1))
      let V := Fin 16
      let ht := (![1,2,3,4,4,5,6,7,5,6,7,8,8,9,10,11] : V → ℕ)
      ∀ (e : I → S →ₐ[K] K) (d : I → S →ₗ[K] K)
        (q : J → S →ₐ[K] K) (p : D → S →ₐ[K] K)
        (G : ℕ → Submodule K S),
        let len := fun j : ℕ => if j = 1 then n+1 else (2*j-1)*n
        let test := fun (j : ℕ) (x : S) =>
          if j = 8 then (∀ i : I, (i.val < 7*n → e i x = 0)) ∧
            (∀ i : I, (i.val < 8*n → d i x = 0))
          else ∀ i : I, (i.val < len j → e i x = 0)
        (∀ i x y, d i (x*y) = e i x * d i y + e i y * d i x) →
        Function.Bijective (fun x : S =>
          ((fun i => e i x),(fun i => d i x),(fun j => q j x),(fun j => p j x))) →
        (∀ j : ℕ, (1 ≤ j → j ≤ 11 →
          ∀ x : S, ∃! y : S, y ∈ G j ∧ test j (x-y))) →
        (∀ U : Finset I, (23*n ≤ U.card →
          ∀ x ∈ G 12, ((∀ i ∈ U, e i x = 0) → x = 0))) →
        let F := fun (c : S) (x : V → S) =>
          (![x 0^2+x 1, x 0*x 1+x 2, x 0*x 2+x 3+x 4,
             x 0*x 3+x 5+x 8, x 0*x 4+x 5, x 0*x 5+x 6+x 9,
             c*x 0+x 0*x 6+x 10+x 7, c*x 1+x 1*x 6+x 12+x 2*x 5+x 3*x 4,
             x 0*x 8+x 9, x 0*x 9+x 10, x 0*x 10+x 11+x 12,
             x 0*x 11+x 13, x 1*x 10+x 13+x 2*x 9+x 4*x 8,
             x 1*x 11+x 14+x 3*x 9+x 5*x 8,
             c*x 8+x 10*x 3+x 11*x 2+x 15+x 6*x 8,
             c*x 9+x 10*x 5+x 11*x 4+x 6*x 9] : V → S)
        ∃ N : ℕ → S →ₗ[K] S,
          (∀ j : ℕ, (1 ≤ j → j ≤ 11 → ∀ x : S,
            x - N j x ∈ G j ∧ test j (N j x) ∧ N j (N j x) = N j x ∧
            (N j x = 0 ↔ x ∈ G j))) ∧
          ∀ (c : S) (B : I → K) (U : Finset I),
            23*n ≤ U.card → (∀ i ∈ U, IsUnit (B i)) →
            let simple := fun u : S =>
              (∀ i, e i u = 0 ∧ d i u = B i) ∧ ∀ j, q j u = 0
            let crit := fun x : V → S =>
              (∀ i, N (ht i) (x i) = x i) ∧
              (∃ a ∈ G 1, simple (x 0 - a)) ∧
              ∀ i, F c x i ∈ G (ht i+1)
            let prod := fun (u y : S) =>
              simple u ∧
              (∀ i : I, (i.val < 7*n → e i y = 0)) ∧
              (∀ i, B i * (e i y)^2 = 0 ∧ (e i y)^3 = 0 ∧
                (e i y)^2 * d i y = 0) ∧
              (∀ j, (q j y)^3 = 0) ∧
              ∀ j,
                let Q := (p j y)^2 + p j c * (p j u)^2
                p j u * Q = 0 ∧ p j y * Q + (p j u)^12 = 0
            (∀ x, (crit x → F c x = 0 ∧ prod (x 0) (x 4))) ∧
            (∀ u y, (prod u y → ∃! x, crit x ∧ x 0 = u ∧ x 4 = y)) ∧
            ((∀ a : K, (IsNilpotent a → a = 0)) →
              ∀ x, (crit x →
                x = ![x 0,0,0,x 4,x 4,0,0,c*x 0,0,0,0,0,0,0,0,0] ∧
                (∀ j, q j (x 4) = 0) ∧ (∀ j, p j (x 0) = 0 ∧ p j (x 4) = 0)))) := by
  classical
  intro K S _ _ _ _ _ n r l _ _ _ I J D V ht e d q p G len test hd hb hproj htop F
  obtain ⟨N, hN, hnorm⟩ := scProjection n r e d G hproj
  refine ⟨N, hN, ?_⟩
  intro c B U hU hB simple crit prod
  have hchart (x : V → S) (hx : crit x) : x = scChart c (x 0) (x 4) ∧
      simple (x 0) ∧ (∀ i : I, i.val < 7*n → e i (x 4) = 0) := by
    obtain ⟨hxx, ⟨a, ha, hsimple⟩, hf⟩ := hx
    have hn1 : N 1 (x 0) = x 0 := hxx 0
    have hn4 : N 4 (x 4) = x 4 := hxx 4
    have hn : N 1 (x 0 - a) = x 0 - a :=
      hnorm 1 le_rfl (by decide) _ (fun i _ => (hsimple.1 i).1)
    rw [map_sub, hn1, (hN 1 le_rfl (by decide) a).2.2.2.mpr ha, sub_zero] at hn
    rw [← hn] at hsimple
    have h4 := (hN 4 (by decide) (by decide) (x 4)).2.1
    rw [hn4] at h4
    have hy : ∀ i : I, i.val < 7*n → e i (x 4) = 0 := h4
    refine ⟨?_, hsimple, hy⟩
    apply scUnique N c x _ hxx (scNormal n r e d hd N c (x 0) (x 4)
      (fun i => (hsimple.1 i).1) hy hnorm) rfl rfl
    intro i hi hj
    rw [scShort _ _ _ i hi hj, map_zero]
    have hle : scHt i + 1 ≤ 11 := by
      fin_cases i <;> simp [scHt] at hi hj ⊢
    exact (hN (scHt i+1) (by omega) hle _).2.2.2.mpr (hf i)
  have hall (x : V → S) (hx : crit x) : F c x = 0 ∧ prod (x 0) (x 4) := by
    obtain ⟨heq, hu, hy⟩ := hchart x hx
    let u := x 0
    let y := x 4
    let Q := y^2 + c*u^2
    have hval : F c x =
        ![0,0,0,0,0,0,0,0,0,0,0,0,u*Q,0,0,u^4*Q+y*Q+u^12] :=
      (congrArg (F c) heq).trans (scValues c u y)
    have h12 : u*Q ∈ G 9 := by
      have h := hx.2.2 12
      rw [hval] at h
      exact h
    have h15 : u^4*Q+y*Q+u^12 ∈ G 12 := by
      have h := hx.2.2 15
      rw [hval] at h
      exact h
    have hu0 (i : I) : e i u = 0 := (hu.1 i).1
    have h1 : u*Q = 0 := by
      have h : test 9 (u*Q) := by
        intro i _
        rw [map_mul, hu0, zero_mul]
      exact (hnorm 9 (by decide) (by decide) _ h).symm.trans
        ((hN 9 (by decide) (by decide) _).2.2.2.mpr h12)
    have h4 : u^4*Q = 0 := by
      rw [show 4 = 3+1 by rfl, pow_succ, mul_assoc, h1, mul_zero]
    rw [h4, zero_add] at h15
    have h2 : y*Q+u^12 = 0 := by
      apply htop U hU _ h15
      intro i hi
      have hd0 := congrArg (d i) h1
      rw [hd, hu0, zero_mul, zero_add, map_zero] at hd0
      have hdi : d i u = B i := (hu.1 i).2
      have hQ : e i Q = 0 := by
        apply (hB i hi).mul_left_cancel
        rw [mul_zero, mul_comm, ← hdi]
        exact hd0
      simp [hQ, hu0]
    have hp := (scProduct e d q p hd hb.1 c u y B hu.1 hu.2).mp ⟨h1, h2⟩
    exact ⟨(congrArg (F c) heq).trans (scFull c u y ⟨h1, h2⟩), hu, hy, hp⟩
  refine ⟨hall, ?_, ?_⟩
  · intro u y h
    obtain ⟨hu, hy, hp⟩ := h
    have he := scFull c u y ((scProduct e d q p hd hb.1 c u y B hu.1 hu.2).mpr hp)
    refine ⟨scChart c u y, ⟨⟨scNormal n r e d hd N c u y (fun i => (hu.1 i).1) hy hnorm,
      ⟨0, (G 1).zero_mem, ?_⟩, ?_⟩, rfl, rfl⟩, ?_⟩
    · rw [sub_zero]
      exact hu
    · intro i
      change scF c (scChart c u y) i ∈ _
      rw [he]
      exact Submodule.zero_mem _
    · rintro x ⟨hx, h0, h4⟩
      exact (hchart x hx).1.trans (by rw [h0, h4])
  · intro hred x hx
    obtain ⟨hu, _, hy, hq, hp⟩ := (hall x hx).2
    obtain ⟨hr, hqp⟩ := scReduced e d q p hd hb.1 c (x 0) (x 4) hred
      (fun i => (hu.1 i).1) hu.2 (fun i => (hy i).2.1) hq hp
    exact ⟨(hchart x hx).1.trans hr, hqp⟩
