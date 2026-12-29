import Mathlib
import Conjectures.LanglandsBridges.D4ContactRadicalSplitting

namespace RibbonSeat

theorem ribbonDvd {A : Type} [CommRing A] [CharP A 2] (s : A)
    (hbij : Function.Bijective (fun p : A × A => p.1^2 + s*p.2^2))
    (r t q : ℕ) (x : A) :
    s^r ∣ x^(2^t*q)-1 ↔ s^(if q = 0 then 0 else (r + 2^t - 1) / 2^t) ∣ x^q-1 := by
  have sq (l : ℕ) (w : A) (h : s^l ∣ w^2) :
      ∃ m : ℕ, l ≤ m*2 ∧ s^m ∣ w := by
    obtain ⟨z, hz⟩ := h
    obtain ⟨⟨u,v⟩, rfl⟩ := hbij.2 z
    change w^2 = s^l * (u^2 + s*v^2) at hz
    rcases Nat.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m, by omega, u, ?_⟩
      apply congrArg Prod.fst (a₁ := (w, (0 : A))) (a₂ := (s^m*u, s^m*v))
      apply hbij.1
      change w^2 + s*0^2 = (s^m*u)^2 + s*(s^m*v)^2
      rw [hz, hm, pow_add]
      ring
    · refine ⟨m+1, by omega, v, ?_⟩
      apply congrArg Prod.fst (a₁ := (w, (0 : A))) (a₂ := (s^(m+1)*v, s^m*u))
      apply hbij.1
      change w^2 + s*0^2 = (s^(m+1)*v)^2 + s*(s^m*u)^2
      rw [hz, hm, pow_add, mul_comm 2 m, pow_mul, pow_succ]
      ring
  have lift (i l : ℕ) (w : A) (h : s^l ∣ w^(2^i)) :
      ∃ m : ℕ, l ≤ m*2^i ∧ s^m ∣ w := by
    induction i generalizing l with
    | zero => exact ⟨l, by simp, by simpa using h⟩
    | succ i ih =>
      rw [pow_succ, pow_mul] at h
      obtain ⟨a, ha, hw⟩ := sq l _ h
      obtain ⟨b, hb, hw'⟩ := ih a hw
      exact ⟨b, by rw [pow_succ, ← mul_assoc]; exact ha.trans (Nat.mul_le_mul_right 2 hb), hw'⟩
  by_cases hq : q = 0
  · simp [hq]
  rw [ite_eq_right hq, mul_comm (2^t) q, pow_mul, ← one_pow (2^t) (M := A),
    ← sub_pow_char_pow, one_pow]
  have pos : 0 < 2^t := by positivity
  have hj (l : ℕ) : (r + 2^t - 1) / 2^t ≤ l ↔ r ≤ l*2^t := by
    rw [Nat.div_le_iff_le_mul_add_pred pos, mul_comm (2^t) l]
    omega
  constructor
  · intro h
    obtain ⟨m, hm, hw⟩ := lift t r _ h
    exact (pow_dvd_pow s ((hj _).mpr hm)).trans hw
  · intro h
    have hw := pow_dvd_pow_of_dvd h (2^t)
    rw [← pow_mul] at hw
    exact (pow_dvd_pow s ((hj _).mp le_rfl)).trans hw

theorem ribbonFibers {A : Type} [CommRing A] [CharP A 2] (s a b : A)
    (hs : Function.Injective (fun x : A => s*x)) (hb : IsUnit b)
    (hbij : Function.Bijective (fun p : A × A => p.1^2 + s*p.2^2))
    (e r d : ℕ) (hd : d ≤ r) (z : A) :
    let n := 2*e + 2*r
    let i := a^2 + s^(2*e+1)*b^2
    let Q := fun x u : A => x^2 + i*u^2
    (∃ u v : A, z = (s^d*u)^2 + s^(n+1)*v^2) ↔
      ∃! p : A × A, s^d ∣ p.1 ∧ s^r ∣ p.2 ∧ Q p.1 p.2 = z := by
  intro n i Q
  have repr (x y : A) :
      Q x y = (x+a*y)^2 + s*(s^e*(b*y))^2 := by
    dsimp [Q,i]
    rw [add_pow_char _ _ 2, pow_add, mul_comm 2 e, pow_mul]
    ring
  have unique {x y u v : A} (heq : Q x y = Q u v) : (x,y) = (u,v) := by
    rw [repr, repr] at heq
    have hp : (x+a*y, s^e*(b*y)) = (u+a*v, s^e*(b*v)) := hbij.1 heq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hp
    have hpow : IsLeftRegular (s^e) := IsLeftRegular.pow e hs
    have hy : y = v := hb.mul_left_cancel (hpow h₂)
    subst v
    exact Prod.ext (add_right_cancel h₁) rfl
  have eqn (v : A) : s^(n+1)*v^2 = s * (s^(e+r)*v)^2 := by
    rw [show n = (e+r)*2 by unfold n; omega, pow_succ, pow_mul]
    ring
  constructor
  · rintro ⟨u,v,hz⟩
    obtain ⟨w,rfl⟩ := (hb.dvd : b ∣ v)
    let y := s^r*w
    let x := s^d*u - a*y
    have hy : s^r ∣ y := ⟨w,rfl⟩
    have hx : s^d ∣ x :=
      dvd_sub (dvd_mul_right _ _) <| dvd_mul_of_dvd_right ((pow_dvd_pow s hd).trans hy) a
    have hxy : Q x y = z := by
      rw [repr, hz, eqn]
      dsimp [x,y]
      rw [sub_add_cancel, pow_add]
      ring
    refine ⟨(x,y), ⟨hx,hy,hxy⟩, ?_⟩
    rintro ⟨x',y'⟩ ⟨_,_,h'⟩
    exact unique (h'.trans hxy.symm)
  · rintro ⟨⟨x,y⟩, ⟨hx,hy,hz⟩, _⟩
    change Q x y = z at hz
    have hu : s^d ∣ x+a*y :=
      dvd_add hx <| dvd_mul_of_dvd_right ((pow_dvd_pow s hd).trans hy) a
    obtain ⟨u,hu⟩ := hu
    obtain ⟨v,hv⟩ := (show s^r ∣ y from hy)
    refine ⟨u, b*v, ?_⟩
    rw [← hz, repr, hu, hv, eqn, pow_add]
    ring


theorem ringFacts : (by
  classical
  exact
    ∀ (e r t q : ℕ), (q = 0 ∨ Odd q) →
      let n := 2*e + 2*r
      let j := if q = 0 then 0 else (r + 2^t - 1) / 2^t
      (∀ (A : Type) [CommRing A] [CharP A 2] (s a b : A),
        Function.Injective (fun x : A => s*x) → IsUnit b →
        Function.Bijective (fun p : A × A => p.1^2 + s*p.2^2) →
        let i := a^2 + s^(2*e+1)*b^2
        let Q := fun x u : A => x^2 + i*u^2
        let cond := fun (d : ℕ) (x : A) =>
          ∃ u v : A, x = (s^d*u)^2 + s^(n+1)*v^2
        (∀ d : ℕ, d ≤ r → ∀ z : A, (cond d z ↔
          ∃! p : A × A, s^d ∣ p.1 ∧ s^r ∣ p.2 ∧ Q p.1 p.2 = z)) ∧
        (∀ x : A, (s^r ∣ x^(2^t*q)-1 ↔ s^j ∣ x^q-1)) ∧
        (∀ d : ℕ, d ≤ r → ∀ x y : A, s^n ∣ x-y → (cond d x ↔ cond d y)) ∧
        (0 < n → ¬ IsUnit s → ¬ cond 0 (s^(n-1))))) := by
  intro e r t q _hq n j A _ _ s a b hs hb hbij i Q cond
  refine ⟨ribbonFibers s a b hs hb hbij e r, ribbonDvd s hbij r t q, ?_, ?_⟩
  · intro d hd
    have diff (x y : A) : cond d x → cond d y → cond d (x-y) := by
      rintro ⟨u,v,rfl⟩ ⟨w,z,rfl⟩
      refine ⟨u-w,v-z,?_⟩
      rw [mul_sub, sub_pow_char, sub_pow_char]
      ring
    have lift (x y : A) (h : s^n ∣ x-y) (hx : cond d x) : cond d y := by
      obtain ⟨w,hw⟩ := h
      obtain ⟨⟨u,v⟩, rfl⟩ := hbij.2 w
      have hxy : cond d (x-y) := by
        refine ⟨s^(e+r-d)*u, v, ?_⟩
        change x - y = s^n * (u^2 + s*v^2) at hw
        rw [hw, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : d ≤ e+r),
          pow_succ, show n = (e+r)*2 by unfold n; omega, pow_mul]
        ring
      simpa using diff x (x-y) hx hxy
    intro x y h
    exact ⟨lift x y h, lift y x (by rw [← neg_sub]; exact dvd_neg.mpr h)⟩
  · intro hn hnu
    rintro ⟨u,v,hz⟩
    let m := e+r-1
    have hn' : n = m*2+2 := by unfold m; unfold n at *; omega
    have hp : ((0 : A), s^m) = (s^0*u, s^(m+1)*v) := by
      apply hbij.1
      change 0^2 + s*(s^m)^2 = (s^0*u)^2 + s*(s^(m+1)*v)^2
      have h₁ : s^(n-1) = 0^2 + s*(s^m)^2 := by
        rw [show n-1 = m*2+1 by omega, pow_succ, pow_mul]
        ring
      have h₂ : s^(n+1)*v^2 = s*(s^(m+1)*v)^2 := by
        rw [show n+1 = (m+1)*2+1 by omega, pow_succ, pow_mul]
        ring
      rw [← h₁, ← h₂, hz]
    have hv : s^m = s^(m+1)*v := (Prod.mk.inj hp).2
    apply hnu
    refine isUnit_iff_dvd_one.mpr ⟨v, (IsLeftRegular.pow m hs) ?_⟩
    change s^m*1 = s^m*(s*v)
    rw [mul_one, ← mul_assoc, ← pow_succ, hv]

end RibbonSeat

namespace RibbonSeat

theorem jetDet {A : Type} [CommRing A] [CharP A 2]
    (M : Matrix (Fin 2) (Fin 2) (DualNumber A)) :
    let g : Matrix (Fin 2) (Fin 2) A := Matrix.of fun p h => TrivSqZeroExt.fst (M p h)
    let z : Matrix (Fin 2) (Fin 2) A := Matrix.of fun p h => TrivSqZeroExt.snd (M p h)
    let B := z * (!![g 1 1,g 0 1;g 1 0,g 0 0] : Matrix (Fin 2) (Fin 2) A)
    M.det = 1 ↔ g.det = 1 ∧ B 0 0 = B 1 1 := by
  intro g z B
  have hf : TrivSqZeroExt.fst M.det = g.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    rfl
  have hz : TrivSqZeroExt.snd M.det = B 0 0 - B 1 1 := by
    rw [Matrix.det_fin_two, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mul]
    simp [g, z, B, Matrix.mul_apply, Fin.sum_univ_two, CharTwo.sub_eq_add]
    ring
  rw [← sub_eq_zero (a := B 0 0), ← hf, ← hz]
  exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => TrivSqZeroExt.ext h.1 h.2⟩

theorem jetEquiv : (by
  classical
  exact
    ∀ (e r t q : ℕ), (q = 0 ∨ Odd q) →
      let n := 2*e + 2*r
      let j := if q = 0 then 0 else (r + 2^t - 1) / 2^t
      (∀ (A : Type) [CommRing A] [CharP A 2] (s a b : A),
        Function.Injective (fun x : A => s*x) → IsUnit b →
        Function.Bijective (fun p : A × A => p.1^2 + s*p.2^2) →
        let i := a^2 + s^(2*e+1)*b^2
        let V := Fin 5 → A
        let G := Matrix (Fin 2) (Fin 2) A
        let R := Matrix (Fin 2) (Fin 2) (DualNumber A)
        let Q := fun x u : A => x^2 + i*u^2
        let H := fun (v : V) (g : G) =>
          g.det = 1 ∧ s^r ∣ g 1 0 ∧ s^r ∣ (g 0 0)^(2^t*q)-1 ∧
          s^r ∣ v 0 ∧ s^r ∣ v 2 ∧ s^r ∣ v 3 ∧ s^r ∣ v 4
        let F := fun (v : V) (g : G) =>
          let B : G := !![v 4, Q (v 1) (v 0); Q (v 3) (v 2),v 4]
          Matrix.of fun p h : Fin 2 =>
            (TrivSqZeroExt.inl (g p h) : DualNumber A) + TrivSqZeroExt.inr ((B*g) p h)
        let cond := fun (d : ℕ) (x : A) =>
          ∃ u v : A, x = (s^d*u)^2 + s^(n+1)*v^2
        let jet := fun M : R =>
          let g : G := Matrix.of fun p h => TrivSqZeroExt.fst (M p h)
          let z : G := Matrix.of fun p h => TrivSqZeroExt.snd (M p h)
          let B := z * (!![g 1 1,g 0 1;g 1 0,g 0 0] : G)
          M.det = 1 ∧ s^r ∣ g 1 0 ∧ s^j ∣ (g 0 0)^q - 1 ∧
          s^r ∣ B 0 0 ∧ cond 0 (B 0 1) ∧ cond r (B 1 0)
        (∀ d : ℕ, d ≤ r → ∀ z : A, (cond d z ↔ ∃! p : A × A, s^d ∣ p.1 ∧ s^r ∣ p.2 ∧ Q p.1 p.2 = z)) →
        (∀ x : A, (s^r ∣ x^(2^t*q)-1 ↔ s^j ∣ x^q-1)) →
        (∀ M : R, (jet M ↔ ∃! p : V × G, H p.1 p.2 ∧ F p.1 p.2 = M)) ∧
        (∀ (v : V) (g : G), (H v g → jet (F v g))))) := by
  classical
  intro e r t q _ n j A _ _ s a b _ _ _ i V G R Q H F cond jet hQ hdiv
  let gp := fun M : R => (Matrix.of fun p h => TrivSqZeroExt.fst (M p h) : G)
  let zp := fun M : R => (Matrix.of fun p h => TrivSqZeroExt.snd (M p h) : G)
  let adj := fun g : G => (!![g 1 1,g 0 1;g 1 0,g 0 0] : G)
  let B := fun M : R => zp M * adj (gp M)
  let C := fun v : V => (!![v 4, Q (v 1) (v 0); Q (v 3) (v 2),v 4] : G)
  have hadj (g : G) : adj g = g.adjugate := by
    rw [Matrix.adjugate_fin_two, CharTwo.neg_eq, CharTwo.neg_eq]
  have hf (v : V) (g : G) : gp (F v g) = g := by
    apply Matrix.ext
    intro x y
    simp [gp, F]
  have hz (v : V) (g : G) : zp (F v g) = C v * g := by
    apply Matrix.ext
    intro x y
    simp [zp, F, C]
  have hB (v : V) (g : G) (hg : g.det = 1) : B (F v g) = C v := by
    dsimp only [B]
    rw [hf, hz, hadj, Matrix.mul_assoc, Matrix.mul_adjugate, hg, one_smul, Matrix.mul_one]
  have hd (M : R) : M.det = 1 ↔ (gp M).det = 1 ∧ B M 0 0 = B M 1 1 := jetDet M
  have good (v : V) (g : G) (hh : H v g) : jet (F v g) := by
    obtain ⟨hg, hg10, hg00, hv0, hv2, hv3, hv4⟩ := hh
    change (F v g).det = 1 ∧ s^r ∣ gp (F v g) 1 0 ∧ s^j ∣ (gp (F v g) 0 0)^q - 1 ∧
      s^r ∣ B (F v g) 0 0 ∧ cond 0 (B (F v g) 0 1) ∧ cond r (B (F v g) 1 0)
    rw [hd, hf, hB v g hg]
    refine ⟨⟨hg, rfl⟩, hg10, (hdiv _).mp hg00, hv4, ?_, ?_⟩
    · change cond 0 (Q (v 1) (v 0))
      obtain ⟨u, hu⟩ := hv0
      refine ⟨v 1 + a * v 0, b * u, ?_⟩
      dsimp only [Q, i, n]
      rw [hu, pow_zero, one_mul, CharTwo.add_sq]
      ring
    · change cond r (Q (v 3) (v 2))
      obtain ⟨u, hu⟩ := hv2
      obtain ⟨w, hw⟩ := hv3
      refine ⟨w + a * u, b * u, ?_⟩
      dsimp only [Q, i, n]
      rw [hu, hw, mul_add, CharTwo.add_sq]
      ring
  refine ⟨?_, good⟩
  intro M
  constructor
  · rintro ⟨hm, hg10, hg00, hv4, h01, h10⟩
    obtain ⟨hg, hdiag⟩ := (hd M).mp hm
    obtain ⟨x, hx, ux⟩ := (hQ 0 (Nat.zero_le _) (B M 0 1)).mp h01
    obtain ⟨y, hy, uy⟩ := (hQ r le_rfl (B M 1 0)).mp h10
    let v : V := ![x.2, x.1, y.2, y.1, B M 0 0]
    have hC : C v = B M := by
      apply Matrix.ext
      intro p h
      fin_cases p <;> fin_cases h
      · rfl
      · exact hx.2.2
      · exact hy.2.2
      · exact hdiag
    have he : F v (gp M) = M := by
      have hZ : zp (F v (gp M)) = zp M := by
        rw [hz, hC]
        dsimp only [B]
        rw [hadj, Matrix.mul_assoc, Matrix.adjugate_mul, hg, one_smul, Matrix.mul_one]
      apply Matrix.ext
      intro p h
      exact TrivSqZeroExt.ext
        (congrArg (fun m : G => m p h) (hf v (gp M))) (congrArg (fun m : G => m p h) hZ)
    refine ⟨(v, gp M), ⟨⟨hg, hg10, (hdiv _).mpr hg00, hx.2.1, hy.2.1, hy.1, hv4⟩, he⟩, ?_⟩
    rintro ⟨w, k⟩ ⟨⟨hk, _, _, hw0, hw2, hw3, _⟩, hw⟩
    have heq : k = gp M := (hf w k).symm.trans (congrArg gp hw)
    have hCw : C w = B M := (hB w k hk).symm.trans (congrArg B hw)
    have hu : (w 1, w 0) = x :=
      ux (w 1, w 0) ⟨by simp, hw0, congrArg (fun m : G => m 0 1) hCw⟩
    have hv : (w 3, w 2) = y :=
      uy (w 3, w 2) ⟨hw3, hw2, congrArg (fun m : G => m 1 0) hCw⟩
    refine Prod.ext ?_ heq
    change w = v
    funext p
    fin_cases p
    · exact congrArg Prod.snd hu
    · exact congrArg Prod.fst hu
    · exact congrArg Prod.snd hv
    · exact congrArg Prod.fst hv
    · exact congrArg (fun m : G => m 0 0) hCw
  · rintro ⟨⟨v, g⟩, ⟨hh, rfl⟩, _⟩
    exact good v g hh

end RibbonSeat

namespace RibbonSeat

theorem closed : (by
  classical
  exact
    ∀ (e r t q : ℕ), (q = 0 ∨ Odd q) →
      let n := 2*e + 2*r
      let j := if q = 0 then 0 else (r + 2^t - 1) / 2^t
      (∀ (A : Type) [CommRing A] [CharP A 2] (s a b : A),
        Function.Injective (fun x : A => s*x) → IsUnit b →
        Function.Bijective (fun p : A × A => p.1^2 + s*p.2^2) →
        let i := a^2 + s^(2*e+1)*b^2
        let V := Fin 5 → A
        let G := Matrix (Fin 2) (Fin 2) A
        let R := Matrix (Fin 2) (Fin 2) (DualNumber A)
        let Q := fun x u : A => x^2 + i*u^2
        let H := fun (v : V) (g : G) =>
          g.det = 1 ∧ s^r ∣ g 1 0 ∧ s^r ∣ (g 0 0)^(2^t*q)-1 ∧
          s^r ∣ v 0 ∧ s^r ∣ v 2 ∧ s^r ∣ v 3 ∧ s^r ∣ v 4
        let F := fun (v : V) (g : G) =>
          let B : G := !![v 4, Q (v 1) (v 0); Q (v 3) (v 2),v 4]
          Matrix.of fun p h : Fin 2 =>
            (TrivSqZeroExt.inl (g p h) : DualNumber A) + TrivSqZeroExt.inr ((B*g) p h)
        let cond := fun (d : ℕ) (x : A) =>
          ∃ u v : A, x = (s^d*u)^2 + s^(n+1)*v^2
        let jet := fun M : R =>
          let g : G := Matrix.of fun p h => TrivSqZeroExt.fst (M p h)
          let z : G := Matrix.of fun p h => TrivSqZeroExt.snd (M p h)
          let B := z * (!![g 1 1,g 0 1;g 1 0,g 0 0] : G)
          M.det = 1 ∧ s^r ∣ g 1 0 ∧ s^j ∣ (g 0 0)^q - 1 ∧
          s^r ∣ B 0 0 ∧ cond 0 (B 0 1) ∧ cond r (B 1 0)
        let act := fun (g : G) (w : V) =>
          ![g 0 0 * w 0 + g 0 1 * w 2, g 0 0 * w 1 + g 0 1 * w 3,
            g 1 0 * w 0 + g 1 1 * w 2, g 1 0 * w 1 + g 1 1 * w 3,
            w 4 + g 0 0 * g 1 0 * Q (w 1) (w 0) + g 0 1 * g 1 1 * Q (w 3) (w 2)]
        (∀ M : R, (jet M ↔ ∃! p : V × G, H p.1 p.2 ∧ F p.1 p.2 = M)) →
        (∀ (v : V) (g : G), (H v g → jet (F v g))) →
        (∀ (v w : V) (g h : G), g.det = 1 → h.det = 1 →
          (F v g).det = 1 ∧ F v g * F w h = F (v + act g w) (g * h)) →
        jet 1 ∧
        (∀ M N : R, (jet M → jet N → jet (M*N) ∧
          jet (!![M 1 1,M 0 1;M 1 0,M 0 0] : R))))) := by
  classical
  intro e r t q _ n j A _ _ s a b _ _ _ i V G R Q H F cond jet act he hj hl
  let gd := fun g : G => g.det = 1 ∧ s^r ∣ g 1 0 ∧ s^r ∣ (g 0 0)^(2^t*q) - 1
  let vv := fun v : V => s^r ∣ v 0 ∧ s^r ∣ v 2 ∧ s^r ∣ v 3 ∧ s^r ∣ v 4
  have hsep (v : V) (g : G) : H v g ↔ gd g ∧ vv v := by
    simp only [H, gd, vv, and_assoc]
  let m := 2^t*q
  have hm (g h : G) (hg : gd g) (hh : gd h) : gd (g*h) := by
    obtain ⟨hg, h1, h2⟩ := hg
    obtain ⟨hh, h3, h4⟩ := hh
    refine ⟨by rw [Matrix.det_mul, hg, hh, one_mul], ?_, ?_⟩
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h3 _)
    · have heq : s^r ∣ (g*h) 0 0 - g 0 0 * h 0 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, add_sub_cancel_left]
        exact dvd_mul_of_dvd_right h3 _
      have ha := heq.trans (sub_dvd_pow_sub_pow _ _ m)
      have hb := dvd_mul_of_dvd_left h2 ((h 0 0)^m)
      rw [mul_pow] at ha
      convert dvd_add ha (dvd_add hb h4) using 1
      dsimp only [m]
      ring
  have hi (g : G) (hg : gd g) : gd g.adjugate := by
    obtain ⟨hg, h1, h2⟩ := hg
    refine ⟨by rw [Matrix.det_adjugate, hg, one_pow], ?_, ?_⟩
    · simpa [Matrix.adjugate_fin_two] using h1
    · have heq : s^r ∣ g 0 0 * g 1 1 - 1 := by
        rw [← hg, Matrix.det_fin_two, sub_sub_cancel]
        exact dvd_mul_of_dvd_right h1 _
      have ha := heq.trans (sub_dvd_pow_sub_pow _ _ m)
      rw [mul_pow, one_pow] at ha
      have hb := dvd_mul_of_dvd_left h2 ((g 1 1)^m)
      rw [Matrix.adjugate_fin_two]
      change s^r ∣ (g 1 1)^m - 1
      convert dvd_sub ha hb using 1
      dsimp only [m]
      ring
  have hact (g : G) (w : V) (hg : gd g) (hw : vv w) : vv (act g w) := by
    obtain ⟨h0, h2, h3, h4⟩ := hw
    have hQ : s^r ∣ Q (w 3) (w 2) :=
      dvd_add (dvd_pow h3 (by decide : 2 ≠ 0))
        (dvd_mul_of_dvd_right (dvd_pow h2 (by decide : 2 ≠ 0)) _)
    refine ⟨dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h2 _),
      dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h2 _),
      dvd_add (dvd_mul_of_dvd_left hg.2.1 _) (dvd_mul_of_dvd_right h3 _),
      dvd_add (dvd_add h4 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hg.2.1 _) _))
        (dvd_mul_of_dvd_right hQ _)⟩
  have h0 : F 0 1 = 1 := by
    ext p h <;> fin_cases p <;> fin_cases h <;>
      simp [F, Q, V, G]
  refine ⟨h0 ▸ hj 0 1 (by simp [H, V, G]), ?_⟩
  intro M N hM hN
  obtain ⟨⟨v, g⟩, ⟨hv, rfl⟩, _⟩ := (he M).mp hM
  obtain ⟨⟨w, h⟩, ⟨hw, rfl⟩, _⟩ := (he N).mp hN
  obtain ⟨hg, hv'⟩ := (hsep v g).mp hv
  obtain ⟨hh, hw'⟩ := (hsep w h).mp hw
  change jet (F v g * F w h) ∧ _
  constructor
  · rw [(hl v w g h hg.1 hh.1).2]
    apply hj
    refine (hsep _ _).mpr ⟨hm g h hg hh, ?_⟩
    obtain ⟨h₀, h₂, h₃, h₄⟩ := hact g w hg hw'
    exact ⟨dvd_add hv'.1 h₀, dvd_add hv'.2.1 h₂,
      dvd_add hv'.2.2.1 h₃, dvd_add hv'.2.2.2 h₄⟩
  · let w' := act g.adjugate v
    have hgi := hi g hg
    have hin : jet (F w' g.adjugate) := hj _ _ ((hsep _ _).mpr
      ⟨hgi, hact _ _ hgi hv'⟩)
    have hh' : F w' g.adjugate * F v g = 1 := by
      rw [(hl w' v g.adjugate g hgi.1 hg.1).2, Matrix.adjugate_mul, hg.1, one_smul]
      have hww : w' + act g.adjugate v = 0 := by
        ext l
        exact CharTwo.add_self_eq_zero _
      rw [hww, h0]
    have ha : (F v g).adjugate = F w' g.adjugate := by
      calc
        (F v g).adjugate = (F w' g.adjugate * F v g) * (F v g).adjugate := by
          rw [hh', one_mul]
        _ = F w' g.adjugate := by
          rw [mul_assoc, Matrix.mul_adjugate, (hl v v g g hg.1 hg.1).1, one_smul, mul_one]
    rw [Matrix.adjugate_fin_two] at ha
    have hn (x : DualNumber A) : -x = x :=
      TrivSqZeroExt.ext (CharTwo.neg_eq _) (CharTwo.neg_eq _)
    rw [hn, hn] at ha
    rw [← ha] at hin
    exact hin

end RibbonSeat

namespace RibbonSeat

theorem nearby : (by
  classical
  exact
    ∀ (e r t q : ℕ), (q = 0 ∨ Odd q) →
      let n := 2*e + 2*r
      let j := if q = 0 then 0 else (r + 2^t - 1) / 2^t
      (∀ (A : Type) [CommRing A] [CharP A 2] (s a b : A),
        Function.Injective (fun x : A => s*x) → IsUnit b →
        Function.Bijective (fun p : A × A => p.1^2 + s*p.2^2) →
        let i := a^2 + s^(2*e+1)*b^2
        let V := Fin 5 → A
        let G := Matrix (Fin 2) (Fin 2) A
        let R := Matrix (Fin 2) (Fin 2) (DualNumber A)
        let Q := fun x u : A => x^2 + i*u^2
        let H := fun (v : V) (g : G) =>
          g.det = 1 ∧ s^r ∣ g 1 0 ∧ s^r ∣ (g 0 0)^(2^t*q)-1 ∧
          s^r ∣ v 0 ∧ s^r ∣ v 2 ∧ s^r ∣ v 3 ∧ s^r ∣ v 4
        let F := fun (v : V) (g : G) =>
          let B : G := !![v 4, Q (v 1) (v 0); Q (v 3) (v 2),v 4]
          Matrix.of fun p h : Fin 2 =>
            (TrivSqZeroExt.inl (g p h) : DualNumber A) + TrivSqZeroExt.inr ((B*g) p h)
        let cond := fun (d : ℕ) (x : A) =>
          ∃ u v : A, x = (s^d*u)^2 + s^(n+1)*v^2
        let jet := fun M : R =>
          let g : G := Matrix.of fun p h => TrivSqZeroExt.fst (M p h)
          let z : G := Matrix.of fun p h => TrivSqZeroExt.snd (M p h)
          let B := z * (!![g 1 1,g 0 1;g 1 0,g 0 0] : G)
          M.det = 1 ∧ s^r ∣ g 1 0 ∧ s^j ∣ (g 0 0)^q - 1 ∧
          s^r ∣ B 0 0 ∧ cond 0 (B 0 1) ∧ cond r (B 1 0)
        let near := fun (l : ℕ) (M N : R) =>
          ∀ p h, s^l ∣ TrivSqZeroExt.fst (M p h - N p h) ∧
                 s^l ∣ TrivSqZeroExt.snd (M p h - N p h)
        let _ := H
        let _ := F
        (∀ d : ℕ, d ≤ r → ∀ x y : A, s^n ∣ x-y → (cond d x ↔ cond d y)) →
        (0 < n → ¬ IsUnit s → ¬ cond 0 (s^(n-1))) →
        (∀ x : A, (s^r ∣ x^(2^t*q)-1 ↔ s^j ∣ x^q-1)) →
        jet 1 →
        (∀ l : ℕ, (¬IsUnit s →
          ((∀ M N : R, (M.det = 1 → N.det = 1 → near l M N →
            (jet M ↔ jet N))) ↔ n ≤ l))) ∧
        (n = 0 → ∀ M : R, (M.det = 1 → jet M)))) := by
  classical
  intro e r t q _ n j A _ _ s a b _ _ _ i V G R Q H F cond jet near _ _ hcond hshort hdiv h1
  let gp := fun M : R => (Matrix.of fun p h => TrivSqZeroExt.fst (M p h) : G)
  let zp := fun M : R => (Matrix.of fun p h => TrivSqZeroExt.snd (M p h) : G)
  let adj := fun g : G => (!![g 1 1,g 0 1;g 1 0,g 0 0] : G)
  let B := fun M : R => zp M * adj (gp M)
  have hrn : s^r ∣ s^n := pow_dvd_pow s (by dsimp only [n]; omega)
  have test (M : R) (hm : M.det = 1) :
      jet M ↔ s^r ∣ gp M 1 0 ∧ s^r ∣ (gp M 0 0)^(2^t*q)-1 ∧
        s^r ∣ B M 0 0 ∧ cond 0 (B M 0 1) ∧ cond r (B M 1 0) := by
    rw [hdiv]
    exact ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩
  have transfer (l : ℕ) (hl : n ≤ l) (M N : R)
      (hm : M.det = 1) (hn : N.det = 1) (hnear : near l M N) : jet M ↔ jet N := by
    have hnl := pow_dvd_pow s hl
    have hg (p h : Fin 2) : s^n ∣ gp M p h - gp N p h := hnl.trans (hnear p h).1
    have hz (p h : Fin 2) : s^n ∣ zp M p h - zp N p h := hnl.trans (hnear p h).2
    have ha (p h : Fin 2) : s^n ∣ adj (gp M) p h - adj (gp N) p h := by
      fin_cases p <;> fin_cases h
      · exact hg 1 1
      · exact hg 0 1
      · exact hg 1 0
      · exact hg 0 0
    have hB (p h : Fin 2) : s^n ∣ B M p h - B N p h := by
      simp only [B, Matrix.mul_apply, Fin.sum_univ_two]
      rw [add_sub_add_comm]
      exact dvd_add (dvd_mul_sub_mul (hz p 0) (ha 0 h)) (dvd_mul_sub_mul (hz p 1) (ha 1 h))
    have hp : s^r ∣ (gp M 0 0 ^ (2^t*q) - 1) - (gp N 0 0 ^ (2^t*q) - 1) := by
      rw [sub_sub_sub_cancel_right]
      exact (hrn.trans (hg 0 0)).trans (sub_dvd_pow_sub_pow _ _ _)
    rw [test M hm, test N hn, dvd_iff_dvd_of_dvd_sub (hrn.trans (hg 1 0)),
      dvd_iff_dvd_of_dvd_sub hp, dvd_iff_dvd_of_dvd_sub (hrn.trans (hB 0 0)),
      hcond 0 (Nat.zero_le _) _ _ (hB 0 1), hcond r le_rfl _ _ (hB 1 0)]
  constructor
  · intro l hs
    refine ⟨?_, transfer l⟩
    intro hall
    by_contra! hlt
    have hd : s^l ∣ s^(n-1) := pow_dvd_pow s (by omega)
    let M : R := !![1, TrivSqZeroExt.inr (s^(n-1)); 0, 1]
    have hm : M.det = 1 := by simp [M, Matrix.det_fin_two]
    have hnear : near l M 1 := by
      have hunit : (1 : R) = !![1,0;0,1] := Matrix.one_fin_two
      rw [hunit]
      intro p h
      fin_cases p <;> fin_cases h <;> simp [M, hd]
    have hj := (hall M 1 hm Matrix.det_one hnear).mpr h1
    have hx : B M 0 1 = s^(n-1) := by
      simp [B, gp, zp, M, adj, Matrix.mul_apply, Fin.sum_univ_two]
    apply hshort (by omega) hs
    rw [← hx]
    exact hj.2.2.2.2.1
  · intro hn M hm
    exact (transfer 0 hn.le M 1 hm Matrix.det_one (by intro p h; simp)).mpr h1

end RibbonSeat

namespace RibbonSeat

theorem sectionCoords (k : Type) [Field k] (n m : ℕ) (Z : Fin n → Prop)
    (e : Fin m → Fin n) (he : Function.Injective e)
    (hout : ∀ a : Fin m, ¬ Z (e a)) (hin : ∀ i, ¬ Z i → ∃ a, e a = i) :
    ∃ W : Submodule k (Fin n → k), (∀ x, x ∈ W ↔ ∀ i, Z i → x i = 0) ∧
      Module.finrank k W = m := by
  classical
  let W : Submodule k (Fin n → k) :=
    ⨅ i, ⨅ _ : Z i, LinearMap.ker (LinearMap.proj i : (Fin n → k) →ₗ[k] k)
  have hW (x : Fin n → k) : x ∈ W ↔ ∀ i, Z i → x i = 0 := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]
  let p := (LinearMap.funLeft k k e).comp W.subtype
  have hp : Function.Bijective p := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext i
      by_cases hi : Z i
      · exact ((hW x).mp x.property i hi).trans ((hW y).mp y.property i hi).symm
      · obtain ⟨a, rfl⟩ := hin i hi
        exact congrFun h a
    · intro y
      have hmem : Function.extend e y 0 ∈ W := by
        apply (hW _).mpr
        intro i hi
        exact Function.extend_apply' (f := e) y 0 i (by rintro ⟨a, rfl⟩; exact hout a hi)
      refine ⟨⟨_, hmem⟩, ?_⟩
      funext a
      exact he.extend_apply y 0 a
  refine ⟨W, hW, ?_⟩
  rw [(LinearEquiv.ofBijective p hp).finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem evenCoords (k : Type) [Field k] (n a m : ℕ) (hn : n = 2*m + 2*a) :
    ∃ W : Submodule k (Fin n → k),
      (∀ x, x ∈ W ↔ ∀ i : Fin n, Odd i.val ∨ i.val < 2*a → x i = 0) ∧
      Module.finrank k W = m := by
  let e (j : Fin m) : Fin n := ⟨2*j.val + 2*a, by omega⟩
  apply sectionCoords k n m _ e
  · intro i j hij
    have h : 2*i.val + 2*a = 2*j.val + 2*a := congrArg Fin.val hij
    exact Fin.ext (by omega)
  · intro j
    simp only [e, Nat.odd_iff]
    omega
  · intro i hi
    rw [Nat.odd_iff] at hi
    refine ⟨⟨i.val/2-a, by omega⟩, Fin.ext ?_⟩
    simp only [e]
    omega

theorem tailCoords (k : Type) [Field k] (n a : ℕ) (ha : a ≤ n) :
    ∃ W : Submodule k (Fin n → k),
      (∀ x, x ∈ W ↔ ∀ i : Fin n, i.val < a → x i = 0) ∧
      Module.finrank k W = n-a := by
  let e (j : Fin (n-a)) : Fin n := ⟨j.val + a, by omega⟩
  apply sectionCoords k n (n-a) _ e
  · intro i j hij
    have h : i.val + a = j.val + a := congrArg Fin.val hij
    exact Fin.ext (by omega)
  · intro j
    simp only [e]
    omega
  · intro i hi
    exact ⟨⟨i.val-a, by omega⟩, Fin.ext (Nat.sub_add_cancel (by omega : a ≤ i.val))⟩

theorem ceilTest (r d m : ℕ) (hd : 0 < d) :
    (r+d-1)/d ≤ m ↔ r ≤ d*m := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, Nat.mul_comm m d]
  omega

theorem powerDrop {k : Type} [Field k] [CharP k 2]
    (f : PowerSeries k) (r t q : ℕ) :
    (PowerSeries.X : PowerSeries k)^r ∣ f^(2^t*q)-1 ↔
      (PowerSeries.X : PowerSeries k)^((r+2^t-1)/2^t) ∣ f^q-1 := by
  let _ : CharP (PowerSeries k) 2 := by
    constructor
    intro m
    rw [← map_natCast (PowerSeries.C : k →+* PowerSeries k), ← map_zero PowerSeries.C,
      PowerSeries.C_injective.eq_iff]
    exact CharP.cast_eq_zero_iff k 2 m
  have hd : 0 < 2^t := by positivity
  have he : (f^q-1)^(2^t) = f^(2^t*q)-1 := by
    rw [sub_pow_char_pow, one_pow, ← pow_mul, Nat.mul_comm q]
  rw [← he]
  by_cases hz : f^q-1 = 0
  · simp [hz]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (f^q-1).order = (m : ℕ∞) :=
      ⟨_, (ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr hz)).symm⟩
    simp only [PowerSeries.X_pow_dvd_iff, ← PowerSeries.nat_le_order_iff,
      PowerSeries.order_pow, hm, nsmul_eq_mul, ← Nat.cast_mul]
    exact_mod_cast (ceilTest r (2^t) m hd).symm

theorem oddSimple {k : Type} [Field k] [CharP k 2] (q : ℕ) (ho : Odd q)
    (z : k) (hz : z^q = 1) : (q : k) * z^(q-1) ≠ 0 := by
  have hq : (q : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k 2]
    rw [Nat.odd_iff] at ho
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have hz' : z ≠ 0 := by
    intro he
    rw [he, zero_pow ho.pos.ne'] at hz
    exact zero_ne_one hz
  exact mul_ne_zero hq (pow_ne_zero _ hz')

theorem constantRoot {k : Type} [Field k] [CharP k 2]
    (f : PowerSeries k) (j q : ℕ) (hj : 0 < j) (ho : Odd q) :
    (PowerSeries.X : PowerSeries k)^j ∣ f^q-1 ↔
      ∃! z : k, z^q = 1 ∧ (PowerSeries.X : PowerSeries k)^j ∣ f-PowerSeries.C z := by
  let S (z : k) := ∑ i ∈ Finset.range q, f^i * (PowerSeries.C z)^(q-1-i)
  have hgeom (z : k) (hz : z^q = 1) : S z * (f-PowerSeries.C z) = f^q-1 := by
    unfold S
    rw [geom_sum₂_mul, ← map_pow, hz, map_one]
  have hc {u : PowerSeries k} (hu : (PowerSeries.X : PowerSeries k)^j ∣ u) :
      PowerSeries.constantCoeff u = 0 :=
    PowerSeries.X_dvd_iff.mp (dvd_trans (dvd_pow_self _ hj.ne') hu)
  constructor
  · intro h
    have hz : f.constantCoeff^q = 1 := by
      simpa only [map_sub, map_pow, map_one, sub_eq_zero] using hc h
    have hs : IsUnit (S f.constantCoeff) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      simp only [S, map_sum, map_mul, map_pow, PowerSeries.constantCoeff_C, geom_sum₂_self]
      exact oddSimple q ho _ hz
    refine ⟨f.constantCoeff, ⟨hz, hs.dvd_mul_left.mp ?_⟩, ?_⟩
    · rwa [hgeom _ hz]
    · intro z h'
      have hu := hc h'.2
      rw [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hu
      exact hu.symm
  · rintro ⟨z, ⟨hz, hd⟩, _⟩
    rw [← hgeom z hz]
    exact dvd_mul_of_dvd_right hd _

theorem series : (by
  classical
  exact
    ∀ (e r t q : ℕ), (q = 0 ∨ Odd q) →
      let n := 2*e + 2*r
      let j := if q = 0 then 0 else (r + 2^t - 1) / 2^t
      (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
        let J := Fin n → k
        let tr := fun (f : PowerSeries k) (i : Fin n) => PowerSeries.coeff i.val f
        let s := (PowerSeries.X : PowerSeries k)
        let roots := {z : k | z^q = 1}
        ∃ P N R D : Submodule k J,
          (∀ x : J,
            (x ∈ P ↔ ∀ i : Fin n, (Odd i.val → x i = 0)) ∧
            (x ∈ N ↔ ∀ i : Fin n, (Odd i.val ∨ i.val < 2*r → x i = 0)) ∧
            (x ∈ R ↔ ∀ i : Fin n, (i.val < r → x i = 0)) ∧
            (x ∈ D ↔ ∀ i : Fin n, (i.val < j → x i = 0))) ∧
          (∀ f : PowerSeries k, (IsUnit f →
            (s^r ∣ f^(2^t*q) - 1 ↔
              if j = 0 then True
              else ∃! z : k, z ∈ roots ∧ tr (f - PowerSeries.C z) ∈ D))) ∧
          (0 < j → roots.Finite ∧ ∀ z ∈ roots, (q : k)*z^(q-1) ≠ 0) ∧
          Module.finrank k ↥P + Module.finrank k ↥N +
            2*Module.finrank k ↥R + Module.finrank k ↥D +
            n + (2*e + 5*r + j) = 6*n)) := by
  classical
  intro e r t q hq n j k _ _ _ J tr s roots
  have hjr : j ≤ r := by
    unfold j
    split
    · exact Nat.zero_le _
    · have hd : 0 < 2^t := by positivity
      exact (ceilTest r _ _ hd).mpr (Nat.le_mul_of_pos_left r hd)
  have hr : r ≤ n := by dsimp [n]; omega
  have hjn := le_trans hjr hr
  obtain ⟨P, hP, dP⟩ := evenCoords k n 0 (e+r) (by dsimp [n]; omega)
  obtain ⟨N, hN, dN⟩ := evenCoords k n r e rfl
  obtain ⟨R, hR, dR⟩ := tailCoords k n r hr
  obtain ⟨D, hD, dD⟩ := tailCoords k n j hjn
  have hdvd (f : PowerSeries k) : tr f ∈ D ↔ s^j ∣ f := by
    rw [hD, PowerSeries.X_pow_dvd_iff]
    constructor
    · intro h i hi
      exact h ⟨i, lt_of_lt_of_le hi hjn⟩ hi
    · intro h i hi
      exact h i.val hi
  refine ⟨P, N, R, D, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨by simpa using hP x, hN x, hR x, hD x⟩
  · intro f _
    by_cases h : q = 0
    · have hj : j = 0 := ite_eq_left h
      simp [h, hj]
    · have hj : j = (r+2^t-1)/2^t := ite_eq_right h
      change (PowerSeries.X : PowerSeries k)^r ∣ f^(2^t*q)-1 ↔ _
      rw [powerDrop, ← hj]
      by_cases hzero : j = 0
      · simp [hzero]
      · rw [ite_eq_right hzero, constantRoot f j q (Nat.pos_of_ne_zero hzero) (hq.resolve_left h)]
        simp only [hdvd, roots, Set.mem_ofPred_eq, s]
  · intro hj
    have h : q ≠ 0 := by
      intro he
      exact hj.ne' (ite_eq_left he : j = 0)
    have ho := hq.resolve_left h
    refine ⟨(Polynomial.nthRootsFinset q (1 : k)).finite_toSet.subset ?_, ?_⟩
    · intro z hz
      exact (Polynomial.mem_nthRootsFinset ho.pos 1).mpr hz
    · intro z hz
      exact oddSimple q ho z hz
  · rw [dP, dN, dR, dD]
    dsimp [n] at *
    omega

end RibbonSeat

namespace RibbonSeat

theorem cech : (by
  classical
  exact
      (∀ (A B : Fin 3 → Type*) [∀ i, Group (A i)] [∀ i, Group (B i)]
        (f : ∀ i, A i →* B i)
        (p : Fin 2 → (A 0 →* A 1)) (q' : Fin 2 → (B 0 →* B 1))
        (u : Fin 3 → (A 1 →* A 2)) (v : Fin 3 → (B 1 →* B 2)),
        (∀ i, Function.Bijective (f i)) →
        (∀ i x, f 1 (p i x) = q' i (f 0 x)) →
        (∀ i x, f 2 (u i x) = v i (f 1 x)) →
        (∀ z : B 1, (v 2 z * v 0 z = v 1 z →
          ∃! y : A 1, u 2 y * u 0 y = u 1 y ∧ f 1 y = z)) ∧
        ∀ x y : A 1, ∀ b : B 0,
          (q' 0 b * f 1 x = f 1 y * q' 1 b ↔
            ∃! a : A 0, f 0 a = b ∧ p 0 a * x = y * p 1 a))) := by
  intro A B _ _ f p q u v hf hp hu
  constructor
  · intro z hz
    obtain ⟨y, rfl⟩ := (hf 1).2 z
    refine ⟨y, ⟨(hf 2).1 ?_, rfl⟩, ?_⟩
    · rw [map_mul, hu, hu, hu]
      exact hz
    · exact fun t ht => (hf 1).1 ht.2
  · intro x y b
    obtain ⟨a, rfl⟩ := (hf 0).2 b
    constructor
    · intro h
      refine ⟨a, ⟨rfl, (hf 1).1 ?_⟩, fun c hc => (hf 0).1 hc.1⟩
      rw [map_mul, map_mul, hp, hp]
      exact h
    · rintro ⟨b, ⟨hb, h⟩, _⟩
      rw [← hb, ← hp, ← hp, ← map_mul, ← map_mul, h]

end RibbonSeat

theorem Conjectures.LanglandsBridges.SplitRibbonJetLevelDescent : (by
  classical
  exact
    ∀ (e r t q : ℕ), (q = 0 ∨ Odd q) →
      let n := 2*e + 2*r
      let j := if q = 0 then 0 else (r + 2^t - 1) / 2^t
      (∀ (A : Type) [CommRing A] [CharP A 2] (s a b : A),
        Function.Injective (fun x : A => s*x) → IsUnit b →
        Function.Bijective (fun p : A × A => p.1^2 + s*p.2^2) →
        let i := a^2 + s^(2*e+1)*b^2
        let V := Fin 5 → A
        let G := Matrix (Fin 2) (Fin 2) A
        let R := Matrix (Fin 2) (Fin 2) (DualNumber A)
        let Q := fun x u : A => x^2 + i*u^2
        let H := fun (v : V) (g : G) =>
          g.det = 1 ∧ s^r ∣ g 1 0 ∧ s^r ∣ (g 0 0)^(2^t*q)-1 ∧
          s^r ∣ v 0 ∧ s^r ∣ v 2 ∧ s^r ∣ v 3 ∧ s^r ∣ v 4
        let F := fun (v : V) (g : G) =>
          let B : G := !![v 4, Q (v 1) (v 0); Q (v 3) (v 2),v 4]
          Matrix.of fun p h : Fin 2 =>
            (TrivSqZeroExt.inl (g p h) : DualNumber A) + TrivSqZeroExt.inr ((B*g) p h)
        let cond := fun (d : ℕ) (x : A) =>
          ∃ u v : A, x = (s^d*u)^2 + s^(n+1)*v^2
        let jet := fun M : R =>
          let g : G := Matrix.of fun p h => TrivSqZeroExt.fst (M p h)
          let z : G := Matrix.of fun p h => TrivSqZeroExt.snd (M p h)
          let B := z * (!![g 1 1,g 0 1;g 1 0,g 0 0] : G)
          M.det = 1 ∧ s^r ∣ g 1 0 ∧ s^j ∣ (g 0 0)^q - 1 ∧
          s^r ∣ B 0 0 ∧ cond 0 (B 0 1) ∧ cond r (B 1 0)
        let near := fun (l : ℕ) (M N : R) =>
          ∀ p h, s^l ∣ TrivSqZeroExt.fst (M p h - N p h) ∧
                 s^l ∣ TrivSqZeroExt.snd (M p h - N p h)
        (∀ M : R, (jet M ↔ ∃! p : V × G, H p.1 p.2 ∧ F p.1 p.2 = M)) ∧
        (∀ (v : V) (g : G), (H v g → jet (F v g))) ∧
        jet 1 ∧
        (∀ M N : R, (jet M → jet N → jet (M*N) ∧
          jet (!![M 1 1,M 0 1;M 1 0,M 0 0] : R))) ∧
        (∀ l : ℕ, (¬IsUnit s →
          ((∀ M N : R, (M.det = 1 → N.det = 1 → near l M N →
            (jet M ↔ jet N))) ↔ n ≤ l))) ∧
        (n = 0 → ∀ M : R, (M.det = 1 → jet M))) ∧
      (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
        let J := Fin n → k
        let tr := fun (f : PowerSeries k) (i : Fin n) => PowerSeries.coeff i.val f
        let s := (PowerSeries.X : PowerSeries k)
        let roots := {z : k | z^q = 1}
        ∃ P N R D : Submodule k J,
          (∀ x : J,
            (x ∈ P ↔ ∀ i : Fin n, (Odd i.val → x i = 0)) ∧
            (x ∈ N ↔ ∀ i : Fin n, (Odd i.val ∨ i.val < 2*r → x i = 0)) ∧
            (x ∈ R ↔ ∀ i : Fin n, (i.val < r → x i = 0)) ∧
            (x ∈ D ↔ ∀ i : Fin n, (i.val < j → x i = 0))) ∧
          (∀ f : PowerSeries k, (IsUnit f →
            (s^r ∣ f^(2^t*q) - 1 ↔
              if j = 0 then True
              else ∃! z : k, z ∈ roots ∧ tr (f - PowerSeries.C z) ∈ D))) ∧
          (0 < j → roots.Finite ∧ ∀ z ∈ roots, (q : k)*z^(q-1) ≠ 0) ∧
          Module.finrank k ↥P + Module.finrank k ↥N +
            2*Module.finrank k ↥R + Module.finrank k ↥D +
            n + (2*e + 5*r + j) = 6*n) ∧
      (∀ (A B : Fin 3 → Type*) [∀ i, Group (A i)] [∀ i, Group (B i)]
        (f : ∀ i, A i →* B i)
        (p : Fin 2 → (A 0 →* A 1)) (q' : Fin 2 → (B 0 →* B 1))
        (u : Fin 3 → (A 1 →* A 2)) (v : Fin 3 → (B 1 →* B 2)),
        (∀ i, Function.Bijective (f i)) →
        (∀ i x, f 1 (p i x) = q' i (f 0 x)) →
        (∀ i x, f 2 (u i x) = v i (f 1 x)) →
        (∀ z : B 1, (v 2 z * v 0 z = v 1 z →
          ∃! y : A 1, u 2 y * u 0 y = u 1 y ∧ f 1 y = z)) ∧
        ∀ x y : A 1, ∀ b : B 0,
          (q' 0 b * f 1 x = f 1 y * q' 1 b ↔
            ∃! a : A 0, f 0 a = b ∧ p 0 a * x = y * p 1 a))) := by
  classical
  intro e r t q hq n j
  refine ⟨?_, RibbonSeat.series e r t q hq, RibbonSeat.cech⟩
  intro A _ _ s a b hs hb hbij i V G R Q H F cond jet near
  obtain ⟨hQ, hp, hc, hm⟩ := RibbonSeat.ringFacts e r t q hq A s a b hs hb hbij
  obtain ⟨he, hj⟩ := RibbonSeat.jetEquiv e r t q hq A s a b hs hb hbij hQ hp
  have hD := (Conjectures.LanglandsBridges.D4ContactRadicalSplitting A i
    ![![1,0,0,0], ![0,-1,0,0], ![0,1,0,0], ![-1,0,0,0],
              ![0,0,1,0], ![0,0,-1,0], ![0,0,0,1], ![0,0,0,-1]] rfl).1
  obtain ⟨h1, hg⟩ := RibbonSeat.closed e r t q hq A s a b hs hb hbij he hj
    (fun v w g h hg hh => (hD v w g h hg hh).2.2)
  exact ⟨he, hj, h1, hg, RibbonSeat.nearby e r t q hq A s a b hs hb hbij hc hm hp h1⟩
