import Mathlib

open Polynomial in
private theorem ptDvd {R : Type} [CommRing R] [IsDomain R] (a b c x y z : R) :
    ((X ^ 3 - (C a + C b * X + C c * X ^ 2)) ∣ C x + C y * X + C z * X ^ 2 ↔
        x = 0 ∧ y = 0 ∧ z = 0) := by
  constructor
  · intro h
    have hd (u v w : R) : (C u + C v * X + C w * X ^ 2).natDegree < 3 := by
      compute_degree!
    have he := eq_zero_of_dvd_of_natDegree_lt h (by
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
      · exact hd x y z
      · rw [natDegree_X_pow]
        exact hd a b c)
    have hc (n : ℕ) := congrArg (fun p : Polynomial R => p.coeff n) he
    refine ⟨?_, ?_, ?_⟩
    · simpa [coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] using hc 0
    · simpa [coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] using hc 1
    · simpa [coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] using hc 2
  · rintro ⟨rfl,rfl,rfl⟩
    simp

private theorem ptFields : (by
  classical
  exact
    let B := fun (A : Type) [CommRing A] => Polynomial A
    let _C := fun (A : Type) [CommRing A] => Polynomial.C (R := A)
    let X := fun (A : Type) [CommRing A] => Polynomial.X (R := A)
    (∀ (k : Type) [Field k] (w u ε : k),
      (w^2+w+1 = 0 → u^3 = ε → w*u = u → ε = 0 ∨ (3 : k) = 0)) ∧
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
      let I := Ideal.span ({X k} : Set (B k))
      Module.finrank k (B k ⧸ I) = 1) := by
  intro B _C X
  constructor
  · intro k _ w u ε hw hu he
    by_cases h : u = 0
    · left
      rw [← hu, h]
      norm_num
    · right
      have hw1 : w = 1 := mul_right_cancel₀ h (he.trans (one_mul u).symm)
      rw [hw1] at hw
      linear_combination hw
  · intro k _ _ _ I
    exact (finrank_quotient_span_eq_natDegree (f := Polynomial.X (R := k))).trans
      Polynomial.natDegree_X

open Polynomial in
private theorem ptCoeffs {R : Type} [CommRing R] [IsDomain R]
    (a t x y u : R) (D Q : Polynomial R)
    (h : D = (X^3 - C t * (1-(2+C a)*X+(1+C a)*X^2)) * Q +
      (C x + C y * X + C u * X^2)) :
    (X^3 - C t * (1-(2+C a)*X+(1+C a)*X^2) ∣ D ↔ x = 0 ∧ y = 0 ∧ u = 0) := by
  rw [h, dvd_add_right (dvd_mul_right _ _)]
  convert ptDvd t (-(2+a)*t) ((1+a)*t) x y u using 2
  simp only [map_add, map_one, map_ofNat, map_mul, map_neg]
  ring

open Polynomial in
private theorem ptStrip {R : Type} [CommRing R] [IsDomain R]
    (a t : R) (ha : a^2+a+1=0) (D : Polynomial R) :
    (X^3 - C t * (1-(2+C a)*X+(1+C a)*X^2) ∣ (C a+X)^2 * D ↔
     X^3 - C t * (1-(2+C a)*X+(1+C a)*X^2) ∣ D) := by
  let F := X^3 - C t * (1-(2+C a)*X+(1+C a)*X^2)
  have hh : (C a)^2+C a+1=0 := by simpa using congrArg (C : R →+* Polynomial R) ha
  have hc : IsCoprime F (C a+X) := by
    refine ⟨-1, X^2-((C a+1)*C t+C a)*X+((1+C a)*C t+(C a)^2), ?_⟩
    dsimp [F]
    linear_combination (C a - 1 + C t - X * C t) * hh
  exact ⟨(show IsCoprime F ((C a+X)^2) from hc.pow_right).dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

private theorem ptEigenCoeffs {R : Type} [CommRing R] (a x y z : R)
    (ha : a^2 + a + 1 = 0) (i : Fin 3) :
    (x + y + z - a^i.val*x = 0 ∧ a*(y+2*z) - a^i.val*y = 0 ∧
      a^2*z - a^i.val*z = 0) ↔
      y = x*((i.val : R)*(a-1)) ∧ z = x*(if i = 2 then (a-1)^2 else 0) := by
  fin_cases i
  · norm_num
    constructor
    · rintro ⟨h₀,h₁,_⟩
      have hz : z = 0 := by
        linear_combination -a * h₁ + a * (a - 1) * h₀ + z * ha
      exact ⟨by linear_combination h₀ - hz, hz⟩
    · rintro ⟨rfl,rfl⟩
      simp
  · norm_num
    constructor
    · rintro ⟨h₀,h₁,h₂⟩
      have hz : z = 0 := by linear_combination -h₁ - h₂ + z * ha
      exact ⟨by linear_combination h₀ - hz, hz⟩
    · rintro ⟨rfl,rfl⟩
      constructor
      · ring
      · simp
  · norm_num
    constructor
    · rintro ⟨h₀,h₁⟩
      have hy : y = x*(2*(a-1)) := by
        linear_combination h₁ - 2*a*h₀ + (y-x*(2*(a-1)))*ha
      exact ⟨hy, by linear_combination h₀ - hy⟩
    · rintro ⟨rfl,rfl⟩
      constructor <;> ring

private theorem ptAffine : (by
  classical
  exact
    let B := fun (A : Type) [CommRing A] => Polynomial A
    let C := fun (A : Type) [CommRing A] => Polynomial.C (R := A)
    let X := fun (A : Type) [CommRing A] => Polynomial.X (R := A)
    (∀ (A : Type) [CommRing A] [IsDomain A] (w : A),
      w^2 + w + 1 = 0 →
      let R := B A
      let r := X R
      let z := C R (X A)
      let a := C R (C A w)
      let h := 1 + (a-1)*r
      let P := 1-(2+a)*r+(1+a)*r^2
      let F := r^3 - z*P
      let H := r^3-(2+a)*r^2+(1+a)*r-z
      let f := r*(r+a-1)
      let ev := fun (g : Fin 3 → R) y =>
        C R (g 0) + C R (g 1)*y + C R (g 2)*y^2
      let _fixed := fun (i : Fin 3) (g : Fin 3 → R) =>
        F ∣ (a+r)^(2*i.val) *
          (C R (g 0)*(a+r)^2 + C R (g 1)*r*(a+r) + C R (g 2)*r^2) -
            a^i.val * (a+r)^2 * ev g r
      let _basis := fun i : Fin 3 =>
        if w = 1 ∧ i = 2 then r*P else f^i.val
      (∀ (i : Fin 3) (g : Fin 3 → R),
        ((H ∣ a^(2*i.val)*ev g (a*r+1) - ev g r) ↔
          ∃! u : R, H ∣ ev g r - C R u * h^i.val)) ∧
      (∀ i : Fin 3, ∃ u v : R,
        H ∣ r^(4-i.val) - C R u - C R v*r -
          ((![((2+a)^2 - (1+a)),2+a,1] : Fin 3 → B R) i) * r^2))) := by
  intro B C X A _ _ w hw R r z a h P F H f ev _fixed _basis
  let b : R := C A w
  have hb : b^2 + b + 1 = 0 := by
    simpa only [b, map_add, map_zero, map_one, map_pow] using congrArg (C A) hw
  have ha : a^3 = 1 := by
    have hb₃ : b^3 = 1 := by linear_combination (b-1)*hb
    simpa only [a, b, map_one, map_pow] using congrArg (C R) hb₃
  have hH : H = r^3 - (C R (X A) + C R (-(1+b))*r + C R (2+b)*r^2) := by
    dsimp only [H, z, a, b]
    simp only [map_neg, map_add, map_one, map_ofNat]
    ring
  have hd (u v s : R) : H ∣ C R u + C R v*r + C R s*r^2 ↔
      u = 0 ∧ v = 0 ∧ s = 0 := by
    rw [hH]
    exact ptDvd (X A) (-(1+b)) (2+b) u v s
  constructor
  · intro i g
    have hai : a^i.val * a^(2*i.val) = 1 := by
      rw [← pow_add, show i.val + 2*i.val = 3*i.val from by omega, pow_mul, ha, one_pow]
    have hred : H ∣ a^(2*i.val)*ev g (a*r+1) - ev g r ↔
        H ∣ ev g (a*r+1) - a^i.val * ev g r := by
      constructor
      · intro he
        have hmul := dvd_mul_of_dvd_right he (a ^ i.val)
        rwa [mul_sub, ← mul_assoc, hai, one_mul] at hmul
      · intro he
        have hmul := dvd_mul_of_dvd_right he (a ^ (2*i.val))
        rwa [mul_sub, ← mul_assoc, mul_comm _ (a ^ i.val), hai, one_mul] at hmul
    let p : R := i.val * (b-1)
    let q : R := if i = 2 then (b-1)^2 else 0
    have hchar : H ∣ ev g (a*r+1) - a^i.val * ev g r ↔
        g 1 = g 0 * p ∧ g 2 = g 0 * q := by
      refine Iff.trans ?_ (ptEigenCoeffs b (g 0) (g 1) (g 2) hb i)
      rw [← hd]
      refine Iff.of_eq (congrArg (fun v => H ∣ v) ?_)
      dsimp only [ev, b, a]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    have he : h^i.val = 1 + C R p*r + C R q*r^2 := by
      fin_cases i <;> norm_num [h, p, q, a, b, map_ofNat]
      ring
    have hchar' (u : R) : H ∣ ev g r - C R u * h^i.val ↔
        g 0 = u ∧ g 1 = u*p ∧ g 2 = u*q := by
      rw [← sub_eq_zero, ← sub_eq_zero (a := g 1), ← sub_eq_zero (a := g 2), ← hd, he]
      refine Iff.of_eq (congrArg (fun v => H ∣ v) ?_)
      dsimp only [ev]
      simp only [map_sub, map_mul]
      ring
    rw [hred, hchar]
    constructor
    · intro hx
      exact ⟨g 0, (hchar' _).mpr ⟨rfl, hx⟩, fun u hu => ((hchar' u).mp hu).1.symm⟩
    · rintro ⟨u, hu, _⟩
      obtain ⟨rfl, hx⟩ := (hchar' u).mp hu
      exact hx
  · intro i
    fin_cases i
    · refine ⟨(2+b)*(X A), X A - (2+b)*(1+b), r+(2+a), ?_⟩
      norm_num [H, z, a, b, map_ofNat]
      ring
    · refine ⟨X A, -(1+b), 1, ?_⟩
      norm_num [H, z, a, b, map_ofNat]
      ring
    · refine ⟨0, 0, 0, ?_⟩
      norm_num

private theorem ptUnit {A : Type} [CommRing A] (r z P D : A)
    (hp : P = 1-r*D) (hz : r^3 = z*P) : IsUnit P := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨1 + r*D + (r*D)^2 + z*D^3, ?_⟩
  calc
    _ = (1-r*D) * (1 + r*D + (r*D)^2) + r^3*D^3 := by
      linear_combination (1 + r*D + (r*D)^2) * hp - D^3 * hz
    _ = 1 := by ring

private theorem ptCube {A : Type} [CommRing A] (w : A) (hw : w^2+w+1 = 0) :
    w^3 = 1 ∧ (w^2)^3 = 1 := by
  have hw3 : w^3 = 1 := by linear_combination (w-1)*hw
  exact ⟨hw3, by rw [← pow_mul, Nat.mul_comm, pow_mul, hw3, one_pow]⟩

private theorem ptTransitions : (by
  classical
  exact
    (∀ (A : Type) [CommRing A] (w ε : A), w^2+w+1 = 0 →
      let b := 1+w
      let d := 2+w
      let p := w-1
      let T := fun y : A => y^3-d*y^2+b*y
      let P := fun r : A => 1-d*r+b*r^2
      let f := fun r : A => r*(r+p)
      let h := fun y : A => 1+p*y
      let finite := fun y x : A => x^3 = h y*x + ε*T y
      let disc := fun r u : A => P r^2*u^3 = f r*u + ε
      let L := (!![d^2-b,d,1;d,1,0;1,0,0] : Matrix (Fin 3) (Fin 3) A)
      L.det = -1 ∧
      (∀ y x, T (w*y+1) = T y ∧ h y^3 = 1+p^3*T y ∧
        (finite y x → finite (w*y+1) (w^2*x) ∧
          (h y*x)^3 = (1+p^3*T y)*(h y*x+ε*T y) ∧
          ((w*y+1 = y ∧ w^2*x = x) → ε = 0))) ∧
      (∀ r u z, (r^3 = z*P r →
        IsUnit (P r) ∧ IsUnit (w+r) ∧
        (disc r u → (f r*u)^3 = z*(z+p^3)*(f r*u + ε)) ∧
        ∀ s : A, (s*(w+r) = r →
          let v := w^2*(w+r)^2*u
          s^3 = z*P s ∧ (disc r u → disc s v) ∧ f s*v = f r*u))) ∧
      (∀ y r u, (y*r = 1 → IsUnit (T y) →
        T y*r^3 = P r ∧
        (finite y (T y*r^2*u) ↔ disc r u) ∧
        h y*(T y*r^2*u) = T y*(f r*u) ∧
        ∀ s, (s*(w+r) = r → T (w*y+1)*s^2*(w^2*(w+r)^2*u) = w^2*(T y*r^2*u)))))) := by
  intro A _ w ε hw b d p T P f h finite disc L
  obtain ⟨hw3,hw6⟩ := ptCube w hw
  have hT (y : A) : T (w*y+1) = T y := by
    unfold T d b
    linear_combination y*(y-1)*(w*y-y+1)*hw
  have hh (y : A) : h y^3 = 1+p^3*T y := by
    unfold h T d b p
    linear_combination y*(w-1)*(w*y-w-y+2)*hw
  refine ⟨?_,?_,?_,?_⟩
  · simp [L, Matrix.det_fin_three]
  · intro y x
    refine ⟨hT y, hh y, ?_⟩
    intro hf
    unfold finite at hf ⊢
    refine ⟨?_, ?_, ?_⟩
    · have hshift : h (w*y+1) = w*h y := by unfold h p; ring
      rw [mul_pow, hw6, one_mul, hf, hshift, hT]
      congr 1
      calc
        _ = 1 * (h y * x) := (one_mul _).symm
        _ = w^3 * (h y * x) := by rw [hw3]
        _ = _ := by ring
    · rw [mul_pow, hh, hf]
    · rintro ⟨hy,hx⟩
      have hwx : w*x = x := by
        calc
          _ = w * (w^2*x) := by rw [hx]
          _ = w^3*x := by ring
          _ = x := by rw [hw3, one_mul]
      have hx0 : x = 0 := by linear_combination x*hy - y*hwx
      have hy0 : h y = 0 := by unfold h p; linear_combination hy
      have he : ε*T y = 0 := by simpa [hx0] using hf.symm
      have ht : 1 + p^3*T y = 0 := by rw [← hh, hy0]; simp
      linear_combination ε*ht - p^3*he
  · intro r u z hz
    let D := w+r
    have hp : IsUnit (P r) := ptUnit r z _ (d-b*r) (by unfold P; ring) hz
    have hd : IsUnit D := by
      have he : P r = D * (b*r-d-b*w) := by
        unfold P D b d
        linear_combination (w+1)*hw
      rw [he] at hp
      exact isUnit_of_mul_isUnit_left hp
    refine ⟨hp,hd,?_,?_⟩
    · intro hu
      have hfac : (r+p)^3 = r^3+p^3*P r := by
        unfold P d b p
        linear_combination -r*(w-1)*(r*w-2*r-w+1)*hw
      have he : f r^3 = z*(z+p^3)*P r^2 := by
        unfold f
        rw [mul_pow,hfac,hz]
        ring
      unfold disc at hu
      rw [mul_pow, he, mul_assoc, hu]
    intro s hs v
    change s*D = r at hs
    have hP : P s*D^3 = P r := by
      calc
        _ = D^3 - d*(s*D)*D^2 + b*(s*D)^2*D := by unfold P; ring
        _ = P r := by
          rw [hs]
          unfold P D d b
          linear_combination -(r-1)*(r+w-1)*hw
    have hf : f s*v = f r*u := by
      change f s*(w^2*D^2*u) = f r*u
      have haux : r+p*D = w*(r+p) := by unfold p D; ring
      calc
        _ = w^2*(s*D)*(s*D+p*D)*u := by unfold f; ring
        _ = w^3*(f r*u) := by rw [hs,haux]; unfold f; ring
        _ = f r*u := by rw [hw3,one_mul]
    refine ⟨?_,?_,hf⟩
    · apply (hd.pow 3).mul_left_inj.mp
      rw [← mul_pow, hs, hz, mul_assoc, hP]
    · intro hu
      unfold disc at hu ⊢
      rw [hf, ← hu]
      change P s^2*(w^2*D^2*u)^3 = P r^2*u^3
      calc
        _ = (P s*D^3)^2 * (w^2)^3 * u^3 := by ring
        _ = _ := by rw [hP,hw6,mul_one]
  · intro y r u hyr hunit
    have ht : T y*r^3 = P r := by
      calc
        _ = (y*r)^3 - d*r*(y*r)^2 + b*r^2*(y*r) := by unfold T; ring
        _ = _ := by rw [hyr]; unfold P; ring
    have hf : h y*(T y*r^2*u) = T y*(f r*u) := by
      calc
        _ = T y*(r*(r+p*(y*r))*u) := by unfold h; ring
        _ = _ := by rw [hyr,mul_one]
    refine ⟨ht, ?_, hf, ?_⟩
    · unfold finite disc
      have hc : (T y*r^2*u)^3 = T y * (P r^2*u^3) := by rw [← ht]; ring
      rw [hc,hf,mul_comm ε,← mul_add,hunit.mul_right_inj]
    · intro s hs
      rw [hT]
      calc
        _ = w^2 * (T y * (s*(w+r))^2 * u) := by ring
        _ = _ := by rw [hs]

open Polynomial in
private theorem ptCancelRoot {R : Type} [CommRing R] [IsDomain R]
    (F : Polynomial R) (b : R) (hb : F.eval b ≠ 0) (D : Polynomial R) :
    F ∣ (X - C b) * D ↔ F ∣ D := by
  constructor
  · rintro ⟨Q,hQ⟩
    have hd : X - C b ∣ F * Q := ⟨D,hQ.symm⟩
    have hn : ¬X - C b ∣ F := fun h => hb (dvd_iff_isRoot.mp h)
    obtain ⟨q,hq⟩ := ((prime_X_sub_C b).dvd_mul.mp hd).resolve_left hn
    refine ⟨q,mul_left_cancel₀ (X_sub_C_ne_zero b) ?_⟩
    rw [hQ, hq, mul_left_comm F]
  · exact fun h => dvd_mul_of_dvd_right h _

open Polynomial in
private theorem ptLowZero {A : Type} [CommRing A] [IsDomain A]
    (w : A) (hw : w^2+w+1=0) (x y u : Polynomial A) :
    let t := (X : Polynomial A)
    let a := C w
    let F := X^3 - C t * (1-(2+C a)*X+(1+C a)*X^2)
    (F ∣ (C x*(C a+X)^2 + C y*X*(C a+X) + C u*X^2) -
     (C a+X)^2 * (C x + C y*X + C u*X^2) ↔ y = 0 ∧ u = 0) := by
  intro t a F
  have ha : a^2+a+1=0 := by simpa [a] using congrArg (C : A →+* Polynomial A) hw
  have hb : a ≠ 0 := by
    intro h
    simp [h] at ha
  have h₀ : F.eval 0 ≠ 0 := by simp [F,t]
  have h₁ : F.eval (1-a) ≠ 0 := by
    have hp : 1-(2+a)*(1-a)+(1+a)*(1-a)^2=1 := by
      linear_combination (a-1)*ha
    have hn : (1-a)^3 ≠ t := by
      intro h
      have hh : ((1-a)^3).coeff 1 = (X : Polynomial A).coeff 1 := congrArg (fun p : Polynomial A => p.coeff 1) h
      rw [show (1-a)^3 = C ((1-w)^3) by simp [a]] at hh
      rw [coeff_C,coeff_X] at hh
      simp at hh
    simp only [F,eval_sub,eval_mul,eval_add,eval_pow,eval_C,eval_X,eval_one,eval_ofNat,hp,
      mul_one,sub_ne_zero]
    exact hn
  have e := ptCoeffs a t (y*a) (y+u*(1+a)) u
    (C y*(C a+X)+C u*X*(1+C a+X)) 0 (by
      simp only [map_mul,map_add,map_one]
      ring)
  rw [show (C x*(C a+X)^2 + C y*X*(C a+X) + C u*X^2) -
      (C a+X)^2 * (C x + C y*X + C u*X^2) =
      (X - C (0 : Polynomial A)) * ((X - C (1-a)) *
        (-(C y*(C a+X)+C u*X*(1+C a+X)))) by
          simp only [map_sub, map_one, map_zero]
          ring,
    ptCancelRoot _ _ h₀, ptCancelRoot _ _ h₁, dvd_neg, e]
  constructor
  · rintro ⟨h,_,hu⟩
    exact ⟨(mul_eq_zero.mp h).resolve_right hb, hu⟩
  · rintro ⟨rfl,rfl⟩
    simp

open Polynomial in
private theorem ptLowOne {R : Type} [CommRing R] [IsDomain R]
    (a t x y u : R) (ha : a^2+a+1=0) :
    let F := X^3 - C t * (1-(2+C a)*X+(1+C a)*X^2)
    (F ∣ (C a+X)^2 * (C x*(C a+X)^2 + C y*X*(C a+X) + C u*X^2) -
     C a * (C a+X)^2 * (C x + C y*X + C u*X^2) ↔ x = 0 ∧ y = (a-1)*u) := by
  intro F
  have e := ptCoeffs a t (x*(a^2-a)) (2*a*x) (x+y+(1-a)*u)
    ((C x*(C a+X)^2 + C y*X*(C a+X) + C u*X^2) -
      C a * (C x + C y*X + C u*X^2)) 0 (by
      simp only [map_mul,map_add,map_one,map_pow,map_ofNat,map_sub]
      ring)
  rw [mul_comm (C a) ((C a+X)^2), mul_assoc ((C a+X)^2) (C a), ← mul_sub,
    ptStrip a t ha, e]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have hx : x = 0 := by linear_combination x*ha - h₁ - h₂
    exact ⟨hx, by linear_combination h₃ - hx⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨zero_mul _,mul_zero _,by ring⟩

private theorem ptLow : (by
  classical
  exact
    let B := fun (A : Type) [CommRing A] => Polynomial A
    let C := fun (A : Type) [CommRing A] => Polynomial.C (R := A)
    let X := fun (A : Type) [CommRing A] => Polynomial.X (R := A)
    (∀ (A : Type) [CommRing A] [IsDomain A] (w : A),
      w^2 + w + 1 = 0 →
      let R := B A
      let r := X R
      let z := C R (X A)
      let a := C R (C A w)
      let _h := 1 + (a-1)*r
      let P := 1-(2+a)*r+(1+a)*r^2
      let F := r^3 - z*P
      let _H := r^3-(2+a)*r^2+(1+a)*r-z
      let f := r*(r+a-1)
      let ev := fun (g : Fin 3 → R) y =>
        C R (g 0) + C R (g 1)*y + C R (g 2)*y^2
      let fixed := fun (i : Fin 3) (g : Fin 3 → R) =>
        F ∣ (a+r)^(2*i.val) *
          (C R (g 0)*(a+r)^2 + C R (g 1)*r*(a+r) + C R (g 2)*r^2) -
            a^i.val * (a+r)^2 * ev g r
      let basis := fun i : Fin 3 =>
        if w = 1 ∧ i = 2 then r*P else f^i.val
      (∀ (i : Fin 3) (g : Fin 3 → R), i ≠ 2 →
        (fixed i g ↔ ∃! u : R, F ∣ ev g r - C R u * basis i)))) := by
  intro B C X A _ _ w hw R r z a _h P F _H f ev fixed basis i g hi
  have ha : (C A w)^2+C A w+1=0 := by
    simpa [C] using congrArg (Polynomial.C : A →+* Polynomial A) hw
  have hh : basis i = f^i.val := ite_eq_right fun h => hi h.2
  simp only [hh]
  fin_cases i
  · have he (v : R) : F ∣ ev g r - C R v * 1 ↔ g 0 = v ∧ g 1 = 0 ∧ g 2 = 0 := by
      rw [← sub_eq_zero]
      apply ptCoeffs (C A w) (X A) _ _ _ _ 0
      simp only [ev,r,C,X,map_sub]
      ring
    change fixed 0 g ↔ ∃! u : R, F ∣ ev g r - C R u * f^0
    have hh₀ : fixed 0 g ↔ g 1 = 0 ∧ g 2 = 0 := by
      simp only [fixed, Fin.val_zero, mul_zero, pow_zero, one_mul]
      exact ptLowZero w hw (g 0) (g 1) (g 2)
    simp only [pow_zero,he,hh₀]
    exact ⟨fun h => ⟨g 0, ⟨rfl,h⟩, fun _ hv => hv.1.symm⟩,fun h => h.exists.choose_spec.2⟩
  · have he (v : R) : F ∣ ev g r - C R v * f ↔
        g 0 = 0 ∧ g 1 = (C A w-1)*v ∧ g 2 = v := by
      rw [← sub_eq_zero (a := g 1), ← sub_eq_zero (a := g 2)]
      apply ptCoeffs (C A w) (X A) _ _ _ _ 0
      simp only [ev,f,a,r,C,X,map_sub,map_mul,map_one]
      ring
    change fixed 1 g ↔ ∃! u : R, F ∣ ev g r - C R u * f^1
    have hh₁ : fixed 1 g ↔ g 0 = 0 ∧ g 1 = (C A w-1)*g 2 := by
      simp only [fixed, Fin.val_one, mul_one, pow_one]
      exact ptLowOne (C A w) (X A) (g 0) (g 1) (g 2) ha
    simp only [pow_one,he,hh₁]
    constructor
    · exact fun h => ⟨g 2, ⟨h.1,h.2,rfl⟩, fun _ hv => hv.2.2.symm⟩
    · rintro ⟨v,⟨h₀,h₁,h₂⟩,_⟩
      exact ⟨h₀,h₂.symm ▸ h₁⟩
  · exact (hi rfl).elim

open Polynomial in
open scoped Classical in
private theorem ptSaturation {A : Type} [CommRing A] [IsDomain A] {w : A}
    (hw : w^2+w+1=0) (x y u : Polynomial A) :
    let a := C w
    let t := (X : Polynomial A)
    let p := (1+a)*t^2+2*(a-1)*t
    let q := -(2*a+1)*t^2+7*t
    let d := a*t^2-3*(a+2)*t-3*a
    let s := (2+a)*x+y
    (t*x = s*p ∧ t*y = s*q ∧ t*u = s*d) ↔
      ∃! v : Polynomial A, if w = 1 then
        (x = v*((1+a)*t) ∧ y = v*(1-(2+a)*(1+a)*t) ∧ u = v*(-(2+a)+(1+a)^2*t))
      else (x = v*p ∧ y = v*q ∧ u = v*d) := by
  intro a t p q d s
  have ht : t ≠ 0 := Polynomial.X_ne_zero
  have ha : a^2+a+1=0 := by
    simpa [a] using congrArg (Polynomial.C : A →+* Polynomial A) hw
  by_cases h : w = 1
  · simp only [h, ite_true]
    have ha1 : a = 1 := by simp [a,h]
    have h3 : (3 : Polynomial A) = 0 := by
      rw [ha1] at ha
      linear_combination ha
    let P := (1+a)*t
    let Q := 1-(2+a)*(1+a)*t
    let D := -(2+a)+(1+a)^2*t
    have hp : p = t*P := by unfold p P; rw [ha1]; ring
    have hq : q = t*Q := by
      unfold q Q
      rw [ha1]
      linear_combination (t^2+2*t)*h3
    have hd : d = t*D := by
      unfold d D
      rw [ha1]
      linear_combination -(t^2+2*t+1)*h3
    have hs (v : Polynomial A) (hx : x = v*P) (hy : y = v*Q) : s = v := by
      unfold s
      rw [hx,hy]
      unfold P Q
      ring
    change (t*x = s*p ∧ t*y = s*q ∧ t*u = s*d) ↔
      ∃! v, x = v*P ∧ y = v*Q ∧ u = v*D
    rw [hp,hq,hd]
    constructor
    · rintro ⟨hx,hy,hu⟩
      refine ⟨s, ⟨?_,?_,?_⟩, fun v hv => (hs v hv.1 hv.2.1).symm⟩
      · apply mul_left_cancel₀ ht
        rw [hx]; ring
      · apply mul_left_cancel₀ ht
        rw [hy]; ring
      · apply mul_left_cancel₀ ht
        rw [hu]; ring
    · rintro ⟨v,⟨hx,hy,hu⟩,_⟩
      rw [hs v hx hy, hx,hy,hu]
      exact ⟨by ring, by ring, by ring⟩
  · simp only [h, ite_false]
    have hpq : (2+a)*p+q = t := by
      unfold p q
      linear_combination (t^2+2*t)*ha
    have hs (v : Polynomial A) (hx : x = v*p) (hy : y = v*q) : s = t*v := by
      unfold s
      rw [hx,hy]
      linear_combination v*hpq
    constructor
    · rintro ⟨hx,hy,hu⟩
      have hd : Polynomial.eval 0 d = (w-1)^2 := by
        simp [d,t,a]
        linear_combination -hw
      have hne : Polynomial.eval 0 d ≠ 0 := hd.symm ▸ pow_ne_zero 2 (sub_ne_zero.mpr h)
      have hzero : Polynomial.eval 0 s = 0 := by
        have he := congrArg (Polynomial.eval 0) hu.symm
        rw [Polynomial.eval_mul, Polynomial.eval_mul,
          show Polynomial.eval 0 t = 0 from Polynomial.eval_X,zero_mul] at he
        exact (mul_eq_zero.mp he).resolve_right hne
      have hdiv : t ∣ s := Polynomial.X_dvd_iff.mpr
        ((Polynomial.coeff_zero_eq_eval_zero s).trans hzero)
      obtain ⟨v,hv⟩ := hdiv
      refine ⟨v, ⟨?_,?_,?_⟩, fun c hc =>
        mul_left_cancel₀ ht ((hs c hc.1 hc.2.1).symm.trans hv)⟩
      · apply mul_left_cancel₀ ht
        rw [hx,hv,mul_assoc]
      · apply mul_left_cancel₀ ht
        rw [hy,hv,mul_assoc]
      · apply mul_left_cancel₀ ht
        rw [hu,hv,mul_assoc]
    · rintro ⟨v,⟨hx,hy,hu⟩,_⟩
      rw [hs v hx hy, hx,hy,hu]
      exact ⟨by ring, by ring, by ring⟩

set_option maxHeartbeats 1200000 in
private theorem ptMatrix {R : Type} [CommRing R] [IsDomain R] (a t x y u : R)
    (ha : a^2+a+1=0) (ht : t ≠ 0) :
    let m := x+y+u
    let l := a*(4*x+3*y+2*u)+(1+a)*t*m
    let p := (1+a)*t^2+2*(a-1)*t
    let q := -(2*a+1)*t^2+7*t
    let d := a*t^2-3*(a+2)*t-3*a
    let s := (2+a)*x+y
    ((2*a+1)*x+t*l = 0 ∧
     4*x+(a+2)*y+t*(m-(a+2)*l) = 0 ∧
     -6*(a+1)*x-3*(a+1)*y+t*((1+a)*l-(2+a)*m) = 0) ↔
    (t*x = s*p ∧ t*y = s*q ∧ t*u = s*d) := by
  intro m l p q d s
  constructor
  · rintro ⟨h₀,h₁,_⟩
    have hg : (4+3*a)*x+(2+a)*y+t*m = 0 := by
      linear_combination h₁ + (2+a)*h₀ - 2*x*ha
    have hx : x = s*((1+a)*t+2*(a-1)) := by
      dsimp only [s, l, m] at *
      linear_combination h₀ - (2*a+(1+a)*t)*hg + (t+2)*(2*x+y)*ha
    have hy : y = s*(7-(2*a+1)*t) := by
      dsimp only [s] at *
      linear_combination -(2+a)*hx - (t+2)*((2+a)*x+y)*ha
    have hu : t*u = s*d := by
      dsimp only [s, d, m] at *
      linear_combination hg - (4+3*a+t)*hx - (2+a+t)*hy - (t+6)*((2+a)*x+y)*ha
    refine ⟨?_, ?_, hu⟩
    · dsimp only [p]
      linear_combination t*hx
    · dsimp only [q]
      linear_combination t*hy
  · rintro ⟨hx,hy,hu⟩
    dsimp only [l,m,p,q,d] at *
    refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ ht
    · linear_combination
        (2*a+1+t*(4*a+(1+a)*t))*hx + t*(3*a+(1+a)*t)*hy +
        t*(2*a+(1+a)*t)*hu - s*t*(t^2-t+2)*ha
    · linear_combination
        (4+t*(1-(a+2)*(4*a+(1+a)*t)))*hx +
        (a+2+t*(1-(a+2)*(3*a+(1+a)*t)))*hy +
        t*(1-(a+2)*(2*a+(1+a)*t))*hu +
        s*t*(a*t^2+a*t+6*a+2*t^2+t+6)*ha
    · linear_combination
        (-6*(a+1)+t*((1+a)*(4*a+(1+a)*t)-(a+2)))*hx +
        (-3*(a+1)+t*((1+a)*(3*a+(1+a)*t)-(a+2)))*hy +
        t*((1+a)*(2*a+(1+a)*t)-(a+2))*hu -
        s*t*(a*t^2+a*t+6*a+t^2+t+9)*ha

open Polynomial in
set_option maxHeartbeats 1400000 in
private theorem ptFourth {R : Type} [CommRing R] [IsDomain R]
    (a t x y u : R) (ha : a^2+a+1=0) (ht : t ≠ 0) :
    let p := (1+a)*t^2+2*(a-1)*t
    let q := -(2*a+1)*t^2+7*t
    let d := a*t^2-3*(a+2)*t-3*a
    let s := (2+a)*x+y
    (X^3 - C t * (1-(2+C a)*X+(1+C a)*X^2) ∣
      (C a+X)^4 * (C x*(C a+X)^2+C y*X*(C a+X)+C u*X^2) -
       (C a)^2*(C a+X)^2*(C x + C y*X+C u*X^2) ↔
     t*x = s*p ∧ t*y = s*q ∧ t*u = s*d) := by
  intro p q d s
  let m := x+y+u
  let l := a*(4*x+3*y+2*u)+(1+a)*t*m
  let D := (C a+X)^2*(C x*(C a+X)^2+C y*X*(C a+X)+C u*X^2) -
       (C a)^2*(C x + C y*X+C u*X^2)
  have h : (C a+X)^4 * (C x*(C a+X)^2+C y*X*(C a+X)+C u*X^2) -
       (C a)^2*(C a+X)^2*(C x + C y*X+C u*X^2) = (C a+X)^2*D := by
    dsimp [D]
    ring
  rw [h, ptStrip a t ha]
  refine Iff.trans (ptCoeffs a t ((2*a+1)*x+t*l)
    (4*x+(a+2)*y+t*(m-(a+2)*l))
    (-6*(a+1)*x-3*(a+1)*y+t*((1+a)*l-(2+a)*m))
    D (C l + X*C m) ?_) (ptMatrix a t x y u ha ht)
  have hh : (C a)^2+C a+1=0 := by simpa using congrArg (C : R →+* Polynomial R) ha
  dsimp only [D,l,m]
  simp only [map_sub, map_add, map_mul, map_one, map_ofNat, map_neg]
  linear_combination
    ((C a)^2*C x+4*C a*X*C x+C a*X*C y-C a*C x+6*X^2*C x+3*X^2*C y-
      4*X*C x-2*X*C y-C x)*hh

open Polynomial in
open scoped Classical in
set_option maxHeartbeats 900000 in
private theorem ptReduceGen {A : Type} [CommRing A] [IsDomain A] (w : A) (hw : w^2+w+1=0)
    (x y u v : Polynomial A) :
    let a := C w
    let t := (X : Polynomial A)
    let p := (1+a)*t^2+2*(a-1)*t
    let q := -(2*a+1)*t^2+7*t
    let d := a*t^2-3*(a+2)*t-3*a
    let P := 1-(2+C a)*X+(1+C a)*X^2
    let f := X*(X+C a-1)
    (X^3 - C t * P ∣ C x+C y*X+C u*X^2 - C v*(if w=1 then X*P else f^2) ↔
     if w = 1 then
        (x = v*((1+a)*t) ∧ y = v*(1-(2+a)*(1+a)*t) ∧ u = v*(-(2+a)+(1+a)^2*t))
      else (x = v*p ∧ y = v*q ∧ u = v*d)) := by
  intro a t p q d P f
  have ha : a^2+a+1=0 := by simpa [a] using congrArg (C : A →+* Polynomial A) hw
  have hh : (C a)^2+C a+1=0 := by simpa using congrArg (C : Polynomial A →+* Polynomial (Polynomial A)) ha
  by_cases h : w = 1
  · rw [ite_eq_left h, ite_eq_left h]
    refine Iff.trans (ptCoeffs a t (x-v*((1+a)*t)) (y-v*(1-(2+a)*(1+a)*t))
      (u-v*(-(2+a)+(1+a)^2*t)) _ (- C v * (1+C a)) ?_) ?_
    · dsimp only [P]
      simp only [map_sub, map_add, map_pow, map_mul, map_one, map_ofNat, map_neg]
      ring
    · simp only [sub_eq_zero]
  · rw [ite_eq_right h, ite_eq_right h]
    refine Iff.trans (ptCoeffs a t (x-v*p) (y-v*q) (u-v*d) _
      (- C v * ((C a+1)*C t+2*C a-2+X)) ?_) ?_
    · dsimp only [P, f, p, q, d]
      simp only [map_sub, map_add, map_pow, map_mul, map_one, map_ofNat, map_neg]
      linear_combination
        -C v * X * (X*(C t)^2+2*X*C t+X-(C t)^2-2*C t) * hh
    · simp only [sub_eq_zero]

private theorem ptDisc : (by
  classical
  exact
    let B := fun (A : Type) [CommRing A] => Polynomial A
    let C := fun (A : Type) [CommRing A] => Polynomial.C (R := A)
    let X := fun (A : Type) [CommRing A] => Polynomial.X (R := A)
    (∀ (A : Type) [CommRing A] [IsDomain A] (w : A),
      w^2 + w + 1 = 0 →
      let R := B A
      let r := X R
      let z := C R (X A)
      let a := C R (C A w)
      let _h := 1 + (a-1)*r
      let P := 1-(2+a)*r+(1+a)*r^2
      let F := r^3 - z*P
      let _H := r^3-(2+a)*r^2+(1+a)*r-z
      let f := r*(r+a-1)
      let ev := fun (g : Fin 3 → R) y =>
        C R (g 0) + C R (g 1)*y + C R (g 2)*y^2
      let fixed := fun (i : Fin 3) (g : Fin 3 → R) =>
        F ∣ (a+r)^(2*i.val) *
          (C R (g 0)*(a+r)^2 + C R (g 1)*r*(a+r) + C R (g 2)*r^2) -
            a^i.val * (a+r)^2 * ev g r
      let basis := fun i : Fin 3 =>
        if w = 1 ∧ i = 2 then r*P else f^i.val
      (∀ (i : Fin 3) (g : Fin 3 → R),
        (fixed i g ↔ ∃! u : R, F ∣ ev g r - C R u * basis i)) ∧
      (w = 1 → F ∣ f^2 - z*basis 2))) := by
  classical
  intro B C X A _ _ w hw R r z a _h P F _H f ev fixed basis
  have ah : (Polynomial.C w)^2 + Polynomial.C w + 1 = 0 := by
    simpa using congrArg (Polynomial.C : A →+* Polynomial A) hw
  have hb : basis 2 = (if w=1 then r*P else f^2) := by
    dsimp only [basis]
    simp
  constructor
  · intro i g
    by_cases hi : i = 2
    · subst i
      refine Iff.trans
        (ptFourth (Polynomial.C w) Polynomial.X (g 0) (g 1) (g 2) ah Polynomial.X_ne_zero)
        (Iff.trans (ptSaturation hw (g 0) (g 1) (g 2)) ?_)
      rw [hb]
      apply existsUnique_congr
      intro v
      exact (ptReduceGen w hw (g 0) (g 1) (g 2) v).symm
    · exact ptLow A w hw i g hi
  · intro hw1
    rw [hb, ite_eq_left hw1]
    have ha : a=1 := by simp [a,C,hw1]
    refine ⟨r, ?_⟩
    dsimp only [f,F]
    rw [ha]
    ring

theorem Conjectures.LanglandsBridges.ProjectiveTrialitySpecialInvariants : (by
  classical
  exact
    let B := fun (A : Type) [CommRing A] => Polynomial A
    let C := fun (A : Type) [CommRing A] => Polynomial.C (R := A)
    let X := fun (A : Type) [CommRing A] => Polynomial.X (R := A)
    (∀ (A : Type) [CommRing A] [IsDomain A] (w : A),
      w^2 + w + 1 = 0 →
      let R := B A
      let r := X R
      let z := C R (X A)
      let a := C R (C A w)
      let h := 1 + (a-1)*r
      let P := 1-(2+a)*r+(1+a)*r^2
      let F := r^3 - z*P
      let H := r^3-(2+a)*r^2+(1+a)*r-z
      let f := r*(r+a-1)
      let ev := fun (g : Fin 3 → R) y =>
        C R (g 0) + C R (g 1)*y + C R (g 2)*y^2
      let fixed := fun (i : Fin 3) (g : Fin 3 → R) =>
        F ∣ (a+r)^(2*i.val) *
          (C R (g 0)*(a+r)^2 + C R (g 1)*r*(a+r) + C R (g 2)*r^2) -
            a^i.val * (a+r)^2 * ev g r
      let basis := fun i : Fin 3 =>
        if w = 1 ∧ i = 2 then r*P else f^i.val
      (∀ (i : Fin 3) (g : Fin 3 → R),
        ((H ∣ a^(2*i.val)*ev g (a*r+1) - ev g r) ↔
          ∃! u : R, H ∣ ev g r - C R u * h^i.val)) ∧
      (∀ (i : Fin 3) (g : Fin 3 → R),
        (fixed i g ↔ ∃! u : R, F ∣ ev g r - C R u * basis i)) ∧
      (w = 1 → F ∣ f^2 - z*basis 2) ∧
      (∀ i : Fin 3, ∃ u v : R,
        H ∣ r^(4-i.val) - C R u - C R v*r -
          ((![((2+a)^2 - (1+a)),2+a,1] : Fin 3 → B R) i) * r^2)) ∧
    (∀ (A : Type) [CommRing A] (w ε : A), w^2+w+1 = 0 →
      let b := 1+w
      let d := 2+w
      let p := w-1
      let T := fun y : A => y^3-d*y^2+b*y
      let P := fun r : A => 1-d*r+b*r^2
      let f := fun r : A => r*(r+p)
      let h := fun y : A => 1+p*y
      let finite := fun y x : A => x^3 = h y*x + ε*T y
      let disc := fun r u : A => P r^2*u^3 = f r*u + ε
      let L := (!![d^2-b,d,1;d,1,0;1,0,0] : Matrix (Fin 3) (Fin 3) A)
      L.det = -1 ∧
      (∀ y x, T (w*y+1) = T y ∧ h y^3 = 1+p^3*T y ∧
        (finite y x → finite (w*y+1) (w^2*x) ∧
          (h y*x)^3 = (1+p^3*T y)*(h y*x+ε*T y) ∧
          ((w*y+1 = y ∧ w^2*x = x) → ε = 0))) ∧
      (∀ r u z, (r^3 = z*P r →
        IsUnit (P r) ∧ IsUnit (w+r) ∧
        (disc r u → (f r*u)^3 = z*(z+p^3)*(f r*u + ε)) ∧
        ∀ s : A, (s*(w+r) = r →
          let v := w^2*(w+r)^2*u
          s^3 = z*P s ∧ (disc r u → disc s v) ∧ f s*v = f r*u))) ∧
      (∀ y r u, (y*r = 1 → IsUnit (T y) →
        T y*r^3 = P r ∧
        (finite y (T y*r^2*u) ↔ disc r u) ∧
        h y*(T y*r^2*u) = T y*(f r*u) ∧
        ∀ s, (s*(w+r) = r → T (w*y+1)*s^2*(w^2*(w+r)^2*u) = w^2*(T y*r^2*u))))) ∧
    (∀ (k : Type) [Field k] (w u ε : k),
      (w^2+w+1 = 0 → u^3 = ε → w*u = u → ε = 0 ∨ (3 : k) = 0)) ∧
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
      let I := Ideal.span ({X k} : Set (B k))
      Module.finrank k (B k ⧸ I) = 1) := by
  classical
  intro B C X
  refine ⟨?_, ptTransitions, ptFields⟩
  intro A _ _ w hw R r z a h P F H f ev fixed basis
  obtain ⟨ha, hr⟩ := ptAffine A w hw
  obtain ⟨hd, hs⟩ := ptDisc A w hw
  exact ⟨ha, hd, hs, hr⟩
