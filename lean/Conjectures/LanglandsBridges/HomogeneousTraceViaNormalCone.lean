import Mathlib

namespace HTNC
section
open Polynomial

lemma descend (F : Type) [Field F] [Fintype F] {K : Type} [Field K] [Algebra F K]
    (x : K) (hx : x^Fintype.card F = x) :
    ∃ c : F, algebraMap F K c = x := by
  let P : Polynomial F := X ^ Fintype.card F - X
  have hs : P.Splits := by
    rw [splits_iff_card_roots]
    unfold P
    rw [natDegree_X_pow_sub_X Fintype.one_lt_card,FiniteField.roots_X_pow_card_sub_X F,
      ← Finset.card_def,Finset.card_univ]
  have hr : (P.map (algebraMap F K)).IsRoot x := by
    simp [P,IsRoot.def,hx]
  exact hs.mem_range_of_isRoot (X_pow_sub_X_ne_zero Fintype.one_lt_card) hr

lemma good (F : Type) [Field F] [Fintype F] {K : Type} [Field K] [Algebra F K]
    [IsAlgClosed K] (d : ℕ) (hd : 0 < d) (a : K) (ha : a ^ d = 1) :
    ∃ (c : F) (b : K), c ≠ 0 ∧ b ≠ 0 ∧ algebraMap F K c * b^d = 1 ∧
      b ^ Fintype.card F = a ^ Fintype.card F * b := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have ha0 : a ≠ 0 := by
    intro h
    rw [h,zero_pow hd.ne'] at ha
    exact zero_ne_one ha
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (a^q) (Nat.sub_pos_of_lt hq)
  have hb0 : b ≠ 0 := by
    intro h
    rw [h,zero_pow (Nat.sub_pos_of_lt hq).ne'] at hb
    exact pow_ne_zero _ ha0 hb.symm
  have hbe : b ^ q = a ^ q * b := by rw [← hb,← pow_succ,Nat.sub_add_cancel hq.le]
  have hbd : ((b^d)⁻¹)^q = (b^d)⁻¹ := by
    rw [inv_pow,← pow_mul,Nat.mul_comm d q,pow_mul,hbe,mul_pow,
      ← pow_mul,Nat.mul_comm q d,pow_mul,ha,one_pow,one_mul]
  obtain ⟨c,hc⟩ := descend F _ hbd
  refine ⟨c,b,?_,hb0,?_,hbe⟩
  · intro h
    rw [h,map_zero] at hc
    exact inv_ne_zero (pow_ne_zero _ hb0) hc.symm
  · rw [hc,inv_mul_cancel₀ (pow_ne_zero _ hb0)]

lemma nofixed (K : Type) [Field K] [IsAlgClosed K] :
    ¬ ∃ z v : K, z*v = 1 ∧ ∀ s : Kˣ, (s:K)*z=z := by
  classical
  rintro ⟨z,v,hz,hs⟩
  obtain ⟨s,hn⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  have h : s*z=z := hs (Units.mk0 s hn.1)
  apply hn.2
  calc s = s * (z*v) := by rw [hz,mul_one]
       _ = 1 := by rw [← mul_assoc,h,hz]

lemma trace {E : Type} [Field E] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) E) (B : Matrix (Fin m) (Fin m) E)
    (he : ∃ e : (Fin n → E) ≃ₗ[E] (Fin m → E), ∀ v, e (A.mulVec v) = B.mulVec (e v)) :
    A.trace = B.trace := by
  obtain ⟨e,h⟩ := he
  have hc : e.conj A.toLin' = B.toLin' := by
    apply LinearMap.ext
    intro x
    change e (A.mulVec (e.symm x)) = B.mulVec x
    rw [h,e.apply_symm_apply]
  rw [← Matrix.trace_toLin'_eq,← Matrix.trace_toLin'_eq,← hc,LinearMap.trace_conj']

end
end HTNC

namespace HTNC
section
variable {F E Y : Type} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype Y]

lemma sum_const_off (g : F → E) (v : E) (h : ∀ z, z ≠ 0 → g z = v) :
    ∑ z, g z = g 0 + ((Fintype.card F:E)-1)*v := by
  calc
    _ = ∑ z : F, ((if z = 0 then g 0-v else 0)+v) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z = 0
      · subst z; simp
      · simp [hz,h z hz]
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,ite_eq_left (Finset.mem_univ _)]
      ring

omit [Fintype F] in
lemma orbitSum (f : Y → F) (act : Fˣ → Y ≃ Y) (P : Y → E) (c : F) (d : ℕ)
    (hact : ∀ z : Fˣ, ∀ y, f (act z y) = (z:F)^d * f y ∧ P (act z y) = P y)
    (τ : Y → F → F → E) (hτ : ∀ y z, f y = c*z^d → z ≠ 0 → τ y z 0 = P y)
    (z : F) (hz : z ≠ 0) :
    (∑ y, if f y = c*z^d then τ y z 0 else 0) = ∑ y, if f y = c then P y else 0 := by
  let u := Units.mk0 z hz
  rw [← Equiv.sum_comp (act u) (fun y => if f y = c*z^d then τ y z 0 else 0)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hi : f (act u y) = c*z^d ↔ f y = c := by
    rw [(hact u y).1,mul_comm c]
    change z^d * f y = z^d*c ↔ f y = c
    exact ⟨fun h => mul_left_cancel₀ (pow_ne_zero d hz) h,fun h => by rw [h]⟩
  by_cases hy : f y = c
  · simp only [ite_eq_left (hi.mpr hy),ite_eq_left hy,hτ _ _ (hi.mpr hy) hz,(hact u y).2]
  · simp only [ite_eq_right (hi.not.mpr hy),ite_eq_right hy]

omit [Fintype F] in
lemma measure [DecidableEq Y] (x : Y) (f : Y → F) (P R : Y → E) (μ : E)
    (hx : f x = 0) (hp : ∀ y, f y = 0 → P y = R y + if y = x then μ else 0) :
    (∑ y, if f y = 0 then P y else 0) = (∑ y, if f y = 0 then R y else 0) + μ := by
  calc
    _ = ∑ y, ((if f y = 0 then R y else 0) + (if y = x then μ else 0)) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : f y = 0
      · simp [hy,hp y hy]
      · have he : y ≠ x := fun h => hy (h.symm ▸ hx)
        simp [hy,he]
    _ = _ := by simp [Finset.sum_add_distrib]

end
end HTNC


theorem Conjectures.LanglandsBridges.HomogeneousTraceViaNormalCone : (by
  classical
  exact
    ∀ (F K E Y : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
      [IsAlgClosed K] [Field E] [CharZero E] [Fintype Y]
      (p d : ℕ) [Fact p.Prime] [CharP F p] [CharP K p]
      (a : K) (x : Y) (f : Y → F) (act : Fˣ → Y ≃ Y)
      (P R : Y → E) (μ : E),
      let q := Fintype.card F
      let good := fun (c : F) (b : K) =>
        c ≠ 0 ∧ b ≠ 0 ∧ algebraMap F K c * b^d = 1 ∧ b^q = a^q * b
      let S := fun c : F => ∑ y : Y, if f y = c then P y else 0
      0 < d → a^d = 1 → f x = 0 →
      (∀ z : Fˣ, ∀ y, f (act z y) = (z : F)^d * f y ∧ P (act z y) = P y) →
      (∀ y, (f y = 0 → P y = R y + if y = x then μ else 0)) →
      (∃ c b, good c b) ∧
      (p = 2 → d = 2 → good 1 1) ∧
      ∀ (c : F) (b : K), good c b →
        let M := Sigma (fun n : ℕ => Matrix (Fin n) (Fin n) E)
        let str := fun A : M × M => A.1.2.trace - A.2.2.trace
        let iso := fun A B : M => ∃ e : (Fin A.1 → E) ≃ₗ[E] (Fin B.1 → E),
          ∀ v, e (A.2.mulVec v) = B.2.mulVec (e v)
        ∀ (tot inf : Y → M × M) (H : M × M) (τ : Y → F → F → E),
          (∀ y, (f y = 0 →
            iso (tot y).1 (inf y).1 ∧ iso (tot y).2 (inf y).2)) →
          (∀ y, (f y = 0 → (∑ v : F, τ y 0 v) + str (inf y) = str (tot y))) →
          (∀ y v, (f y = 0 → v ≠ 0 → τ y 0 v = R y)) →
          (∀ y z, (f y = c * z^d → z ≠ 0 → τ y z 0 = P y)) →
          (∑ y : Y, ∑ z : F, if f y = c*z^d then τ y z 0 else 0) = str H →
          (0 < H.1.1 + H.2.1 →
            ∃ z v : K, z * v = 1 ∧ ∀ s : Kˣ, (s : K) * z = z) →
          (∀ y, (f y = 0 → τ y 0 0 = (1 - (q : E)) * R y)) ∧
          μ = S 0 - S c ∧ (μ ≠ 0 → ∃ y, P y ≠ 0)) := by
  classical
  intro F K E Y _ _ _ _ _ _ _ _ p d _ _ _ a x f act P R μ q good S hd ha hx hact hp
  refine ⟨HTNC.good F d hd a ha,?_,?_⟩
  · intro h2 hd2
    subst p d
    have he : a = 1 := (sq_eq_one_iff.mp ha).elim id
      (fun h => h.trans CharTwo.neg_one_eq_one)
    simp [good,he]
  intro c b _ M str iso tot inf H τ hi ht hv hz hsum hfix
  have hstr : str H = 0 := by
    have h : ¬ 0 < H.1.1 + H.2.1 := fun hpos => HTNC.nofixed K (hfix hpos)
    obtain ⟨⟨i,A⟩,⟨j,B⟩⟩ := H
    change ¬ 0 < i+j at h
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst i j
    change A.trace - B.trace = 0
    rw [Matrix.trace_eq_zero_of_isEmpty,Matrix.trace_eq_zero_of_isEmpty,sub_zero]
  have hτ (y : Y) (hy : f y = 0) : τ y 0 0 = (1-(q:E))*R y := by
    obtain ⟨h1,h2⟩ := hi y hy
    have hs : str (tot y) = str (inf y) :=
      congrArg₂ (· - ·) (HTNC.trace _ _ h1) (HTNC.trace _ _ h2)
    have ht' := ht y hy
    rw [hs,HTNC.sum_const_off (τ y 0) (R y) (fun v => hv y v hy)] at ht'
    unfold q
    linear_combination ht'
  let T := fun z : F => ∑ y : Y, if f y = c*z^d then τ y z 0 else 0
  let r := ∑ y : Y, if f y = 0 then R y else 0
  have ht0 : T 0 = (1-(q:E))*r := by
    unfold T r
    rw [zero_pow hd.ne',mul_zero,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : f y = 0
    · simp [hy,hτ y hy]
    · simp [hy]
  have htz (z : F) (hne : z ≠ 0) : T z = S c :=
    HTNC.orbitSum f act P c d hact τ hz z hne
  have hall : ∑ z, T z = 0 := Finset.sum_comm.trans (hsum.trans hstr)
  rw [HTNC.sum_const_off T (S c) htz,ht0] at hall
  have hne : (1:E) ≠ (Fintype.card F:E) := by
    exact_mod_cast (Fintype.one_lt_card (α:=F)).ne
  have hr : r = S c := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((1:E)-(Fintype.card F:E))*(r-S c) = 0 by
      unfold q at hall
      linear_combination hall)).resolve_left
    exact sub_ne_zero.mpr hne
  have hs0 : S 0 = r + μ := HTNC.measure x f P R μ hx hp
  have hμ : μ = S 0 - S c := by rw [hs0,hr,add_sub_cancel_left]
  refine ⟨hτ,hμ,?_⟩
  intro hn
  by_contra! h
  apply hn
  rw [hμ]
  simp [S,h]
