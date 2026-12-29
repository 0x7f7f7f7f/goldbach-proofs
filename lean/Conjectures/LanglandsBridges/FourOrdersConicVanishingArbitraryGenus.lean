import Mathlib

private theorem foRelation {A H M B : Type} [CommRing A] [AddCommGroup H]
    [AddCommGroup M] [Module A M] [AddCommGroup B]
    (R : H → B) (I J K : H → H)
    (h : ∃ (x y z a b c : A) (r : H →+ M) (out : M → B),
      x^2 = 0 ∧ y^2 = 0 ∧ z^2 = 0 ∧ y*z = 0 ∧ x*y + x*z = 0 ∧
      c^2 + 4*(x*a + y*b) = 0 ∧
      out 0 = 0 ∧ (∀ v, out ((x*y) • r v) = R v) ∧
      (∀ v, a • r v = -(z • r (K v)) - x • r (J v)) ∧
      (∀ v, b • r v = z • r (K v) - y • r (I v)) ∧
      (∀ v, c • r v = x • r (J v) + y • r (I v)))
    (v : H) : R (I (J v) + J (I v) + 4 • K v) = 0 := by
  obtain ⟨x,y,z,a,b,c,r,out,hx,hy,_,hyz,hxz,ht,h0,hR,ha,hb,hc⟩ := h
  have hxz' : x*z = -(x*y) := (neg_eq_of_add_eq_zero_right hxz).symm
  have hc2 : c^2 • r v = (x*y) • r (I (J v)) + (x*y) • r (J (I v)) := by
    rw [sq, mul_smul, hc, smul_add, smul_comm c x, smul_comm c y, hc, hc]
    simp only [smul_add, ← mul_smul, ← sq, hx, hy, mul_comm y x, zero_smul, zero_add, add_zero]
  have hab : (x*a + y*b) • r v = (x*y) • r (K v) := by
    rw [add_smul, mul_smul, mul_smul, ha, hb]
    simp only [smul_sub, smul_neg, ← mul_smul, ← sq, hx, hy, hxz', hyz, neg_smul,
      neg_neg, zero_smul, sub_zero, add_zero]
  have hzero : (c^2 + 4*(x*a + y*b)) • r v = 0 := by rw [ht, zero_smul]
  rw [add_smul, hc2, mul_smul (4:A), hab] at hzero
  rw [← hR, ← h0]
  apply congrArg out
  rw [map_add, map_add, map_nsmul, smul_add, smul_add, smul_comm (x*y) (4 : ℕ)]
  rw [← Nat.cast_smul_eq_nsmul A (4 : ℕ), Nat.cast_ofNat]
  exact hzero




private theorem foWeight {E : Type} [Field E] [CharZero E] (t : E)
    (h : ∃ p q m n : ℕ,
          let u := 2*p+4*q+3*m+2*n
          let v := 2*p+2*q+m
          let w := 2*q+m
          4*t + ((u^2+v^2+w^2+m^2+22*u+10*v+6*w+2*m : ℕ) : E) = 144) :
    t ≠ 6 := by
  rintro rfl
  obtain ⟨p,q,m,n,h⟩ := h
  let u := 2*p+4*q+3*m+2*n
  let v := 2*p+2*q+m
  let w := 2*q+m
  let a := u^2+v^2+w^2+m^2+22*u+10*v+6*w+2*m
  change 4 * (6 : E) + (a : E) = 144 at h
  have he : (a : E) = 120 := by linear_combination h
  have ha : a = 120 := by exact_mod_cast he
  unfold a u v w at ha
  have hp : p ≤ 1 := by omega
  have hq : q = 0 := by
    by_contra hq
    have hu : 0 < (2*p+4*q+3*m+2*n)^2 := pow_pos (by omega) _
    omega
  have hm : m ≤ 1 := by omega
  have hn : n ≤ 2 := by omega
  subst q
  interval_cases p <;> interval_cases m <;> interval_cases n <;> norm_num at ha



private abbrev foV (A : Type) := Fin 26 → A
private abbrev foH (T : Type) := foV (foV (foV T))
private def foTriangle (E : Type) [Field E] (A D : Type) [AddCommGroup A] [Module E A]
    [AddCommGroup D] [Module E D] : Prop :=
  ∃ (l : A →ₗ[E] foV A) (q : foV A →ₗ[E] D),
    LinearMap.ker q = LinearMap.range l ∧ Function.Surjective q

private theorem foLow {E A D : Type} [Field E]
    [AddCommGroup A] [Module E A] [FiniteDimensional E A]
    [AddCommGroup D] [Module E D] [FiniteDimensional E D]
    (h : foTriangle E A D) : 25 * Module.finrank E A ≤ Module.finrank E D := by
  obtain ⟨l, q, hk, hq⟩ := h
  have hh := q.finrank_range_add_finrank_ker
  rw [hk, LinearMap.range_eq_top.mpr hq, finrank_top] at hh
  have hl := LinearMap.finrank_range_le l
  simp [foV, Module.finrank_pi_fintype] at hh hl
  omega

private def foPart {T : Type} [AddCommGroup T] (v : Fin 13 → Fin 13 → Fin 26 → T) :
    foH T := fun a b c =>
  if h : a.val < 13 then
    if 13 ≤ b.val then v ⟨a.val, h⟩ ⟨b.val - 13, by omega⟩ c else 0
  else 0

private theorem foRank {E T B₁ B₂ B : Type} [Field E] [CharZero E]
    [AddCommGroup T] [Module E T] [FiniteDimensional E T]
    [AddCommGroup B₁] [Module E B₁] [FiniteDimensional E B₁]
    [AddCommGroup B₂] [Module E B₂] [FiniteDimensional E B₂]
    [AddCommGroup B] [Module E B] [FiniteDimensional E B]
    (R : foH T →ₗ[E] B) (h1 : foTriangle E T B₁) (h2 : foTriangle E B₁ B₂)
    (h3 : foTriangle E B₂ B) (hr : Function.Surjective R)
    (hc : ∀ v : foH T, R (fun a b c => v b c a) = R v) : ∀ v : T, v = 0 := by
  let J : (Fin 13 → Fin 13 → Fin 26 → T) →ₗ[E] LinearMap.ker R :=
    { toFun := fun v => ⟨foPart v - (fun a b c => foPart v b c a), by
        rw [LinearMap.mem_ker, map_sub, hc (foPart v), sub_self]⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        funext a b c
        simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply, foPart]
        split_ifs <;> (try simp only [Pi.add_apply]) <;> abel
      map_smul' := by
        intro r v
        apply Subtype.ext
        funext a b c
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, Pi.sub_apply, foPart, RingHom.id_apply]
        split_ifs <;> simp [smul_sub] }
  have hJ : Function.Injective J := by
    intro u v h
    funext a b c
    let i : Fin 26 := ⟨a.val, by omega⟩
    let j : Fin 26 := ⟨b.val + 13, by omega⟩
    have e := congrArg (fun w : LinearMap.ker R => w.val i j c) h
    have hi : i.val < 13 := a.isLt
    have hj : 13 ≤ j.val := Nat.le_add_left _ _
    change foPart u i j c - foPart u j c i = foPart v i j c - foPart v j c i at e
    simp only [foPart, dif_pos hi, if_pos hj, dif_neg (not_lt.mpr hj), sub_zero] at e
    simpa [i, j] using e
  have hdim := LinearMap.finrank_le_finrank_of_injective hJ
  have he := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hr, finrank_top] at he
  simp [foH, foV, Module.finrank_pi_fintype] at he hdim
  have h₁ := foLow h1
  have h₂ := foLow h2
  have h₃ := foLow h3
  have ht : Module.finrank E T = 0 := by omega
  haveI : Subsingleton T := Module.finrank_zero_iff.mp ht
  exact fun v => Subsingleton.elim _ _



private theorem foDiag {E H B : Type} [Field E] [CharZero E]
    [AddCommGroup H] [Module E H] [AddCommGroup B] [Module E B]
    (R : H →ₗ[E] B) (X : Fin 3 → Module.End E H)
    (h01 : ∀ v, R (X 0 (X 1 v) + X 1 (X 0 v) + 4 • X 2 v) = 0)
    (h12 : ∀ v, R (X 1 (X 2 v) + X 2 (X 1 v) + 4 • X 0 v) = 0)
    (h20 : ∀ v, R (X 2 (X 0 v) + X 0 (X 2 v) + 4 • X 1 v) = 0)
    (i : Fin 3) (t b : E) (v : H)
    (ht : (X 0 + X 1 + X 2) v = t • v) (hb : X i v = b • v) :
    (b + 2) * (t - b) = 0 ∨ R v = 0 := by
  let C := X 0 + X 1 + X 2
  have he : R (X i (C v) + C (X i v) - 2 • X i (X i v) + 4 • (C v - X i v)) = 0 := by
    have comb {x y : H} (hx : R x = 0) (hy : R y = 0) : R (x + y) = 0 := by
      rw [map_add,hx,hy,add_zero]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl
    · refine Eq.trans (congrArg R ?_) (comb (h01 v) (h20 v))
      simp only [C,LinearMap.add_apply,map_add]
      abel
    · refine Eq.trans (congrArg R ?_) (comb (h01 v) (h12 v))
      simp only [C,LinearMap.add_apply,map_add]
      abel
    · refine Eq.trans (congrArg R ?_) (comb (h12 v) (h20 v))
      simp only [C,LinearMap.add_apply,map_add]
      abel
  change C v = _ at ht
  simp only [ht,hb,map_smul] at he
  have h : (2 * ((b+2) * (t-b))) • R v = 0 := by
    rw [← map_smul]
    refine Eq.trans (congrArg R ?_) he
    module
  exact (smul_eq_zero.mp h).imp_left fun h0 =>
    (mul_eq_zero.mp h0).resolve_left (by norm_num)


open scoped Classical in
private theorem foSquare {E H B : Type} [Field E] [CharZero E]
    [AddCommGroup H] [Module E H] [AddCommGroup B] [Module E B]
    (R : H →ₗ[E] B) (X s : Fin 3 → Module.End E H)
    (diag : ∀ (i : Fin 3) (t b : E) (v : H), (X 0 + X 1 + X 2) v = t • v → X i v = b • v →
      (b + 2) * (t - b) = 0 ∨ R v = 0)
    (t : E) (ht : t ≠ 6)
    (hj : ∀ v, (X 0 + X 1 + X 2) v = t • v → ∀ i : Fin 3, v ∈ Submodule.span E
        {w : H | ∃ b : E, ((b = -2 ∨ b = 12 ∨ b = 24) ∨ b = 0 ∨ b = 6) ∧
          (X 0 + X 1 + X 2) w = t • w ∧ X i w = b • w ∧
          s i w = (if b = -2 ∨ b = 12 ∨ b = 24 then w else -w)})
    (v : H) (hv : (X 0 + X 1 + X 2) v = t • v) :
    R ((s 0 + s 1 + s 2) ((s 0 + s 1 + s 2) v)) = (9 : E) • R v := by
  let C := X 0 + X 1 + X 2
  let S := s 0 + s 1 + s 2
  let Q (i : Fin 3) : H →ₗ[E] B := if t = 0 then -R - R.comp (X i) else R
  have step (w : H) (hw : C w = t • w) (i : Fin 3) :
      C (s i w) = t • s i w ∧ R (s i w) = Q i w := by
    have hspan := hj w hw i
    clear hw
    induction hspan using Submodule.span_induction with
    | mem w h =>
      obtain ⟨b, hb, hc, hx, hs⟩ := h
      change C w = _ at hc
      rw [hs]
      constructor
      · split <;> simp [hc]
      · have hd := diag i t b w hc hx
        by_cases hz : t = 0
        · simp only [Q,if_pos hz,LinearMap.sub_apply,LinearMap.neg_apply,
            LinearMap.comp_apply,hx,map_smul]
          rw [hz] at hd
          rcases hb with (rfl|rfl|rfl)|rfl|rfl <;> norm_num at hd ⊢
          all_goals solve | module | simp [hd]
        · simp only [Q,if_neg hz]
          split
          · rfl
          · rename_i hn
            rcases hb with h|rfl|rfl
            · exact (hn h).elim
            · simp [hz] at hd
              simp [hd]
            · have hne : t - 6 ≠ 0 := sub_ne_zero.mpr ht
              have h8 : (6 : E) + 2 ≠ 0 := by norm_num
              have h0 := hd.resolve_left (mul_ne_zero h8 hne)
              simp [h0]
    | zero => simp
    | add x y _ _ h k =>
      simp only [map_add,h.1,k.1,h.2,k.2,smul_add,and_self]
    | smul a w _ h =>
      simp only [map_smul,h.1,h.2,smul_comm t a,and_self]
  have full (w : H) (hw : C w = t • w) :
      C (S w) = t • S w ∧ R (S w) = (if t = 0 then (-3 : E) else 3) • R w := by
    simp only [S,LinearMap.add_apply,map_add,smul_add,(step w hw 0).1,
      (step w hw 1).1,(step w hw 2).1,(step w hw 0).2,(step w hw 1).2,(step w hw 2).2]
    refine ⟨trivial,?_⟩
    by_cases hz : t = 0
    · have hh := congrArg R hw
      simp only [C,LinearMap.add_apply,map_add,hz,zero_smul,map_zero] at hh
      simp only [Q,if_pos hz,LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.comp_apply]
      linear_combination (norm := module) -hh
    · simp only [Q,if_neg hz]
      module
  obtain ⟨hs,hv'⟩ := full v hv
  change R (S (S v)) = _
  rw [(full (S v) hs).2,hv',smul_smul]
  split <;> norm_num


theorem Conjectures.LanglandsBridges.FourOrdersConicVanishingArbitraryGenus : (by
  classical
  exact
    ∀ (E T B₁ B₂ B : Type) [Field E] [CharZero E]
      (A M : Fin 3 → Type) [∀ i, CommRing (A i)]
      [∀ i, AddCommGroup (M i)] [∀ i, Module (A i) (M i)]
      [AddCommGroup T] [Module E T] [FiniteDimensional E T]
      [AddCommGroup B₁] [Module E B₁] [FiniteDimensional E B₁]
      [AddCommGroup B₂] [Module E B₂] [FiniteDimensional E B₂]
      [AddCommGroup B] [Module E B] [FiniteDimensional E B],
      let V := fun A : Type => Fin 26 → A
      let H := V (V (V T))
      let triangle := fun (A D : Type) [AddCommGroup A] [Module E A]
        [AddCommGroup D] [Module E D] =>
        ∃ (l : A →ₗ[E] V A) (q : V A →ₗ[E] D),
          LinearMap.ker q = LinearMap.range l ∧ Function.Surjective q
      ∀ (R : H →ₗ[E] B) (X s : Fin 3 → Module.End E H),
      let C := X 0 + X 1 + X 2
      let S := s 0 + s 1 + s 2
      let weight := fun t : E =>
        ∃ p q m n : ℕ,
          let u := 2*p+4*q+3*m+2*n
          let v := 2*p+2*q+m
          let w := 2*q+m
          4*t + ((u^2+v^2+w^2+m^2+22*u+10*v+6*w+2*m : ℕ) : E) = 144
      let even := fun t : E => t = -2 ∨ t = 12 ∨ t = 24
      let joint := fun (t : E) (i : Fin 3) (v : H) =>
        ∃ b : E, (even b ∨ b = 0 ∨ b = 6) ∧ C v = t • v ∧
          X i v = b • v ∧ s i v = (if even b then v else -v)
      let four := fun (i j k : Fin 3) =>
        ∃ (x y z a b c : A k) (r : H →+ M k) (out : M k → B),
          x^2 = 0 ∧ y^2 = 0 ∧ z^2 = 0 ∧ y*z = 0 ∧ x*y + x*z = 0 ∧
          c^2 + 4*(x*a + y*b) = 0 ∧
          out 0 = 0 ∧ (∀ v, out ((x*y) • r v) = R v) ∧
          (∀ v, a • r v = -(z • r (X k v)) - x • r (X j v)) ∧
          (∀ v, b • r v = z • r (X k v) - y • r (X i v)) ∧
          (∀ v, c • r v = x • r (X j v) + y • r (X i v))
      triangle T B₁ → triangle B₁ B₂ → triangle B₂ B →
      Function.Surjective R →
      (∀ v : H, ∀ a b c : Fin 26,
        (S (S v)) a b c = (3 : E) • (v a b c + v b c a + v c a b)) →
      (∀ v : H, ∃ (D : Finset E) (w : E → H),
        v = ∑ t ∈ D, w t ∧ (∀ t ∈ D, weight t ∧ C (w t) = t • w t)) →
      (∀ (t : E) (v : H), (C v = t • v → ∀ i : Fin 3,
        v ∈ Submodule.span E {w : H | joint t i w})) →
      four 0 1 2 → four 1 2 0 → four 2 0 1 →
      ∀ v : T, v = 0) := by
  classical
  intro E T B₁ B₂ B _ _ A M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V H triangle
    R X s C S weight even joint four h1 h2 h3 hr hs hw hj f0 f1 f2
  have diag := foDiag R X
    (foRelation (A := A 2) (M := M 2) R (X 0) (X 1) (X 2) f0)
    (foRelation (A := A 0) (M := M 0) R (X 1) (X 2) (X 0) f1)
    (foRelation (A := A 1) (M := M 1) R (X 2) (X 0) (X 1) f2)
  have sq (v : H) : R (S (S v)) = (9 : E) • R v := by
    obtain ⟨D,w,he,h⟩ := hw v
    rw [he,map_sum,map_sum,map_sum,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    exact foSquare R X s diag t (foWeight t (h t ht).1) (hj t) _ (h t ht).2
  refine foRank (B₁ := B₁) (B₂ := B₂) R h1 h2 h3 hr ?_
  intro v
  let u : H := fun a b c => v b c a
  have he : S (S u) = S (S v) := by
    funext a b c
    rw [hs,hs]
    dsimp only [u]
    congr 1
    abel
  have hz : (9 : E) • (R u - R v) = 0 := by
    rw [smul_sub,← sq,← sq,he,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))

