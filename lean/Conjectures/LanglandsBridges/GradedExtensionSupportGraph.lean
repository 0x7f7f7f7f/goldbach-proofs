import Mathlib

private theorem gsDiff {R U I : Type} [CommRing R] [CommRing U]
    (f : R →+* U) (x y z : I → U) (t : U) (m : ℕ) (ht : t^(m+1)=0)
    (hx : ∀ i, t ∣ x i) (hy : ∀ i, t ∣ y i) (he : ∀ i, x i - y i = t^m * z i)
    (p : MvPolynomial I R) :
    MvPolynomial.eval₂ f x p - MvPolynomial.eval₂ f y p =
      MvPolynomial.eval₂ f (t^m • z) p - MvPolynomial.eval₂ f 0 p := by
  have kill (a b : U) (ha : t^m ∣ a) (hb : t ∣ b) : a*b=0 := by
    obtain ⟨c,rfl⟩ := ha
    obtain ⟨d,rfl⟩ := hb
    rw [show t^m*c*(t*d) = t^(m+1)*(c*d) by rw [pow_succ]; ring,ht,zero_mul]
  have go (q : MvPolynomial I R) :
      MvPolynomial.eval₂ f x q - MvPolynomial.eval₂ f y q =
        MvPolynomial.eval₂ f (t^m • z) q - MvPolynomial.eval₂ f 0 q ∧
      t^m ∣ MvPolynomial.eval₂ f (t^m • z) q - MvPolynomial.eval₂ f 0 q ∧
      t ∣ MvPolynomial.eval₂ f y q - MvPolynomial.eval₂ f 0 q := by
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq =>
      simp only [MvPolynomial.eval₂_add, add_sub_add_comm]
      exact ⟨congrArg₂ (· + ·) hp.1 hq.1,dvd_add hp.2.1 hq.2.1,dvd_add hp.2.2 hq.2.2⟩
    | mul_X q i ih =>
      simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,Pi.zero_apply,mul_zero,
        sub_zero,Pi.smul_apply,smul_eq_mul]
      refine ⟨?_,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,dvd_mul_of_dvd_right (hy i) _⟩
      let X := MvPolynomial.eval₂ f x q
      let Y := MvPolynomial.eval₂ f y q
      let Z := MvPolynomial.eval₂ f (t^m • z) q
      let W := MvPolynomial.eval₂ f 0 q
      have h : X-Y = Z-W := ih.1
      have h1 : (X-Y)*x i = 0 := kill _ _ (h.symm ▸ ih.2.1) (hx i)
      have h2 : (Z-W)*(x i-y i) = 0 := kill _ _ ih.2.1 (dvd_sub (hx i) (hy i))
      have h3 : (t^m*z i)*(Y-W) = 0 := kill _ _ (dvd_mul_right _ _) ih.2.2
      change X*x i - Y*y i = Z*(t^m*z i)
      calc
        _ = (X-Y)*x i + Y*(x i-y i) := by ring
        _ = Z*(t^m*z i) := by
          rw [h1,zero_add,he]
          rw [he] at h2
          linear_combination h3 - h2
  exact (go p).1

open Polynomial in
private theorem gsJet (S : Type) [CommRing S] (m : ℕ) :
    ∃ (U : Type) (_ : CommRing U) (g : S →+* U) (t : U),
      t^(m+1) = 0 ∧ Function.Injective (fun a => t^m * g a) := by
  let I : Ideal (Polynomial S) := Ideal.span {X^(m+1)}
  let π := Ideal.Quotient.mk I
  refine ⟨Polynomial S ⧸ I, inferInstance, π.comp C, π X, ?_, ?_⟩
  · rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  intro a b hab
  change π X ^ m * π (C a) = π X ^ m * π (C b) at hab
  rw [← map_pow, ← map_mul, ← map_mul] at hab
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hab)
  have e := congrArg (fun q : Polynomial S => q.coeff m) hp
  simpa [Polynomial.coeff_X_pow_mul', sub_eq_zero] using e

private theorem gsMap {R S U B V J : Type} [CommRing R] [CommRing S] [CommRing U]
    (p : MvPolynomial (B ⊕ (V ⊕ J)) R) (f : R →+* S) (g : S →+* U)
    (l : B → S) (v : V → S) (d : J → S) :
    MvPolynomial.eval₂ (g.comp f) (Sum.elim (g ∘ l) (Sum.elim (g ∘ v) (g ∘ d))) p =
      g (MvPolynomial.eval₂ f (Sum.elim l (Sum.elim v d)) p) := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  funext i
  rcases i with i | (i | i) <;> rfl

private theorem gsTri : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [CharP R 3]
      (B V J A : Type) [Fintype B] [Fintype V] [Fintype J] [Fintype A]
      (h : V → ℕ) (w : B → ℕ) (F : Set V) (c : A → J → R),
      (∀ i, 1 ≤ h i ∧ h i ≤ 28) → (∀ i, 0 < w i) →
      (∀ i ∈ F, h i = 6 ∨ h i = 10) →
      let O := V ⊕ A
      let ht : O → ℕ := Sum.elim h (fun _ => 29)
      let read := fun {S : Type} [CommRing S] (f : R →+* S) (v : V → S) (d : J → S) =>
        (Sum.elim v (fun a : A => ∑ j, f (c a j) * d j) : O → S)
      ∀ P : O → MvPolynomial (B ⊕ (V ⊕ J)) R,
        let test := fun {S : Type} [CommRing S] (f : R →+* S)
            (l : B → S) (v : V → S) (d : J → S) (o : O) =>
          MvPolynomial.eval₂ f (Sum.elim l (Sum.elim v d)) (P o)
        (∀ (S : Type) [CommRing S] (f : R →+* S)
            (l : B → S) (v : V → S) (d : J → S) (t : S) (o : O),
          test f l 0 0 o = 0 ∧
          test f (fun i => t^(w i) * l i) (fun i => t^(h i) * v i) (t^29 • d) o =
            t^(ht o) * test f l v d o ∧
          (t^2 = 0 →
            test f 0 (t • v) (t • d) o =
              if o ∈ Sum.inl '' F then 0 else t * read f v d o)) →
        (∀ (S : Type) [CommRing S] (f : R →+* S) (l : B → S)
            (v v' : V → S) (d d' : J → S) (o : O), o ∉ Sum.inl '' F →
            (∀ i, h i < ht o → v i = v' i) →
            read f v d o - test f l v d o = read f v' d' o - test f l v' d' o)) := by
  classical
  intro R _ _ B V J A _ _ _ _ h w F c hh hw _ O ht read P test hp S _ f l v v' d d' o ho hv
  let m := ht o
  have hm : 1 ≤ m ∧ m ≤ 29 := by
    unfold m ht
    rcases o with i | a
    · exact ⟨(hh i).1, (hh i).2.trans (by decide)⟩
    · exact ⟨(by decide : 1 ≤ 29), le_rfl⟩
  obtain ⟨U, iu, g, t, ht0, hinj⟩ := gsJet S m
  let f' := g.comp f
  let L : B → U := fun i => t ^ w i * g (l i)
  let X := fun (b : V → S) (e : J → S) =>
    Sum.elim L (Sum.elim (fun i => t ^ h i * g (b i)) (t^29 • (g ∘ e)))
  let Z : V → U := fun i => t ^ (h i - m) * (g (v i) - g (v' i))
  let W : J → U := fun j => t ^ (29 - m) * (g (d j) - g (d' j))
  let z := Sum.elim (0 : B → U) (Sum.elim Z W)
  have hdiv (b : V → S) (e : J → S) (i) : t ∣ X b e i := by
    rcases i with i | (i | j)
    · exact dvd_mul_of_dvd_left (dvd_pow_self t (hw i).ne') _
    · exact dvd_mul_of_dvd_left (dvd_pow_self t (Nat.ne_of_gt (hh i).1)) _
    · exact dvd_mul_of_dvd_left (dvd_pow_self t (by decide : 29 ≠ 0)) (g (e j))
  have he (i) : X v d i - X v' d' i = t^m * z i := by
    rcases i with i | (i | j)
    · change L i - L i = t^m * 0
      simp
    · change t^(h i) * g (v i) - t^(h i) * g (v' i) =
        t^m * (t^(h i - m) * (g (v i) - g (v' i)))
      by_cases hi : h i < m
      · simp [hv i hi]
      · rw [← mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (not_lt.mp hi)]
    · change t^29 * g (d j) - t^29 * g (d' j) =
        t^m * (t^(29 - m) * (g (d j) - g (d' j)))
      rw [← mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hm.2]
  have hd := gsDiff f' _ _ _ t m ht0 (hdiv v d) (hdiv v' d') he (P o)
  have hx (b : V → S) (e : J → S) :
      MvPolynomial.eval₂ f' (X b e) (P o) = t^m * g (test f l b e o) := by
    exact ((hp U f' (g ∘ l) (g ∘ b) (g ∘ e) t o).2.1).trans
      (congrArg (t^m * ·) (gsMap (P o) f g l b e))
  have hsm : t^m • z = Sum.elim (0 : B → U) (Sum.elim (t^m • Z) (t^m • W)) := by
    funext i
    rcases i with i | (i | j)
    · exact mul_zero _
    · rfl
    · rfl
  have hnil : (t^m)^2 = 0 := by
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by omega) ht0
  have hlin := (hp U f' 0 Z W (t^m) o).2.2 hnil
  rw [ite_eq_right ho] at hlin
  have hz : MvPolynomial.eval₂ f' 0 (P o) = 0 := by
    have hz' : (0 : B ⊕ (V ⊕ J) → U) = Sum.elim (0 : B → U) (Sum.elim (0 : V → U) (0 : J → U)) := by
      funext i
      rcases i with i | (i | j) <;> rfl
    rw [hz']
    exact (hp U f' 0 0 0 t o).1
  rw [hx, hx, hz, sub_zero, hsm] at hd
  have hread : read f' Z W o = g (read f v d o) - g (read f v' d' o) := by
    rcases o with i | a
    · simp [read, Z, m, ht]
    · simp [read, W, m, ht, f', map_sum, ← Finset.sum_sub_distrib, mul_sub]
  have eq := hd.trans hlin
  rw [hread] at eq
  apply hinj
  simp only [map_sub, mul_sub] at eq ⊢
  linear_combination -eq


namespace GSGraph
noncomputable section
open MvPolynomial Classical
variable {R S B V J A : Type} [CommRing R] [CommRing S]

def step (F : Set V) (P : V ⊕ A → MvPolynomial (B ⊕ (V ⊕ J)) R)
    (y : V → MvPolynomial (B ⊕ ↥F) R) (o : V ⊕ A) : MvPolynomial (B ⊕ ↥F) R :=
  let g := Sum.elim (fun i => X (Sum.inl i)) (Sum.elim y (0 : J → MvPolynomial (B ⊕ ↥F) R))
  match o with
  | .inl i => if hi : i ∈ F then X (Sum.inr ⟨i,hi⟩)
      else y i - eval₂ C g (P (.inl i))
  | .inr a => 0 - eval₂ C g (P (.inr a))

def stage (F : Set V) (P : V ⊕ A → MvPolynomial (B ⊕ (V ⊕ J)) R) :
    ℕ → V ⊕ A → MvPolynomial (B ⊕ ↥F) R
  | 0 => 0
  | n+1 => step F P (fun i => stage F P n (.inl i))

def value (F : Set V) (P : V ⊕ A → MvPolynomial (B ⊕ (V ⊕ J)) R) (n : ℕ)
    (f : R →+* S) (l : B → S) (u : ↥F → S) (o : V ⊕ A) :=
  eval₂ f (Sum.elim l u) (stage F P n o)

lemma start (F : Set V) (P : V ⊕ A → MvPolynomial (B ⊕ (V ⊕ J)) R)
    (f : R →+* S) (l : B → S) (u : ↥F → S) (o : V ⊕ A) :
    value F P 0 f l u o = 0 := by simp [value,stage]

lemma free (F : Set V) (P : V ⊕ A → MvPolynomial (B ⊕ (V ⊕ J)) R) (n : ℕ)
    (f : R →+* S) (l : B → S) (u : ↥F → S) (i : ↥F) :
    value F P (n+1) f l u (.inl i.val) = u i := by
  simp [value,stage,step,i.property]

lemma compose (F : Set V) (P : V ⊕ A → MvPolynomial (B ⊕ (V ⊕ J)) R) (n : ℕ)
    (f : R →+* S) (l : B → S) (u : ↥F → S) (o : V ⊕ A) :
    eval₂ f (Sum.elim l u) (eval₂ C (Sum.elim (fun i => X (.inl i))
        (Sum.elim (fun i => stage F P n (.inl i)) (0 : J → MvPolynomial (B ⊕ ↥F) R))) (P o)) =
      eval₂ f (Sum.elim l (Sum.elim (fun i => value F P n f l u (.inl i)) (0 : J → S))) (P o) := by
  let g := eval₂Hom f (Sum.elim l u)
  have ec : g.comp C = f := by ext a; exact eval₂Hom_C f _ _
  have ex : g ∘ (Sum.elim (fun i => X (.inl i))
        (Sum.elim (fun i => stage F P n (.inl i)) (0 : J → MvPolynomial (B ⊕ ↥F) R))) =
      Sum.elim l (Sum.elim (fun i => value F P n f l u (.inl i)) (0 : J → S)) := by
    funext i
    rcases i with b|i|j
    · exact eval₂Hom_X' f _ _
    · rfl
    · exact map_zero g
  apply (eval₂_comp_left g C _ (P o)).trans
  rw [ec,ex]

lemma residual [Fintype J] (F : Set V) (P : V ⊕ A → MvPolynomial (B ⊕ (V ⊕ J)) R)
    (c : A → J → R) (n : ℕ) (f : R →+* S) (l : B → S) (u : ↥F → S) (o : V ⊕ A)
    (ho : o ∉ Sum.inl '' F) :
    let v := fun i => value F P n f l u (.inl i)
    value F P (n+1) f l u o =
      Sum.elim v (fun a : A => ∑ j, f (c a j) * (0 : J → S) j) o -
        eval₂ f (Sum.elim l (Sum.elim v (0 : J → S))) (P o) := by
  intro v
  have hs (x y : MvPolynomial (B ⊕ ↥F) R) :
      eval₂ f (Sum.elim l u) (x-y) =
        eval₂ f (Sum.elim l u) x - eval₂ f (Sum.elim l u) y := map_sub (eval₂Hom f _) _ _
  rw [← compose F P n f l u o]
  rcases o with i|a
  · have hi : i ∉ F := fun hi => ho ⟨i,hi,rfl⟩
    simp only [v,value,stage,step,dite_eq_right hi,hs,Sum.elim_inl]
  · simp only [value,stage,step,hs,Sum.elim_inr,Pi.zero_apply,mul_zero,Finset.sum_const_zero,eval₂_zero]

end
end GSGraph


private theorem gsGraph : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [CharP R 3]
      (B V J A : Type) [Fintype B] [Fintype V] [Fintype J] [Fintype A]
      (h : V → ℕ) (w : B → ℕ) (F : Set V) (c : A → J → R),
      (∀ i, 1 ≤ h i ∧ h i ≤ 28) → (∀ i, 0 < w i) →
      (∀ i ∈ F, h i = 6 ∨ h i = 10) →
      let O := V ⊕ A
      let ht : O → ℕ := Sum.elim h (fun _ => 29)
      let read := fun {S : Type} [CommRing S] (f : R →+* S) (v : V → S) (d : J → S) =>
        (Sum.elim v (fun a : A => ∑ j, f (c a j) * d j) : O → S)
      ∀ P : O → MvPolynomial (B ⊕ (V ⊕ J)) R,
        let test := fun {S : Type} [CommRing S] (f : R →+* S)
            (l : B → S) (v : V → S) (d : J → S) (o : O) =>
          MvPolynomial.eval₂ f (Sum.elim l (Sum.elim v d)) (P o)
        (∀ (S : Type) [CommRing S] (f : R →+* S)
            (l : B → S) (v : V → S) (d : J → S) (t : S) (o : O),
          test f l 0 0 o = 0 ∧
          test f (fun i => t^(w i) * l i) (fun i => t^(h i) * v i) (t^29 • d) o =
            t^(ht o) * test f l v d o ∧
          (t^2 = 0 →
            test f 0 (t • v) (t • d) o =
              if o ∈ Sum.inl '' F then 0 else t * read f v d o)) →
        (∀ (S : Type) [CommRing S] (f : R →+* S) (l : B → S)
            (v v' : V → S) (d d' : J → S) (o : O), o ∉ Sum.inl '' F →
            (∀ i, h i < ht o → v i = v' i) →
            read f v d o - test f l v d o = read f v' d' o - test f l v' d' o) →
        ∃ H : O → MvPolynomial (B ⊕ ↥F) R,
          let val := fun {S : Type} [CommRing S] (f : R →+* S)
              (l : B → S) (u : ↥F → S) (o : O) =>
            MvPolynomial.eval₂ f (Sum.elim l u) (H o)
          (∀ (S : Type) [CommRing S] (f : R →+* S)
              (l : B → S) (u : ↥F → S) (t : S),
            (∀ i : ↥F, val f l u (Sum.inl i.val) = u i) ∧
            (∀ i : V, h i = 1 → val f l u (Sum.inl i) = 0) ∧
            (∀ o : O, val f l 0 o = 0 ∧
              val f (fun i => t^(w i) * l i) (fun i => t^(h i.val) * u i) o =
                t^(ht o) * val f l u o) ∧
            (∀ (v : V → S) (d : J → S), (∀ o, test f l v d o = 0) →
              ∀ o, read f v d o = val f l (fun i => v i.val) o))) := by
  classical
  intro R _ _ B V J A _ _ _ _ h w F c hh _ hF O ht read P test htst htri
  refine ⟨GSGraph.stage F P 30,?_⟩
  intro val S _ f l u t
  let g (n : ℕ) (b : B → S) (x : ↥F → S) := GSGraph.value F P n f b x
  let vc (n : ℕ) (b : B → S) (x : ↥F → S) := fun i => g n b x (Sum.inl i)
  have start (b : B → S) (x : ↥F → S) (o : O) : g 0 b x o = 0 :=
    GSGraph.start F P f b x o
  have free (n : ℕ) (b : B → S) (x : ↥F → S) (i : ↥F) : g (n+1) b x (Sum.inl i.val) = x i :=
    GSGraph.free F P n f b x i
  have rec_step (n : ℕ) (b : B → S) (x : ↥F → S) (o : O) (ho : o ∉ Sum.inl '' F) :
      g (n+1) b x o = read f (vc n b x) 0 o - test f b (vc n b x) 0 o :=
    GSGraph.residual F P c n f b x o ho
  have rzero (o : O) : read f 0 0 o = 0 := by
    rcases o with i|a <;> simp [read]
  have tzero (o : O) : test f l 0 0 o = 0 := (htst S f l 0 0 t o).1
  have vanish (n : ℕ) (o : O) : g n l 0 o = 0 := by
    induction n generalizing o with
    | zero => exact start _ _ _
    | succ n ih =>
      by_cases ho : o ∈ Sum.inl '' F
      · obtain ⟨i,hi,rfl⟩ := ho
        exact free _ _ _ ⟨i,hi⟩
      · have hv : vc n l 0 = 0 := funext fun i => ih (.inl i)
        rw [rec_step _ _ _ _ ho,hv,rzero,tzero,sub_zero]
  let l' := fun i => t^(w i) * l i
  let u' := fun i : ↥F => t^(h i.val) * u i
  have scale (n : ℕ) (o : O) : g n l' u' o = t^(ht o) * g n l u o := by
    induction n generalizing o with
    | zero => rw [start,start,mul_zero]
    | succ n ih =>
      by_cases ho : o ∈ Sum.inl '' F
      · obtain ⟨i,hi,rfl⟩ := ho
        exact (free n l' u' ⟨i,hi⟩).trans
          (congrArg (fun y => t^(h i) * y) (free n l u ⟨i,hi⟩).symm)
      · have hv : vc n l' u' = fun i => t^(h i) * vc n l u i :=
          funext fun i => ih (.inl i)
        have hr : read f (vc n l' u') 0 o = t^(ht o) * read f (vc n l u) 0 o := by
          rcases o with i|a
          · exact ih (.inl i)
          · simp [read]
        have he : test f l' (vc n l' u') 0 o = t^(ht o) * test f l (vc n l u) 0 o := by
          rw [hv]
          simpa only [smul_zero] using (htst S f l (vc n l u) 0 t o).2.1
        rw [rec_step _ _ _ _ ho,rec_step _ _ _ _ ho,hr,he,mul_sub]
  have recover (v : V → S) (d : J → S) (hv : ∀ o, test f l v d o = 0)
      (n : ℕ) (o : O) (ho : ht o ≤ n) :
      read f v d o = g n l (fun i => v i.val) o := by
    induction n generalizing o with
    | zero =>
      rcases o with i|a
      · change h i ≤ 0 at ho
        exact False.elim (not_lt_of_ge ho (hh i).1)
      · exact False.elim ((show ¬29 ≤ 0 from by decide) ho)
    | succ n ih =>
      by_cases he : o ∈ Sum.inl '' F
      · obtain ⟨i,hi,rfl⟩ := he
        exact (free n l (fun j => v j.val) ⟨i,hi⟩).symm
      · have hh' (i : V) (hi : h i < ht o) : v i = vc n l (fun j => v j.val) i :=
          ih (.inl i) (show h i ≤ n by omega)
        have e := htri S f l v (vc n l (fun j => v j.val)) d 0 o he hh'
        rw [hv,sub_zero] at e
        rw [rec_step n _ _ _ he]
        exact e
  refine ⟨free 29 l u,?_,fun o => ⟨vanish 30 o,scale 30 o⟩,?_⟩
  · intro i hi
    have hn : (Sum.inl i : O) ∉ Sum.inl '' F := by
      rintro ⟨j,hj,e⟩
      have he := Sum.inl.inj e
      have := hF j hj
      rw [he] at this
      omega
    have e := htri S f l (vc 29 l u) 0 0 0 (.inl i) hn (fun j hj => by
      change h j < h i at hj
      have := (hh j).1
      omega)
    change g (29+1) l u (.inl i) = 0
    rw [rec_step _ _ _ _ hn,e,rzero,tzero,sub_zero]
  · intro v d hv o
    apply recover v d hv 30 o
    rcases o with i|a
    · change h i ≤ 30
      exact (hh i).2.trans (by decide)
    · exact (show 29 ≤ 30 from by decide)


private theorem gsEnd : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [CharP R 3]
      (B V J A : Type) [Fintype B] [Fintype V] [Fintype J] [Fintype A]
      (h : V → ℕ) (w : B → ℕ) (F : Set V) (c : A → J → R),
      (∀ i, 1 ≤ h i ∧ h i ≤ 28) → (∀ i, 0 < w i) →
      (∀ i ∈ F, h i = 6 ∨ h i = 10) →
      let O := V ⊕ A
      let ht : O → ℕ := Sum.elim h (fun _ => 29)
      let read := fun {S : Type} [CommRing S] (f : R →+* S) (v : V → S) (d : J → S) =>
        (Sum.elim v (fun a : A => ∑ j, f (c a j) * d j) : O → S)
      ∀ P : O → MvPolynomial (B ⊕ (V ⊕ J)) R,
        let test := fun {S : Type} [CommRing S] (f : R →+* S)
            (l : B → S) (v : V → S) (d : J → S) (o : O) =>
          MvPolynomial.eval₂ f (Sum.elim l (Sum.elim v d)) (P o)
        (∀ (S : Type) [CommRing S] (f : R →+* S)
            (l : B → S) (v : V → S) (d : J → S) (t : S) (o : O),
          test f l 0 0 o = 0 ∧
          test f (fun i => t^(w i) * l i) (fun i => t^(h i) * v i) (t^29 • d) o =
            t^(ht o) * test f l v d o ∧
          (t^2 = 0 →
            test f 0 (t • v) (t • d) o =
              if o ∈ Sum.inl '' F then 0 else t * read f v d o)) →
        ∀ H : O → MvPolynomial (B ⊕ ↥F) R,
          let val := fun {S : Type} [CommRing S] (f : R →+* S)
              (l : B → S) (u : ↥F → S) (o : O) =>
            MvPolynomial.eval₂ f (Sum.elim l u) (H o)
          (∀ (S : Type) [CommRing S] (f : R →+* S)
              (l : B → S) (u : ↥F → S) (t : S),
            (∀ i : ↥F, val f l u (Sum.inl i.val) = u i) ∧
            (∀ i : V, h i = 1 → val f l u (Sum.inl i) = 0) ∧
            (∀ o : O, val f l 0 o = 0 ∧
              val f (fun i => t^(w i) * l i) (fun i => t^(h i.val) * u i) o =
                t^(ht o) * val f l u o) ∧
            (∀ (v : V → S) (d : J → S), (∀ o, test f l v d o = 0) →
              ∀ o, read f v d o = val f l (fun i => v i.val) o)) →
          ∀ (K : Type) [Field K] [CharP K 3] (f : R →+* K)
            (l : B → K) (v : V → K) (d : J → K)
            (T Y : Type) [AddCommGroup T] [Module K T]
            [AddCommGroup Y] [Module K Y]
            (p : T →ₗ[K] Y) (df : T →ₗ[K] K) (gauge : O → T)
            (E G : ℤ → Type) (sp : ∀ i, E i → G i),
            Function.Surjective p →
            (∀ o, p (gauge o) = 0 ∧ df (gauge o) = test f l v d o) →
            (Function.Surjective (fun x => (p x, df x)) →
              ∀ i, Function.Bijective (sp i)) →
            (∃ i, ¬ Function.Bijective (sp i)) →
            (∀ o, read f v d o = val f l (fun i => v i.val) o) ∧
            (((∀ i, (-1 : K)^(w i) * l i = l i) ∨
              (∀ i, l i ≠ 0 → w i = 12)) →
              (∀ i, Odd (h i) → v i = 0) ∧
              ∀ a, (∑ j, f (c a j) * d j) = 0)) := by
  intro R _ _ B V J A _ _ _ _ h w F c _ _ hF O ht read P test _ H val hH
    K _ _ f l v d T Y _ _ _ _ p df gauge E G sp hp hg hfull hbad
  -- A nonzero test would give a vertical direction for every scalar.
  have hz : ∀ o, test f l v d o = 0 := by
    intro o
    by_contra ho
    obtain ⟨i, hi⟩ := hbad
    apply hi
    refine hfull ?_ i
    rintro ⟨y, a⟩
    obtain ⟨x, hx⟩ := hp y
    refine ⟨x + ((a - df x) / test f l v d o) • gauge o, ?_⟩
    apply Prod.ext
    · simp [hx, (hg o).1]
    · simp [map_smul, smul_eq_mul, (hg o).2, div_mul_cancel₀ _ ho]
  let u : ↥F → K := fun i => v i.val
  have hs := hH K f l u (-1)
  have he : ∀ o, read f v d o = val f l u o := hs.2.2.2 v d hz
  refine ⟨he, ?_⟩
  intro hl
  have hl' : (fun i => (-1 : K)^(w i) * l i) = l := by
    funext i
    rcases hl with hl | hl
    · exact hl i
    · by_cases h0 : l i = 0
      · simp [h0]
      · rw [hl i h0]
        norm_num
  have hu : (fun i : ↥F => (-1 : K)^(h i.val) * u i) = u := by
    funext i
    rcases hF i.val i.property with h6 | h10
    · rw [h6]
      norm_num
    · rw [h10]
      norm_num
  -- The sign action fixes the input and negates every odd output.
  have hodd (o : O) (ho : Odd (ht o)) : read f v d o = 0 := by
    rw [he o]
    have ht' := (hs.2.2.1 o).2
    rw [hl', hu, ho.neg_one_pow, neg_one_mul] at ht'
    have h2 : ((2 : ℕ) : K) ≠ 0 := by
      rw [ne_eq, CharP.cast_eq_zero_iff K 3]
      decide
    apply (mul_eq_zero.mp (show ((2 : ℕ) : K) * val f l u o = 0 from ?_)).resolve_left h2
    rw [Nat.cast_ofNat, two_mul, ← sub_neg_eq_add, ht'.symm, sub_self]
  exact ⟨fun i hi => hodd (Sum.inl i) hi, fun a => hodd (Sum.inr a) (show Odd 29 from by decide)⟩


theorem Conjectures.LanglandsBridges.GradedExtensionSupportGraph : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [CharP R 3]
      (B V J A : Type) [Fintype B] [Fintype V] [Fintype J] [Fintype A]
      (h : V → ℕ) (w : B → ℕ) (F : Set V) (c : A → J → R),
      (∀ i, 1 ≤ h i ∧ h i ≤ 28) → (∀ i, 0 < w i) →
      (∀ i ∈ F, h i = 6 ∨ h i = 10) →
      let O := V ⊕ A
      let ht : O → ℕ := Sum.elim h (fun _ => 29)
      let read := fun {S : Type} [CommRing S] (f : R →+* S) (v : V → S) (d : J → S) =>
        (Sum.elim v (fun a : A => ∑ j, f (c a j) * d j) : O → S)
      ∀ P : O → MvPolynomial (B ⊕ (V ⊕ J)) R,
        let test := fun {S : Type} [CommRing S] (f : R →+* S)
            (l : B → S) (v : V → S) (d : J → S) (o : O) =>
          MvPolynomial.eval₂ f (Sum.elim l (Sum.elim v d)) (P o)
        (∀ (S : Type) [CommRing S] (f : R →+* S)
            (l : B → S) (v : V → S) (d : J → S) (t : S) (o : O),
          test f l 0 0 o = 0 ∧
          test f (fun i => t^(w i) * l i) (fun i => t^(h i) * v i) (t^29 • d) o =
            t^(ht o) * test f l v d o ∧
          (t^2 = 0 →
            test f 0 (t • v) (t • d) o =
              if o ∈ Sum.inl '' F then 0 else t * read f v d o)) →
        ∃ H : O → MvPolynomial (B ⊕ ↥F) R,
          let val := fun {S : Type} [CommRing S] (f : R →+* S)
              (l : B → S) (u : ↥F → S) (o : O) =>
            MvPolynomial.eval₂ f (Sum.elim l u) (H o)
          (∀ (S : Type) [CommRing S] (f : R →+* S)
              (l : B → S) (u : ↥F → S) (t : S),
            (∀ i : ↥F, val f l u (Sum.inl i.val) = u i) ∧
            (∀ i : V, h i = 1 → val f l u (Sum.inl i) = 0) ∧
            (∀ o : O, val f l 0 o = 0 ∧
              val f (fun i => t^(w i) * l i) (fun i => t^(h i.val) * u i) o =
                t^(ht o) * val f l u o) ∧
            (∀ (v : V → S) (d : J → S), (∀ o, test f l v d o = 0) →
              ∀ o, read f v d o = val f l (fun i => v i.val) o)) ∧
          ∀ (K : Type) [Field K] [CharP K 3] (f : R →+* K)
            (l : B → K) (v : V → K) (d : J → K)
            (T Y : Type) [AddCommGroup T] [Module K T]
            [AddCommGroup Y] [Module K Y]
            (p : T →ₗ[K] Y) (df : T →ₗ[K] K) (gauge : O → T)
            (E G : ℤ → Type) (sp : ∀ i, E i → G i),
            Function.Surjective p →
            (∀ o, p (gauge o) = 0 ∧ df (gauge o) = test f l v d o) →
            (Function.Surjective (fun x => (p x, df x)) →
              ∀ i, Function.Bijective (sp i)) →
            (∃ i, ¬ Function.Bijective (sp i)) →
            (∀ o, read f v d o = val f l (fun i => v i.val) o) ∧
            (((∀ i, (-1 : K)^(w i) * l i = l i) ∨
              (∀ i, l i ≠ 0 → w i = 12)) →
              (∀ i, Odd (h i) → v i = 0) ∧
              ∀ a, (∑ j, f (c a j) * d j) = 0)) := by

  classical
  intro R _ _ B V J A _ _ _ _ h w F c hh hw hF O ht read P test hp
  have tri := gsTri R B V J A h w F c hh hw hF P hp
  obtain ⟨H, hH⟩ := gsGraph R B V J A h w F c hh hw hF P hp tri
  exact ⟨H, hH, gsEnd R B V J A h w F c hh hw hF P hp H hH⟩
