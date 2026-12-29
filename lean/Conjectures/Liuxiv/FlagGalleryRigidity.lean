import Mathlib

noncomputable section
namespace GalleryX
open Matrix Polynomial Finset
open scoped Classical
abbrev Mat (k : Type) := Matrix (Fin 2) (Fin 2) k
variable {k G I : Type} [Field k] [Group G] (T B : Subgroup G) (x : I → Mat k → G)
def up (a : Mat k) := a.det = 1 ∧ a 1 0 = 0
def R (t : k) : Mat k := !![1,0;t,1]
def L (t : k) : Mat k := !![0,-1;1,t]
theorem rdet (t : k) : (R t).det = 1 := by simp [R, det_fin_two]
theorem ldet (t : k) : (L t).det = 1 := by simp [L, det_fin_two]
def actLaw := ∀ i (a b : Mat k), a.det = 1 → b.det = 1 → x i (a * b) = x i a * x i b
def gen := Subgroup.closure ((T : Set G) ∪ {g | ∃ (i : I) (a : Mat k), a.det = 1 ∧ g = x i a}) = ⊤
def fixB := B = Subgroup.closure ((T : Set G) ∪ {g | ∃ i a, up a ∧ g = x i a})
def reorder := ∀ i (a : Mat k), a.det = 1 → ∀ b ∈ B,
  ∃ c ∈ B, ∃ d : Mat k, d.det = 1 ∧ x i a * b = c * x i d
def profile (d : ℕ) (c : Fin (d+1) → k) (u v : k) := ∑ j, c j * u ^ j.val * v ^ (d - j.val)

theorem dr (a : Mat k) (ha : a.det = 1) (h : a 1 1 ≠ 0) :
    ∃ b, up b ∧ b 1 1 = a 1 1 ∧ a = b * R (a 1 0 / a 1 1) := by
  let t := a 1 0 / a 1 1
  have ht : a 1 1 * t = a 1 0 := by unfold t; field_simp
  refine ⟨a * R (-t), ⟨?_,?_⟩,?_,?_⟩
  · rw [det_mul, rdet, ha, one_mul]
  · simp [Matrix.mul_apply, Fin.sum_univ_two,R,ht]
  · simp [Matrix.mul_apply, Fin.sum_univ_two,R]
  · change a = a * R (-t) * R t
    have hr : R (-t) * R t = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.mul_assoc, hr, Matrix.mul_one]

theorem dl (a : Mat k) (ha : a.det = 1) (h : a 1 0 ≠ 0) :
    ∃ b, up b ∧ b 1 1 = a 1 0 ∧ a = b * L (a 1 1 / a 1 0) := by
  let t := a 1 1 / a 1 0
  let l : Mat k := !![t,1;-1,0]
  have ht : a 1 0 * t = a 1 1 := by unfold t; field_simp
  refine ⟨a * l, ⟨?_,?_⟩,?_,?_⟩
  · rw [det_mul, ha]
    simp [l,det_fin_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two,l,ht]
  · simp [Matrix.mul_apply, Fin.sum_univ_two,l]
  · change a = a * l * L t
    have hr : l * L t = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [l,L, Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.mul_assoc, hr, Matrix.mul_one]

theorem homog (d : ℕ) (c : Fin (d+1) → k) (s u v : k) :
    s ^ d * profile d c u v = profile d c (s * u) (s * v) := by
  rw [profile,profile,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_pow, mul_pow]
  conv_lhs =>
    lhs
    rw [← Nat.add_sub_of_le (show j.val ≤ d by omega), pow_add]
  ring

theorem profileR (d : ℕ) (c : Fin (d+1) → k) (u v : k) (h : v ≠ 0) :
    v ^ d * profile d c (u / v) 1 = profile d c u v := by
  rw [homog, mul_one, mul_div_cancel₀ _ h]

theorem profileL (d : ℕ) (c : Fin (d+1) → k) (u v : k) (h : u ≠ 0) :
    u ^ d * profile d c 1 (v / u) = profile d c u v := by
  rw [homog, mul_one, mul_div_cancel₀ _ h]

theorem across (f : G → k) (i : I) (g : G) (d : ℕ)
    (hl : actLaw x)
    (hw : ∀ b : Mat k, up b → ∀ h, f (x i b * h) = b 1 1 ^ d * f h)
    (c : Fin (d+1) → k) (a : Mat k) (ha : a.det = 1)
    (r : ∀ t, f (x i (R t) * g) = profile d c t 1)
    (l : ∀ t, f (x i (L t) * g) = profile d c 1 t) :
    f (x i a * g) = profile d c (a 1 0) (a 1 1) := by
  by_cases h : a 1 1 ≠ 0
  · obtain ⟨b, hb, eq, fac⟩ := dr a ha h
    conv_lhs => rw [fac, hl i _ _ hb.1 (rdet _), mul_assoc, hw b hb, r, eq]
    exact profileR d c _ _ h
  have h' : a 1 0 ≠ 0 := by
    intro h'
    simp [det_fin_two, not_ne_iff.mp h, h'] at ha
  obtain ⟨b, hb, eq, fac⟩ := dl a ha h'
  conv_lhs => rw [fac, hl i _ _ hb.1 (ldet _), mul_assoc, hw b hb, l, eq]
  exact profileL d c _ _ h'

theorem overlap (f : G → k) (i : I) (g : G) (d : ℕ)
    (hl : actLaw x)
    (hw : ∀ b : Mat k, up b → ∀ h, f (x i b * h) = b 1 1 ^ d * f h)
    (t : k) (ht : t ≠ 0) :
    f (x i (R t) * g) = t ^ d * f (x i (L t⁻¹) * g) := by
  obtain ⟨b, hb, eq, fac⟩ := dl (R t) (rdet _) ht
  conv_lhs => rw [fac, hl i _ _ hb.1 (ldet _), mul_assoc, hw b hb, eq]
  simp [R]

section

theorem ocZero (hl : actLaw x) (hg : gen T x) (f : G → k)
    (hc : ∀ i g, ∃ c : k, ∀ a : Mat k, a.det = 1 → f (x i a * g) = c)
    (ht : ∀ t ∈ T, ∀ g, f (t * g) = f g) (g : G) : f g = f 1 := by
  let S : Subgroup G := {
    carrier := {z | ∀ y, f (z * y) = f y}
    one_mem' := by intro y; rw [one_mul]
    mul_mem' := by
      intro z w hz hw y
      rw [mul_assoc, hz, hw]
    inv_mem' := by
      intro z hz y
      simpa only [mul_inv_cancel_left] using (hz (z⁻¹ * y)).symm }
  have hh : (⊤ : Subgroup G) ≤ S := by
    unfold gen at hg
    rw [← hg]
    apply (Subgroup.closure_le S).mpr
    rintro z (hz | ⟨i,a,ha,rfl⟩)
    · exact ht z hz
    · have h1 : x i 1 = 1 := by
        apply mul_left_cancel (a := x i 1)
        rw [← hl i 1 1 det_one det_one, one_mul, mul_one]
      intro y
      obtain ⟨c,he⟩ := hc i y
      simpa only [h1, one_mul] using (he a ha).trans (he 1 det_one).symm
  have hx : ∀ y, f (g * y) = f y := hh (Subgroup.mem_top g)
  simpa only [mul_one] using hx 1

theorem ocSub (P : MvPolynomial (Fin 2 × Fin 2) k)
    (M : Matrix (Fin 2) (Fin 2) (Polynomial k)) (t : k) :
    Polynomial.eval t (MvPolynomial.eval₂Hom Polynomial.C (fun z => M z.1 z.2) P) =
      MvPolynomial.eval (fun z => Polynomial.eval t (M z.1 z.2)) P := by
  have hh : (Polynomial.evalRingHom t).comp
      (MvPolynomial.eval₂Hom Polynomial.C (fun z : Fin 2 × Fin 2 => M z.1 z.2)) =
      MvPolynomial.eval (fun z : Fin 2 × Fin 2 => Polynomial.eval t (M z.1 z.2)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  exact DFunLike.congr_fun hh P

theorem ocChart (P : MvPolynomial (Fin 2 × Fin 2) k) :
    ∃ A B : Polynomial k,
      (∀ t, A.eval t = MvPolynomial.eval (fun z => R t z.1 z.2) P) ∧
      (∀ t, B.eval t = MvPolynomial.eval (fun z => L t z.1 z.2) P) := by
  let M : Matrix (Fin 2) (Fin 2) (Polynomial k) := !![1,0;X,1]
  let N : Matrix (Fin 2) (Fin 2) (Polynomial k) := !![0,-1;1,X]
  refine ⟨MvPolynomial.eval₂Hom Polynomial.C (fun z => M z.1 z.2) P,
    MvPolynomial.eval₂Hom Polynomial.C (fun z => N z.1 z.2) P, ?_, ?_⟩
  · intro t
    rw [ocSub]
    have he : (fun z : Fin 2 × Fin 2 => Polynomial.eval t (M z.1 z.2)) =
        (fun z => R t z.1 z.2) := by
      funext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp [M, R]
    rw [he]
  · intro t
    rw [ocSub]
    have he : (fun z : Fin 2 × Fin 2 => Polynomial.eval t (N z.1 z.2)) =
        (fun z => L t z.1 z.2) := by
      funext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp [N, L]
    rw [he]

end

section avReflect

lemma avExt [Infinite k] {P Q : Polynomial k} (h : ∀ t : k, t ≠ 0 → P.eval t = Q.eval t) :
    P = Q := by
  apply eq_of_infinite_eval_eq
  exact ((Set.finite_singleton (0 : k)).infinite_compl).mono (fun x hx => h x hx)

theorem avPoly [Infinite k] (P Q : Polynomial k) (d : ℕ)
    (h : ∀ t : k, t ≠ 0 → P.eval t = t ^ d * Q.eval t⁻¹) :
    ∃! c : Fin (d + 1) → k, (∀ t : k, P.eval t = profile d c t 1) ∧
      (∀ t : k, Q.eval t = profile d c 1 t) := by
  have heq : P * X ^ Q.natDegree = X ^ d * Q.reverse := by
    apply avExt
    intro t ht
    let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
    have hh := eval₂_reverse_mul_pow (RingHom.id k) t⁻¹ Q
    rw [eval₂_id, invOf_eq_inv, inv_inv, eval₂_id, inv_pow] at hh
    rw [eval_mul,eval_mul,eval_X_pow,eval_X_pow,h t ht,← hh]
    field_simp
  have hp : P.natDegree < d + 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    have hh : (P * X ^ Q.natDegree).natDegree ≤
        (X ^ d : Polynomial k).natDegree + Q.reverse.natDegree := heq ▸ natDegree_mul_le
    rw [natDegree_mul h0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow,
      natDegree_X_pow, reverse_natDegree] at hh
    omega
  let c : Fin (d + 1) → k := fun j => P.coeff j.val
  have hc (t : k) : P.eval t = profile d c t 1 := by
    simp only [profile,one_pow,mul_one,c]
    rw [eval_eq_sum_range' hp, Fin.sum_univ_eq_sum_range (fun i => P.coeff i * t ^ i)]
  refine ⟨c,⟨hc,?_⟩,?_⟩
  · let R : Polynomial k := ∑ j : Fin (d + 1), C (c j) * X ^ (d - j.val)
    have hr (t : k) : R.eval t = profile d c 1 t := by
      simp only [R,eval_finsetSum,eval_mul,eval_C,eval_X_pow,profile,one_pow,mul_one]
    have hh : R = Q := by
      apply avExt
      intro t ht
      have hq : Q.eval t = t ^ d * P.eval t⁻¹ := by
        rw [h t⁻¹ (inv_ne_zero ht),inv_inv,inv_pow]
        field_simp
      rw [hr,hq,hc]
      simp only [profile,one_pow,mul_one,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [inv_pow, pow_sub₀ _ ht (show j.val ≤ d by omega)]
      field_simp
    exact fun t => by rw [← hh,hr]
  · rintro f ⟨hf,_⟩
    have he : P = ∑ j : Fin (d + 1), C (f j) * X ^ j.val := by
      apply avExt
      intro t _
      simp only [hf,profile,one_pow,mul_one,eval_finsetSum,eval_mul,eval_C,eval_X_pow]
    funext i
    dsimp only [c]
    rw [he,finsetSum_coeff]
    simp [Fin.val_inj]

end avReflect

section

theorem wsInduct (hl : actLaw x) (hg : gen T x) (P : G → Prop) (h0 : P 1)
    (hT : ∀ t ∈ T, ∀ y, P y → P (t*y))
    (hx : ∀ i (a : Mat k), a.det = 1 → ∀ y, P y → P (x i a*y)) (g : G) : P g := by
  have hinv (i : I) (a : Mat k) (ha : a.det = 1) : (x i a)⁻¹ = x i a.adjugate := by
    have h1 : x i 1 = 1 := by
      apply mul_left_cancel (a := x i a)
      rw [← hl i a 1 ha (det_one : (1 : Mat k).det = 1), mul_one, mul_one]
    apply inv_eq_of_mul_eq_one_right
    rw [← hl i a _ ha (by rw [det_adjugate,ha,one_pow]), mul_adjugate,ha,one_smul,h1]
  unfold gen at hg
  have hg' := (show g ∈ Subgroup.closure
      ((T : Set G) ∪ {g | ∃ (i : I) (a : Mat k), a.det = 1 ∧ g = x i a}) by rw [hg]; trivial)
  apply Subgroup.closure_induction_left (p := fun z _ => P z) h0 _ _ hg'
  · rintro t (ht|⟨i,a,ha,rfl⟩) y _ hy
    · exact hT t ht y hy
    · exact hx i a ha y hy
  · rintro t (ht|⟨i,a,ha,rfl⟩) y _ hy
    · exact hT _ (T.inv_mem ht) y hy
    · rw [hinv i a ha]
      exact hx i _ (by rw [det_adjugate,ha,one_pow]) y hy

theorem wsFactor
    (dr : ∀ a : Mat k, a.det = 1 → a 1 1 ≠ 0 →
      ∃ b, up b ∧ b 1 1 = a 1 1 ∧ a = b * R (a 1 0 / a 1 1))
    (dl : ∀ a : Mat k, a.det = 1 → a 1 0 ≠ 0 →
      ∃ b, up b ∧ b 1 1 = a 1 0 ∧ a = b * L (a 1 1 / a 1 0))
    (O : ValuationSubring k) (a : Mat k) (ha : a.det = 1) :
    ∃ b c : Mat k, up b ∧ c.det = 1 ∧ (∀ r s, c r s ∈ O) ∧ a = b*c := by
  have hr (hd : a 1 1 ≠ 0) (hm : a 1 0 / a 1 1 ∈ O) :
      ∃ b c : Mat k, up b ∧ c.det = 1 ∧ (∀ r s, c r s ∈ O) ∧ a = b*c := by
    obtain ⟨b,hb,_,he⟩ := dr a ha hd
    refine ⟨b,R _,hb,rdet _,?_,he⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [R,hm]
  by_cases hz : a 1 0 = 0
  · apply hr
    · intro hz'
      simp [det_fin_two,hz,hz'] at ha
    · simp [hz]
  have hm : a 1 0 / a 1 1 ∈ O ∧ a 1 1 ≠ 0 ∨ a 1 1 / a 1 0 ∈ O := by
    by_cases he : a 1 1 = 0
    · exact Or.inr (by simp [he])
    rcases O.mem_or_inv_mem (a 1 0 / a 1 1) with hm|hm
    · exact Or.inl ⟨hm,he⟩
    · exact Or.inr (by rwa [inv_div] at hm)
  rcases hm with ⟨hm,hd⟩|hm
  · exact hr hd hm
  · obtain ⟨b,hb,_,he⟩ := dl a ha hz
    refine ⟨b,L _,hb,ldet _,?_,he⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [L,hm]

theorem wsIntegral
    (dr : ∀ a : Mat k, a.det = 1 → a 1 1 ≠ 0 →
      ∃ b, up b ∧ b 1 1 = a 1 1 ∧ a = b * R (a 1 0 / a 1 1))
    (dl : ∀ a : Mat k, a.det = 1 → a 1 0 ≠ 0 →
      ∃ b, up b ∧ b 1 1 = a 1 0 ∧ a = b * L (a 1 1 / a 1 0))
    (hl : actLaw x) (hf : fixB T B x) (hg : gen T x) (hr : reorder B x)
    (O : ValuationSubring k) (H : Subgroup G)
    (ho : ∀ i (a : Mat k), a.det = 1 → (∀ r s, a r s ∈ O) → x i a ∈ H) (g : G) :
    ∃ b ∈ B, ∃ h ∈ H, g = b * h := by
  have ht : T ≤ B := by
    rw [show B = _ from hf]
    exact fun _ hu => Subgroup.subset_closure (Or.inl hu)
  have hu (i : I) (a : Mat k) (ha : up a) : x i a ∈ B := by
    rw [show B = _ from hf]
    exact Subgroup.subset_closure (Or.inr ⟨i,a,ha,rfl⟩)
  refine wsInduct T x hl hg (fun z => ∃ b ∈ B, ∃ h ∈ H, z = b*h)
    ⟨1,B.one_mem,1,H.one_mem,by rw [one_mul]⟩ ?_ ?_ g
  · rintro t hmem _ ⟨b,hb,h,hh,rfl⟩
    exact ⟨t*b,B.mul_mem (ht hmem) hb,h,hh,(mul_assoc _ _ _).symm⟩
  · rintro i a ha _ ⟨b,hb,h,hh,rfl⟩
    obtain ⟨c,hc,d,hd,he⟩ := hr i a ha b hb
    obtain ⟨u,v,hu',hv,ho',hd'⟩ := wsFactor dr dl O d hd
    refine ⟨c*x i u,B.mul_mem hc (hu i _ hu'),x i v*h,H.mul_mem (ho i _ hv ho') hh,?_⟩
    rw [← mul_assoc,he,hd',hl i u v hu'.1 hv]
    simp only [mul_assoc]

end

theorem chart [Infinite k] (hl : actLaw x) (f : G → k) (d : I → ℕ)
    (reg : ∀ i g, ∃ P : MvPolynomial (Fin 2 × Fin 2) k, ∀ a : Mat k, a.det = 1 →
      f (x i a * g) = MvPolynomial.eval (fun z => a z.1 z.2) P)
    (hw : ∀ i (a : Mat k), up a → ∀ g, f (x i a * g) = a 1 1 ^ d i * f g)
    (i : I) (g : G) :
    ∃! c : Fin (d i + 1) → k, ∀ a : Mat k, a.det = 1 →
      f (x i a * g) = profile (d i) c (a 1 0) (a 1 1) := by
  obtain ⟨P,hP⟩ := reg i g
  obtain ⟨A,C,hA,hC⟩ := ocChart P
  have hr (t : k) : A.eval t = f (x i (R t) * g) := (hA t).trans (hP _ (rdet t)).symm
  have hl' (t : k) : C.eval t = f (x i (L t) * g) := (hC t).trans (hP _ (ldet t)).symm
  have he (t : k) (ht : t ≠ 0) : A.eval t = t ^ d i * C.eval t⁻¹ := by
    rw [hr, hl']
    exact overlap x f i g (d i) hl (hw i) t ht
  obtain ⟨c,⟨ha,hc⟩,uniq⟩ := avPoly A C (d i) he
  refine ⟨c,?_,?_⟩
  · intro a h
    exact across x f i g (d i) hl (hw i) c a h
      (fun t => (hr t).symm.trans (ha t)) (fun t => (hl' t).symm.trans (hc t))
  · intro c' h
    apply uniq
    exact ⟨fun t => (hr t).trans (h _ (rdet t)), fun t => (hl' t).trans (h _ (ldet t))⟩

end GalleryX
end

theorem Conjectures.Liuxiv.FlagGalleryRigidity : (∀ (k G I : Type) [Field k] [Infinite k] [Group G] (T B : Subgroup G)
    (x : I → Matrix (Fin 2) (Fin 2) k → G),
  let M := Matrix (Fin 2) (Fin 2) k
  let upper := fun a : M => a.det = 1 ∧ a 1 0 = 0
  (∀ i (a b : M), a.det = 1 → b.det = 1 → x i (a * b) = x i a * x i b) →
  B = Subgroup.closure ((T : Set G) ∪ {g | ∃ i a, upper a ∧ g = x i a}) →
  Subgroup.closure ((T : Set G) ∪ {g | ∃ (i : I) (a : M), a.det = 1 ∧ g = x i a}) = ⊤ →
  (∀ i (a : M), a.det = 1 → ∀ b ∈ B,
    ∃ c ∈ B, ∃ d : M, d.det = 1 ∧ x i a * b = c * x i d) →
  (∀ (O : ValuationSubring k) (H : Subgroup G),
    (∀ i (a : M), a.det = 1 → (∀ r s, a r s ∈ O) → x i a ∈ H) →
    ∀ g : G, ∃ b ∈ B, ∃ h ∈ H, g = b * h) ∧
  ∀ (f : G → k) (d : I → ℕ),
    (∀ i g, ∃ P : MvPolynomial (Fin 2 × Fin 2) k,
      ∀ a : M, a.det = 1 →
        f (x i a * g) = MvPolynomial.eval (fun z => a z.1 z.2) P) →
    (∀ i (a : M), upper a → ∀ g, f (x i a * g) = a 1 1 ^ d i * f g) →
    (∀ i g, ∃! c : Fin (d i + 1) → k,
      ∀ a : M, a.det = 1 → f (x i a * g) =
        ∑ j, c j * a 1 0 ^ j.val * a 1 1 ^ (d i - j.val)) ∧
    ((∀ i, d i = 0) → (∀ t ∈ T, ∀ g, f (t * g) = f g) →
      ∀ g, f g = f 1)) := by
  intro k G I _ _ _ T B x M upper hl hf hg hr
  refine ⟨GalleryX.wsIntegral T B x GalleryX.dr GalleryX.dl hl hf hg hr,?_⟩
  intro f d reg hw
  have hp := GalleryX.chart x hl f d reg hw
  refine ⟨hp,?_⟩
  intro hd ht g
  refine GalleryX.ocZero T x hl hg f ?_ ht g
  intro i y
  have e := (hp i y).exists
  rw [hd] at e
  obtain ⟨c,hc⟩ := e
  refine ⟨c 0,?_⟩
  intro a ha
  simpa [GalleryX.profile] using hc a ha
