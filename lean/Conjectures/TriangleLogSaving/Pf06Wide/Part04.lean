import Conjectures.TriangleLogSaving.Pf06Wide.Part02
import Conjectures.TriangleLogSaving.Pf06Wide.Part03

namespace GoldbachResearchWide.PF06
open Finset
noncomputable section

section Field
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem chi_corr_ne (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ x : F, quadraticChar F (x-a) * quadraticChar F (x-b) = -1 := by
  let f (x : F) := 1 + (b-a) * (x-b)⁻¹
  have hi : Function.Injective f := by
    intro x y he
    exact sub_left_inj.mp (inv_injective (mul_left_cancel₀ (sub_ne_zero.mpr hab.symm)
      (add_left_cancel he)))
  have e : Function.Bijective f := ⟨hi,Finite.surjective_of_injective hi⟩
  have eq (x : F) : quadraticChar F (x-a) * quadraticChar F (x-b) + (if x=b then 1 else 0)
      = quadraticChar F (f x) := by
    by_cases hx : x = b
    · simp [f,hx]
    · have hh := sub_ne_zero.mpr hx
      have t : x-a = f x * (x-b) := by
        unfold f
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hh]
        ring
      rw [ite_eq_right hx,add_zero,t,map_mul,mul_assoc,← sq,quadraticChar_sq_one hh,mul_one]
  have u : ∑ x : F, quadraticChar F (f x) = 0 :=
    ((Equiv.ofBijective f e).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  simp_rw [← eq] at u
  rw [sum_add_distrib, sum_ite_eq_of_mem' _ _ _ (mem_univ _)] at u
  exact eq_neg_of_add_eq_zero_left u

theorem chi_corr (hF : ringChar F ≠ 2) (a b : F) :
    ∑ x : F, (quadraticChar F (x-a) : ℝ) * (quadraticChar F (x-b) : ℝ) =
      (if a = b then (Fintype.card F : ℝ) else 0) - 1 := by
  by_cases h : a = b
  · subst b
    have pt (x : F) : (quadraticChar F (x-a) : ℝ) * quadraticChar F (x-a) =
        1 - (if x = a then 1 else 0) := by
      by_cases e : x = a
      · simp [e]
      rw [ite_eq_right e, sub_zero, ← sq]
      exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr e)
    simp_rw [pt]
    rw [sum_sub_distrib, sum_ite_eq_of_mem' _ _ _ (mem_univ _)]
    simp
  · rw [ite_eq_right h,zero_sub]
    exact_mod_cast chi_corr_ne hF h

end Field

def KernelBound {I : Type} [Fintype I] (K : I → I → ℝ) (C : ℝ) : Prop :=
  ∀ w : I → ℝ, (∑ x, (∑ a, K x a * w a)^2) ≤ C * ∑ a, (w a)^2

theorem gram_identity {I : Type} [Fintype I] (K : I → I → ℝ) (w : I → ℝ) :
    (∑ x, (∑ a, K x a * w a)^2) =
      ∑ a, ∑ b, w a * w b * (∑ x, K x a * K x b) := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem gram_bound {I : Type} [Fintype I] [DecidableEq I] {K : I → I → ℝ} {C : ℝ}
    (h : ∀ a b, ∑ x, K x a * K x b = (if a=b then C else 0) - 1) : KernelBound K C := by
  intro w
  rw [gram_identity]
  simp_rw [h,mul_sub,mul_one,sum_sub_distrib]
  have e : (∑ a, ∑ b, w a * w b * (if a=b then C else 0)) = C * (∑ a, (w a)^2) := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp [mul_ite,sq,mul_comm]
  rw [e,← sum_mul_sum]
  exact sub_le_self _ (mul_self_nonneg _)

def jac (m : ℕ) (x : ℤ) : ℝ := (jacobiSym x m : ℝ)

def jk (m : ℕ) (a b : ZMod m) : ℝ := jac m ((a-b).val : ℤ)

theorem jk_eq {m : ℕ} [NeZero m] {x : ℤ} {a b : ZMod m} (he : a-b = (x : ZMod m)) :
    jk m a b = jac m x := by
  unfold jk jac
  rw [he,ZMod.val_intCast,← jacobiSym.mod_left x m]

theorem jk_cast {m : ℕ} [NeZero m] (x y : ℤ) : jk m x y = jac m (x-y) :=
  jk_eq (Int.cast_sub _ _).symm

theorem kernel_prime {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) : KernelBound (jk p) p := by
  have h (x a : ZMod p) : jk p x a = (quadraticChar (ZMod p) (x-a) : ℝ) := by
    unfold jk jac
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,ZMod.natCast_zmod_val]
  apply gram_bound
  intro a b
  simp_rw [h]
  have t : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [chi_corr t, ZMod.card]

section Tensor
variable {I J : Type} [Fintype I] [Fintype J]

theorem KernelBound.transfer {R : I → I → ℝ} {S : J → J → ℝ} {C : ℝ}
    (h : KernelBound S C) (e : I ≃ J) (he : ∀ a b, R a b = S (e a) (e b)) :
    KernelBound R C := by
  intro w
  have t := h (fun a => w (e.symm a))
  rw [← e.sum_comp (fun x => (∑ a, S x a * w (e.symm a))^2),
    ← e.sum_comp (fun a => w (e.symm a)^2)] at t
  have u (x : I) : ∑ b : J, S (e x) b * w (e.symm b) = ∑ a, R x a * w a := by
    rw [← e.sum_comp]
    simp only [he,e.symm_apply_apply]
  simp only [u,e.symm_apply_apply] at t
  exact t

theorem KernelBound.tensor {R : I → I → ℝ} {S : J → J → ℝ} {C D : ℝ}
    (h : KernelBound R C) (h' : KernelBound S D) (hc : 0 ≤ C) :
    KernelBound (fun x y : I × J => R x.1 y.1 * S x.2 y.2) (C*D) := by
  intro w
  let g (y : J) (i : I) := ∑ j, S y j * w (i,j)
  have row (x : I) (y : J) :
      ∑ a : I × J, R x a.1 * S y a.2 * w a = ∑ i, R x i * g y i := by
    rw [Fintype.sum_prod_type]
    simp only [g,mul_sum,mul_assoc]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (fun a => w a ^ 2), sum_comm]
  simp_rw [row]
  refine (sum_le_sum fun y _ => h (g y)).trans ?_
  rw [← mul_sum, mul_assoc, sum_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [mul_sum]
  exact sum_le_sum fun i _ => h' (fun j => w (i,j))

end Tensor

theorem jac_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (x : ℤ) :
    jac (m*n) x = jac m x * jac n x := by
  simp only [jac, jacobiSym.mul_right' _ hm hn, Int.cast_mul]

theorem kernel_coprime {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (km : KernelBound (jk m) m) (kn : KernelBound (jk n) n) :
    KernelBound (jk (m*n)) (m*n : ℕ) := by
  rw [Nat.cast_mul]
  let e := ZMod.chineseRemainder h
  apply (km.tensor kn (Nat.cast_nonneg _)).transfer e.toEquiv
  intro a b
  let x : ℤ := (a-b).val
  have v : e (a-b) = (x : ZMod m × ZMod n) := by
    rw [← map_intCast e]
    simp only [x, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [map_sub] at v
  change jk (m*n) a b = jk m (e a).1 (e b).1 * jk n (e a).2 (e b).2
  rw [jk_eq (x := x) (congrArg Prod.fst v), jk_eq (x := x) (congrArg Prod.snd v)]
  exact jac_mul (NeZero.ne m) (NeZero.ne n) x

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset
noncomputable section

theorem KernelBound.rect {I : Type} [Fintype I] [DecidableEq I] {K : I → I → ℝ} {C : ℝ}
    (hk : KernelBound K C) (A B : Finset I) :
    (∑ x ∈ A, ∑ y ∈ B, K x y)^2 ≤ (A.card : ℝ) * (C * B.card) := by
  let f (x : I) := ∑ y ∈ B, K x y
  have u := hk (fun y => if y ∈ B then 1 else 0)
  have r (x : I) : ∑ y, K x y * (if y ∈ B then 1 else 0) = f x := by
    simp only [mul_ite,mul_one,mul_zero, ← sum_filter]
    simp [f]
  have b : (∑ y : I, (if y ∈ B then (1 : ℝ) else 0)^2) = B.card := by
    simp only [ite_pow,one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), ← sum_filter]
    simp
  simp only [r,b] at u
  have t : ∑ x ∈ A, f x ^ 2 ≤ C * B.card :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)).trans u
  have w := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const,nsmul_eq_mul,mul_one] at w
  exact w.trans (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _))

theorem inj_range_cast {m n : ℕ} [NeZero m] (h : n ≤ m) :
    Set.InjOn (fun j : ℕ => (j : ZMod m)) ↑(range n) := by
  intro i hi j hj e
  have t := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le h),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le h)] at t
  exact t

theorem kernel_range {m u v : ℕ} [NeZero m] (h : KernelBound (jk m) m)
    (hu : u ≤ m) (hv : v ≤ m) :
    (∑ i ∈ range u, ∑ j ∈ range v, jac m ((i : ℤ)-j))^2 ≤ (u : ℝ) * (m * (v : ℝ)) := by
  let f (i : ℕ) : ZMod m := i
  have a : Set.InjOn f ↑(range u) := inj_range_cast hu
  have b : Set.InjOn f ↑(range v) := inj_range_cast hv
  have t := h.rect ((range u).image f) ((range v).image f)
  rw [card_image_of_injOn a, card_image_of_injOn b, card_range,card_range,sum_image a] at t
  have eq (i j : ℕ) : jk m (f i) (f j) = jac m ((i : ℤ)-j) := by
    simpa only [Int.cast_natCast,f] using jk_cast (m := m) (i : ℤ) (j : ℤ)
  simp_rw [sum_image b,eq] at t
  exact t

def box (n : ℕ) (f : ℤ → ℝ) : ℝ :=
  ∑ i ∈ range (2*n), ∑ j ∈ range n, f ((i : ℤ) - j)

theorem box_bound {m n B : ℕ} [NeZero m] (hk : KernelBound (jk m) m)
    (hl : 2*n ≤ m) (hu : m ≤ B^2) :
    box n (jac m) ≤ 2 * (B : ℝ) * n := by
  have u := kernel_range hk hl (show n ≤ m by omega)
  push_cast at u
  have v : (m : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast hu
  have p : (box n (jac m))^2 ≤ (2 * (B : ℝ) * n)^2 := calc
    _ ≤ 2 * (n : ℝ) * ((m : ℝ) * n) := u
    _ ≤ 2 * (n : ℝ) * ((B : ℝ)^2 * n) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg ((B : ℝ) * n)]
  exact le_of_sq_le_sq p (by positivity)

theorem box_jac_sq (m n : ℕ) : box n (fun x => jac m x * jac m x) ≤ 2 * (n : ℝ)^2 := by
  have h (x : ℤ) : jac m x * jac m x ≤ 1 := by
    rcases jacobiSym.trichotomy x m with e|e|e <;> norm_num [jac,e]
  unfold box
  refine le_trans (b := ∑ _i ∈ range (2*n), ∑ _j ∈ range n, (1 : ℝ))
    (sum_le_sum fun i _ => sum_le_sum fun j _ => h _) ?_
  simp
  nlinarith

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset
noncomputable section

variable {I : Type} [DecidableEq I]

def energy (n : ℕ) (A : Finset I) (d : I → ℕ) :=
  box n (fun x => (∑ i ∈ A, jac (d i) x)^2)

omit [DecidableEq I] in
theorem box_sum (n : ℕ) (A : Finset I) (f : I → ℤ → ℝ) :
    box n (fun x => ∑ i ∈ A, f i x) = ∑ i ∈ A, box n (f i) := by
  unfold box
  simp_rw [sum_comm (s := range n) (t := A)]
  rw [sum_comm]

omit [DecidableEq I] in
theorem energy_expand (n : ℕ) (A : Finset I) (d : I → ℕ) :
    energy n A d = ∑ i ∈ A, ∑ j ∈ A, box n (fun x => jac (d i) x * jac (d j) x) := by
  unfold energy
  simp_rw [sq,sum_mul_sum]
  rw [box_sum n A (fun i x => ∑ j ∈ A, jac (d i) x * jac (d j) x)]
  exact sum_congr rfl fun i _ => box_sum n A (fun j x => jac (d i) x * jac (d j) x)

omit [DecidableEq I] in
theorem energy_lower {n : ℕ} {A : Finset I} {d : I → ℕ} {H : Finset ℕ}
    (hn : ∀ a ∈ H, a ≤ n) (hw : ∀ i ∈ A, ∀ a ∈ H, jac (d i) (a : ℤ) = 1) :
    (n : ℝ) * H.card * (A.card : ℝ)^2 ≤ energy n A d := by
  let f (x : ℤ) := (∑ i ∈ A, jac (d i) x)^2
  have e (a : ℕ) (ha : a ∈ H) : f a = (A.card : ℝ)^2 := by
    unfold f
    rw [sum_congr (s₂ := A) (g := fun _ => (1 : ℝ)) rfl (fun i hi => hw i hi a ha)]
    simp
  have row (j : ℕ) (hj : j ∈ range n) :
      (H.card : ℝ) * (A.card : ℝ)^2 ≤ ∑ i ∈ range (2*n), f ((i : ℤ)-j) := by
    have sub : H.image (fun a => a+j) ⊆ range (2*n) := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (by have := hn a ha; have := mem_range.mp hj; omega)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => f ((i : ℤ)-j)) sub
      (fun _ _ _ => sq_nonneg _))
    rw [sum_image (by exact fun a _ b _ he => Nat.add_right_cancel he)]
    rw [← nsmul_eq_mul,← sum_const]
    apply le_of_eq
    exact sum_congr rfl fun a ha => by rw [Nat.cast_add, add_sub_cancel_right, e a ha]
  unfold energy box
  rw [sum_comm]
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_assoc] using sum_le_sum row

theorem energy_upper {n B : ℕ} {A : Finset I} {d : I → ℕ}
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      box n (fun x => jac (d i) x * jac (d j) x) ≤ 2 * (B : ℝ) * n) :
    energy n A d ≤ (A.card : ℝ) * ((A.card : ℝ) * (2 * (B : ℝ) * n) + 2 * (n : ℝ)^2) := by
  rw [energy_expand,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  have t (j : I) (hj : j ∈ A) :
      box n (fun x => jac (d i) x * jac (d j) x) ≤
        2 * (B : ℝ) * n + (if i=j then 2 * (n : ℝ)^2 else 0) := by
    by_cases he : i=j
    · subst j
      rw [ite_eq_left rfl]
      exact (box_jac_sq _ _).trans (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right he,add_zero]
      exact h i hi j hj he
  have u := sum_le_sum t
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq_of_mem _ _ _ hi] at u
  exact u

theorem sieve_bound {n B : ℕ} {A : Finset I} {d : I → ℕ} {H : Finset ℕ}
    (np : 0 < n) (hn : ∀ a ∈ H, a ≤ n) (hw : ∀ i ∈ A, ∀ a ∈ H, jac (d i) (a : ℤ) = 1)
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      box n (fun x => jac (d i) x * jac (d j) x) ≤ 2 * (B : ℝ) * n) :
    A.card * H.card ≤ 2*B*A.card + 2*n := by
  rcases Nat.eq_zero_or_pos A.card with emp|ap
  · simp [emp]
  have t := (energy_lower hn hw).trans (energy_upper h)
  have u : (A.card : ℝ) * H.card ≤ 2 * (B : ℝ) * A.card + 2 * n := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (n : ℝ) * A.card)
    linarith
  exact_mod_cast u

theorem quadratic_sieve {n B : ℕ} {A : Finset I} {d : I → ℕ} {H : Finset ℕ}
    (np : 0 < n) (hn : ∀ a ∈ H, a ≤ n) (hw : ∀ i ∈ A, ∀ a ∈ H, jac (d i) (a : ℤ) = 1)
    (hd : ∀ i ∈ A, 0 < d i ∧ d i ≤ B ∧ ∀ [NeZero (d i)], KernelBound (jk (d i)) (d i))
    (hc : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (d i).Coprime (d j) ∧ 2*n ≤ d i * d j) :
    A.card * H.card ≤ 2*B*A.card + 2*n := by
  refine sieve_bound np hn hw ?_
  intro i hi j hj ne
  obtain ⟨pi,ui,ki⟩ := hd i hi
  obtain ⟨pj,uj,kj⟩ := hd j hj
  obtain ⟨cp,low⟩ := hc i hi j hj ne
  let : NeZero (d i) := ⟨pi.ne'⟩
  let : NeZero (d j) := ⟨pj.ne'⟩
  have hk := kernel_coprime cp ki kj
  have upper : d i * d j ≤ B^2 := by rw [sq]; exact Nat.mul_le_mul ui uj
  simp_rw [← jac_mul pi.ne' pj.ne']
  exact box_bound hk low upper

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset
noncomputable section

theorem fiber_match {V : Type} [DecidableEq V] {g : ℕ → V} {A B : Finset ℕ}
    (eq : ∀ v, freq g A v = freq g B v) :
    ∃ f : ℕ → ℕ, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ B ∧ g a = g (f a) := by
  let e (v : V) : ↥(A.filter fun a => g a = v) ≃ ↥(B.filter fun b => g b = v) :=
    equivOfCardEq (eq v)
  let f (a : ℕ) := if ha : a ∈ A then
    (e (g a) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩).val else 0
  have hf (a : ℕ) (ha : a ∈ A) (v : V) (hv : g a = v) :
      f a = (e v ⟨a,mem_filter.mpr ⟨ha,hv⟩⟩).val := by
    subst v
    exact dite_eq_left ha
  have mem (a : ℕ) (ha : a ∈ A) : f a ∈ B ∧ g a = g (f a) := by
    have t := mem_filter.mp (e (g a) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩).property
    rw [hf a ha _ rfl]
    exact ⟨t.1,t.2.symm⟩
  refine ⟨f,?_,mem⟩
  intro a ha b hb h
  have u := (mem b hb).2.trans ((congrArg g h.symm).trans (mem a ha).2.symm)
  rw [hf a ha _ rfl, hf b hb _ u] at h
  exact congrArg Subtype.val ((e (g a)).injective (Subtype.ext h))

theorem max_match (X k : ℕ) (ok : Valid X k) :
    ∃ (z : ℕ) (A : Finset ℕ) (r : ℕ → ℕ),
      A.card = capacity X k ∧ Set.InjOn r A ∧
      ∀ q ∈ A, q ∈ primes X ∧ r q ∈ primes X ∧ q ≤ z ∧ z < r q ∧ passes k (q * r q) := by
  obtain ⟨z,_,hz⟩ := exists_mem_eq_sup (cuts X) (cuts_ne X)
    (cap (row primeTable k) (primes X))
  obtain ⟨A,hA,B,hB,ca,_,e⟩ :=
    pair_at (row primeTable k) (primes X) (d := capacity X k) (z := z) hz.le
  obtain ⟨r,hi,hr⟩ := fiber_match e
  refine ⟨z,A,r,ca,hi,?_⟩
  intro q hq
  obtain ⟨hq',l⟩ := mem_filter.mp (hA hq)
  obtain ⟨hr',u⟩ := mem_filter.mp (hB (hr q hq).1)
  exact ⟨hq',hr',l,lt_of_not_ge u,(row_eq_iff ok hq' hr').mp (hr q hq).2⟩

theorem kernel_pair {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (q2 : q ≠ 2) (r2 : r ≠ 2) (ne : q ≠ r) [NeZero (q*r)] :
    KernelBound (jk (q*r)) (q*r : ℕ) := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact r.Prime := ⟨hr⟩
  exact kernel_coprime ((Nat.coprime_primes hq hr).mpr ne) (kernel_prime q2) (kernel_prime r2)

theorem capacity_sieve {X k n : ℕ} (hx : 2 ≤ X) (ok : Valid X k)
    (np : 0 < n) (nu : 2*n ≤ X^4) {H : Finset ℕ} (hn : ∀ a ∈ H, a ≤ n)
    (hp : ∀ d : ℕ, passes k d → ∀ a ∈ H, jac d (a : ℤ) = 1) :
    capacity X k * H.card ≤ 8*X^2*capacity X k + 2*n := by
  obtain ⟨z,A,r,ca,inj,ha⟩ := max_match X k ok
  let d (i : ℕ) := i * r i
  have bounds (i : ℕ) (hi : i ∈ A) : X^2 ≤ d i ∧ d i ≤ 4*X^2 ∧
      i.Prime ∧ (r i).Prime ∧ i ≠ 2 ∧ r i ≠ 2 ∧ i ≤ z ∧ z < r i := by
    obtain ⟨a,b,c,t,_⟩ := ha i hi
    obtain ⟨a',pa⟩ := mem_filter.mp a
    obtain ⟨b',pb⟩ := mem_filter.mp b
    obtain ⟨l,u⟩ := mem_Ioc.mp a'
    obtain ⟨l',u'⟩ := mem_Ioc.mp b'
    have up : d i ≤ 4*X^2 := (Nat.mul_le_mul u u').trans (by ring_nf; exact le_rfl)
    exact ⟨by rw [sq]; exact Nat.mul_le_mul l.le l'.le,up,pa,pb,by omega,by omega,c,t⟩
  rw [← ca,show 8*X^2 = 2*(4*X^2) by ring]
  refine quadratic_sieve (d := d) np hn (fun i hi => hp _ (ha i hi).2.2.2.2) ?_ ?_
  · intro i hi
    obtain ⟨hl,hu,p,q,u,v,a,b⟩ := bounds i hi
    exact ⟨Nat.mul_pos p.pos q.pos,hu,by intro inst; exact kernel_pair p q u v (by omega)⟩
  · intro i hi j hj ne
    obtain ⟨li,_,pi,qi,_,_,ai,bi⟩ := bounds i hi
    obtain ⟨lj,_,pj,qj,_,_,aj,bj⟩ := bounds j hj
    have nr : r i ≠ r j := fun he => ne (inj hi hj he)
    constructor
    · unfold d
      rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
      exact ⟨⟨(Nat.coprime_primes pi pj).mpr ne,(Nat.coprime_primes pi qj).mpr (by omega)⟩,
        ⟨(Nat.coprime_primes qi pj).mpr (by omega),(Nat.coprime_primes qi qj).mpr nr⟩⟩
    · exact nu.trans ((show X^4 = X^2*X^2 by ring).le.trans (Nat.mul_le_mul li lj))

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset
noncomputable section

def atom (u : Finset ℕ) := ∏ j ∈ u, primeCol j

theorem prime_dvd_atom (i : ℕ) (u : Finset ℕ) : primeCol i ∣ atom u ↔ i ∈ u := by
  have pi : (primeCol i).Prime := Nat.prime_nth_prime _
  induction u using Finset.induction_on with
  | empty => simp [atom,pi.ne_one]
  | @insert j u hj ih =>
    have pj : (primeCol j).Prime := Nat.prime_nth_prime _
    have hi : Function.Injective primeCol := Nat.nth_injective Nat.infinite_setOfPred_prime
    unfold atom at ih ⊢
    rw [prod_insert hj, pi.dvd_mul, Nat.prime_dvd_prime_iff_eq pi pj,hi.eq_iff, mem_insert]
    exact or_congr Iff.rfl ih

theorem atom_inj : Function.Injective atom := by
  intro u v e
  ext i
  rw [← prime_dvd_atom,← prime_dvd_atom,e]

theorem atom_jac {d k : ℕ} (h : passes k d) {u : Finset ℕ} (hu : u ⊆ range k) :
    jac d (atom u) = 1 := by
  have hv : jacobiSym (atom u) d = 1 := by
    induction u using Finset.induction_on with
    | empty => simp [atom,jacobiSym.one_left]
    | @insert j u hj ih =>
      have hjk := mem_range.mp (hu (mem_insert_self j _))
      have t := ih ((subset_insert j u).trans hu)
      unfold atom at t ⊢
      rw [prod_insert hj,Nat.cast_mul,jacobiSym.mul_left,h _ hjk,t,mul_one]
  simp [jac,hv]

theorem valid_count {k y : ℕ} (h : k ≤ y.primeCounting) : Valid y k :=
  fun _ hj => Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (n := y+1) (p := Nat.Prime)
    (hj.trans_le h))

theorem sieve_choose {X k r y : ℕ} (hx : 2 ≤ X) (hy : 0 < y) (hyx : y ≤ X)
    (hk : k ≤ y.primeCounting) (hu : 2*y^r ≤ X^4) :
    capacity X k * k.choose r ≤ 8*X^2*capacity X k + 2*y^r := by
  let H := ((range k).powersetCard r).image atom
  have e : H.card = k.choose r := by
    unfold H
    rw [card_image_of_injective _ atom_inj,card_powersetCard,card_range]
  have ok : Valid y k := valid_count hk
  have small : ∀ a ∈ H, a ≤ y^r := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨sub,c⟩ := mem_powersetCard.mp hu
    unfold atom
    exact (prod_le_prod (g := fun _ => y) fun j hj => ok j (mem_range.mp (sub hj))).trans
      (by rw [prod_const,c])
  rw [← e]
  refine capacity_sieve hx (fun j hj => (ok j hj).trans hyx) (pow_pos hy r) hu small ?_
  intro d hp a ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  exact atom_jac hp (mem_powersetCard.mp hu).1

theorem choose_lower {h k r : ℕ} (hp : 0 < h) (hr : 0 < r) (hk : 2*h*r ≤ k) :
    h^r ≤ k.choose r := by
  have u : r ≤ h*r := Nat.le_mul_of_pos_left r hp
  have t : h*r ≤ k+1-r := by rw [mul_assoc] at hk; omega
  have a := (Nat.pow_le_pow_left t r).trans (Nat.pow_sub_le_descFactorial k r)
  rw [mul_pow,Nat.descFactorial_eq_factorial_mul_choose,mul_comm r.factorial] at a
  exact Nat.le_of_mul_le_mul_right
    (a.trans (Nat.mul_le_mul_left _ (Nat.factorial_le_pow r))) (pow_pos hr r)

theorem capacity_products {X k h b r : ℕ} (hx : 2 ≤ X) (hh : 0 < h) (hb : 0 < b)
    (hr : 0 < r) (hp : 2*h*r ≤ k) (hk : 2*h*r ≤ (h*b).primeCounting)
    (hy : h*b ≤ X) (hu : 2*(h*b)^r ≤ X^4) (hc : 16*X^2 ≤ h^r) :
    capacity X k ≤ 4*b^r := by
  let j := 2*h*r
  apply le_trans (capacity_antitone X hp)
  have s := sieve_choose (r := r) hx (Nat.mul_pos hh hb) hy hk hu
  have l := Nat.mul_le_mul_left (capacity X j) (choose_lower hh hr (le_refl j))
  have e : capacity X j * h^r ≤ 8*X^2*capacity X j + 2*(h*b)^r := l.trans s
  rw [mul_pow] at e
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hh r)
  nlinarith [Nat.mul_le_mul_right (capacity X j) hc]

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset Filter
noncomputable section

def period (k : ℕ) := 4 * atom (range k)

theorem period_pos (k : ℕ) : 0 < period k := by
  apply Nat.mul_pos (by decide)
  exact prod_pos fun j _ => (show (primeCol j).Prime from Nat.prime_nth_prime _).pos

theorem same_residue {W X q r k : ℕ} (hx : 2 ≤ X) (hd : period k ∣ W)
    (hq : q ∈ primes X) (hr : r ∈ primes X) (e : q ≡ r [MOD W]) :
    row primeTable k q = row primeTable k r := by
  have oq := (mem_filter.mp hq).2.odd_of_ne_two
    (by have := (mem_Ioc.mp (mem_filter.mp hq).1).1; omega)
  have or' := (mem_filter.mp hr).2.odd_of_ne_two
    (by have := (mem_Ioc.mp (mem_filter.mp hr).1).1; omega)
  funext j
  have dv : 4*primeCol j ∣ W :=
    (Nat.mul_dvd_mul_left 4 ((prime_dvd_atom j (range k)).mpr (mem_range.mpr j.isLt))).trans hd
  have u : q % (4*primeCol j) = r % (4*primeCol j) := Nat.ModEq.of_dvd dv e
  simp only [row,primeTable,jacobiSym.mod_right' (primeCol j) oq,
    jacobiSym.mod_right' (primeCol j) or',u]

theorem strip_le_totient {W X k : ℕ} (hx : 2 ≤ X) (hw : 0 < W) (hX : W ≤ X)
    (hd : period k ∣ W) (d : Word k → ℕ) :
    (strip (row primeTable k) (primes X) d W).card ≤ W.totient := by
  rw [Nat.totient_eq_card_coprime]
  apply card_le_card_of_injOn (fun a => a % W)
  · intro a h
    have ha := (mem_filter.mp h).1
    obtain ⟨m,p⟩ := mem_filter.mp ha
    have ua := hX.trans_lt (mem_Ioc.mp m).1
    have cp := p.coprime_iff_not_dvd.mpr (fun dv => (not_le.mpr ua) (Nat.le_of_dvd hw dv))
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt a hw),?_⟩
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec,Nat.gcd_comm]
    exact cp
  · intro a ha b hb e
    obtain ⟨pa,la,ua⟩ := mem_filter.mp ha
    obtain ⟨pb,lb,ub⟩ := mem_filter.mp hb
    have v := same_residue hx hd pa pb e
    rw [v] at la ua
    exact Nat.ModEq.eq_of_abs_lt e (abs_lt.mpr ⟨by omega,by omega⟩)

theorem period_capacity {W X k : ℕ} (hx : 2 ≤ X) (hw : 0 < W) (hX : W ≤ X)
    (hd : period k ∣ W) :
    size X ≤ W.totient + 2 * (X/W+2) * capacity X k := by
  obtain ⟨d,e⟩ := median_cover (row primeTable k)
    (P := primes X) (X := X) (filter_subset _ _) hw
  exact e.trans (Nat.add_le_add_right (strip_le_totient hx hw hX hd d) _)

theorem period_multiple {Q n : ℕ} (hq : 0 < Q) (hn : Q ≤ n) :
    ∃ W : ℕ, Q ∣ W ∧ 64*n < W ∧ W ≤ 65*n := by
  refine ⟨Q*(64*n/Q+1),dvd_mul_right _ _,Nat.lt_mul_div_succ _ hq,?_⟩
  rw [mul_add,mul_one]
  have := Nat.mul_div_le (64*n) Q
  omega

theorem period_full {W X k : ℕ} (hx : 2 ≤ X) (hl : 16 ≤ Real.log X)
    (hn : (X : ℝ) ≤ 8 * size X * Real.log X) (hp : 0 < size X)
    (hw : 64 * size X < W) (hX : W ≤ X) (hd : period k ∣ W)
    (hs : 2*W.totient ≤ size X) : quota X ≤ capacity X k := by
  have hw' : 0 < W := by omega
  have a := period_capacity hx hw' hX hd
  have b : size X ≤ 4 * (X/W+2) * capacity X k := by
    rw [show 4 = 2*2 by decide,mul_assoc 2 2, mul_assoc 2]
    omega
  have v : 4 * ((X/W : ℕ) : ℝ) ≤ Real.log X / 2 := by
    have t : (X/W : ℕ)*(64*size X) ≤ X :=
      (Nat.mul_le_mul_left _ hw.le).trans (Nat.div_mul_le_self X W)
    have e : ((X/W : ℕ) : ℝ) * (64 * (size X : ℝ)) ≤ X := by exact_mod_cast t
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (size X : ℝ))
    nlinarith
  have g : (size X : ℝ) ≤ (Real.log X) * capacity X k := calc
    _ ≤ (4 : ℝ) * (((X/W : ℕ) : ℝ)+2) * capacity X k := by exact_mod_cast b
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  apply Nat.floor_le_of_le
  exact (div_le_iff₀ (by linarith : 0 < Real.log X)).mpr (by rwa [mul_comm])

theorem short_full : ∃ D : ℕ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ,
    D * period k ≤ size X → gap X k = quota X := by
  obtain ⟨D,p,s⟩ := sparse_modulus 130
  refine ⟨D,p,?_⟩
  filter_upwards [eventually_size,eventually_quota,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 520)] with X h hq hl
  change 520 ≤ Real.log X at hl
  obtain ⟨hx,_,hn,_⟩ := h
  have t : 65*size X ≤ X := by
    have u := size_log_upper (show 0 < X by omega)
    have a : (65 : ℝ)*size X ≤ X := by nlinarith [Nat.cast_nonneg (α := ℝ) (size X)]
    exact_mod_cast a
  intro k hk
  have pos := Nat.mul_pos p (period_pos k)
  obtain ⟨W,dw,w,w'⟩ := period_multiple pos hk
  have r := s W (by omega) ((dvd_mul_right D _).trans dw)
  rw [gap_eq hq.2,min_eq_left]
  exact period_full (by omega) (by linarith) hn (pos.trans_le hk) w (w'.trans t)
    ((dvd_mul_left _ D).trans dw) (by omega)

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset
noncomputable section

abbrev RootFamily := (p : ℕ) → ZMod p

def rootBit (p : ℕ) (z : ZMod p) : ℝ :=
  if jacobiSym (z.val : ℤ) p = -1 then -1 else 1

def shifted (u : RootFamily) : Signs := fun p a => rootBit p (u p - a)

def offset (D t : ℕ) : RootFamily := fun p => -(t : ZMod p) * (D : ZMod p)⁻¹

def testPrimes (k D : ℕ) : Finset ℕ := ((range k).image primeCol).filter fun p => ¬ p ∣ D

theorem shifted_binary (u : RootFamily) (T : Finset ℕ) : Binary (shifted u) T := by
  intro p _ a
  unfold shifted rootBit
  split <;> simp

theorem test_size (k D : ℕ) : (testPrimes k D).card ≤ k :=
  (card_filter_le _ _).trans (card_image_le.trans (card_range k).le)

theorem test_info {k D y p : ℕ} (hD : 8 ∣ D) (h : Valid y k)
    (hp : p ∈ testPrimes k D) : p.Prime ∧ 2 < p ∧ p ≤ y := by
  obtain ⟨hm,nd⟩ := mem_filter.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  have pp : (primeCol j).Prime := Nat.prime_nth_prime _
  have ne : primeCol j ≠ 2 := fun e => nd (e.symm ▸ (show 2 ∣ D from dvd_trans (by decide) hD))
  exact ⟨pp,lt_of_le_of_ne pp.two_le ne.symm,h _ (mem_range.mp hj)⟩

theorem character_of_rootBit {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : rootBit p a = rootBit p b) : quadraticChar (ZMod p) a = quadraticChar (ZMod p) b := by
  unfold rootBit at h
  simp only [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,
    ZMod.natCast_zmod_val] at h
  have ca := sq_eq_one_iff.mp (quadraticChar_sq_one ha)
  have cb := sq_eq_one_iff.mp (quadraticChar_sq_one hb)
  rcases ca with e|e <;> rcases cb with f|f <;> norm_num [e,f] at h <;> rw [e,f]

theorem offset_eq {D t p q : ℕ} [hp : Fact p.Prime] (nd : ¬p ∣ D) (e : q % D = t) :
    -(D : ZMod p) * (offset D t p - ((q/D : ℕ) : ZMod p)) = (q : ZMod p) := by
  have nz : (D : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp nd
  have a := Nat.div_add_mod q D
  rw [e] at a
  have b : (D : ZMod p) * ((q/D : ℕ) : ZMod p) + t = (q : ZMod p) := by
    rw [← Nat.cast_mul,← Nat.cast_add,a]
  unfold offset
  calc
    _ = (D : ZMod p) * ((q/D : ℕ) : ZMod p) + (t : ZMod p) * ((D : ZMod p) * (D : ZMod p)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ nz,mul_one,b]

theorem offset_char {X D t p q : ℕ} [hp : Fact p.Prime] (nd : ¬p ∣ D)
    (e : q % D = t) (hq : q ∈ primes X) (hu : p ≤ X) :
    offset D t p - ((q/D : ℕ) : ZMod p) ≠ 0 := by
  intro he
  have h := offset_eq (p := p) nd e
  rw [he,mul_zero,eq_comm,ZMod.natCast_eq_zero_iff] at h
  have eq := (Nat.prime_dvd_prime_iff_eq hp.out (mem_filter.mp hq).2).mp h
  have := (mem_Ioc.mp (mem_filter.mp hq).1).1
  omega

theorem shifted_char {X D t p q r : ℕ} (pp : p.Prime) (nd : ¬p ∣ D)
    (eq : q % D = t) (er : r % D = t) (hq : q ∈ primes X) (hr : r ∈ primes X) (hu : p ≤ X)
    (e : shifted (offset D t) p (q/D) = shifted (offset D t) p (r/D)) :
    jacobiSym (q : ℤ) p = jacobiSym (r : ℤ) p := by
  let : Fact p.Prime := ⟨pp⟩
  have u := character_of_rootBit (offset_char nd eq hq hu) (offset_char nd er hr hu) e
  simp only [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast]
  rw [← offset_eq nd eq,← offset_eq nd er,map_mul,map_mul,u]

theorem row_of_symbols {X D t k q r : ℕ} (hx : 2 ≤ X) (hD : 8 ∣ D)
    (hq : q ∈ primes X) (hr : r ∈ primes X) (eq : q % D = t) (er : r % D = t)
    (e : ∀ p ∈ testPrimes k D, jacobiSym (q : ℤ) p = jacobiSym (r : ℤ) p) :
    row primeTable k q = row primeTable k r := by
  have oq := (mem_filter.mp hq).2.odd_of_ne_two
    (by have := (mem_Ioc.mp (mem_filter.mp hq).1).1; omega)
  have or' := (mem_filter.mp hr).2.odd_of_ne_two
    (by have := (mem_Ioc.mp (mem_filter.mp hr).1).1; omega)
  have em : q ≡ r [MOD D] := eq.trans er.symm
  have d4 : 4 ∣ D := dvd_trans (by decide) hD
  have e4 : q % 4 = r % 4 := Nat.ModEq.of_dvd d4 em
  funext j
  let p := primeCol j
  have pp : p.Prime := Nat.prime_nth_prime _
  have same : jacobiSym (p : ℤ) q = jacobiSym (p : ℤ) r := by
    by_cases hd : p ∣ D
    · have dv : 4*p ∣ D := by
        rcases eq_or_ne p 2 with h|h
        · rw [h]; exact hD
        have c : Nat.Coprime 4 p :=
          (Nat.coprime_two_left.mpr (pp.odd_of_ne_two h)).pow_left 2
        exact c.mul_dvd_of_dvd_of_dvd d4 hd
      have a : q % (4*p) = r % (4*p) := Nat.ModEq.of_dvd dv em
      rw [jacobiSym.mod_right' p oq,jacobiSym.mod_right' p or',a]
    · have pe : p ≠ 2 := fun a => hd (by rw [a]; exact dvd_trans (by decide) hD)
      have o := Nat.odd_iff.mp (pp.odd_of_ne_two pe)
      have m : p ∈ testPrimes k D :=
        mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_range.mpr j.isLt,rfl⟩,hd⟩
      rw [← jacobiSym.quadratic_reciprocity_if o (Nat.odd_iff.mp oq),
          ← jacobiSym.quadratic_reciprocity_if o (Nat.odd_iff.mp or'),e4,
          e p m]
  change decide (jacobiSym (p : ℤ) q = -1) = decide (jacobiSym (p : ℤ) r = -1)
  rw [same]

theorem label_row {X D t k q r : ℕ} (hx : 2 ≤ X) (hD : 8 ∣ D) (ok : Valid X k)
    (hq : q ∈ primes X) (hr : r ∈ primes X) (eq : q % D = t) (er : r % D = t)
    (e : label (shifted (offset D t)) (testPrimes k D) (q/D) =
      label (shifted (offset D t)) (testPrimes k D) (r/D)) :
    row primeTable k q = row primeTable k r := by
  apply row_of_symbols hx hD hq hr eq er
  intro p hp
  obtain ⟨pp,_,hu⟩ := test_info hD ok hp
  exact shifted_char pp (mem_filter.mp hp).2 eq er hq hr hu
    ((label_iff (shifted_binary _ _) _ _).mp e p hp)

theorem plain_row {X k q r : ℕ} (hx : 2 ≤ X) (ok : Valid X k)
    (hq : q ∈ primes X) (hr : r ∈ primes X) (eq : q % 8 = r % 8)
    (e : label (shifted 0) (testPrimes k 8) q = label (shifted 0) (testPrimes k 8) r) :
    row primeTable k q = row primeTable k r := by
  apply row_of_symbols hx (dvd_refl 8) hq hr eq rfl
  intro p hp
  obtain ⟨pp,_,hu⟩ := test_info (dvd_refl 8) ok hp
  have nd : ¬ p ∣ 1 := pp.not_dvd_one
  apply shifted_char pp nd (Nat.mod_one q) (Nat.mod_one r) hq hr hu
  have z : offset 1 0 = 0 := by funext y; simp [offset]
  rw [z,Nat.div_one,Nat.div_one]
  exact (label_iff (shifted_binary _ _) _ _).mp e p hp

end
end GoldbachResearchWide.PF06
