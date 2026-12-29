import Mathlib

open Finset Polynomial
open scoped ComplexConjugate
namespace MSId
noncomputable def wt (q : ℂ) (n : ℕ) := if n = 0 then (q+1)⁻¹ else (q^n)⁻¹
def recu (q x : ℂ) (a : ℕ → ℂ) : Prop :=
  a 1 = (q+1)⁻¹ * x * a 0 ∧ ∀ n, a (n+2) = x * a (n+1) - q * a n

lemma wr {q x y : ℂ} (hq : q ≠ 0) {a b : ℕ → ℂ} (ha : recu q x a)
    (hb : recu q y b) (n : ℕ) :
    (x-y) * (∑ i ∈ range (n+1), wt q i * a i * b i) =
      (a (n+1)*b n-a n*b (n+1))/q^n := by
  induction n with
  | zero =>
    rw [sum_range_one,pow_zero,div_one,ha.1,hb.1]
    simp only [wt,if_true]
    ring
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,ha.2 n,hb.2 n]
    rw [show wt q (n+1) = (q^(n+1))⁻¹ by simp [wt],pow_succ]
    field_simp
    ring

lemma conjugate {q x : ℂ} (hq : conj q = q) {a : ℕ → ℂ} (ha : recu q x a) :
    recu q (star x) (fun i => star (a i)) := by
  constructor
  · simp only [Complex.star_def,ha.1,map_mul,map_inv₀,map_add,hq,map_one]
  · intro n
    simp only [Complex.star_def,ha.2,map_sub,map_mul,hq]

lemma positive {Q : ℕ} (hp : 0 < Q) (a : ℕ → ℂ) (h : a 0 = 1) (n : ℕ) :
    (∑ i ∈ range (n+1), wt Q i * a i * star (a i)) ≠ 0 := by
  let u := fun i : ℕ => (if i = 0 then ((Q:ℝ)+1)⁻¹ else ((Q:ℝ)^i)⁻¹) * Complex.normSq (a i)
  have eq : ∀ i, wt Q i * a i * star (a i) = (u i : ℂ) := by
    intro i
    rw [mul_assoc,Complex.star_def,Complex.mul_conj]
    unfold u wt
    split <;> push_cast <;> rfl
  have hpos : 0 < ∑ i ∈ range (n+1), u i := by
    refine sum_pos' (fun i _ => ?_) ⟨0,mem_range.mpr (by omega),?_⟩
    · unfold u
      have := Complex.normSq_nonneg (a i)
      split <;> positivity
    · simp [u,h]
      positivity
  simp_rw [eq]
  rw [← Complex.ofReal_sum]
  exact_mod_cast hpos.ne'

lemma simple {p : Polynomial ℂ} {a : ℂ} (hp : p.eval a = 0)
    (hd : (derivative p).eval a ≠ 0) : p.rootMultiplicity a = 1 := by
  have ne : p ≠ 0 := fun h => hd (by simp [h])
  have h := (rootMultiplicity_pos ne).mpr (show p.IsRoot a from hp)
  have h' : ¬ 1 < p.rootMultiplicity a := fun hlt =>
    hd ((one_lt_rootMultiplicity_iff_isRoot ne).mp hlt).2
  omega

lemma noescape {Q : ℕ} {x : ℂ} {a : ℕ → ℂ} (ha : recu Q x a) (h : a 0 = 1)
    (n : ℕ) (hx : a n = 0) : ‖x‖ < (Q:ℝ)+1 := by
  by_contra! he
  have mono (i : ℕ) : 1 ≤ ‖a i‖ ∧ ‖a i‖ ≤ ‖a (i+1)‖ := by
    induction i with
    | zero =>
      rw [ha.1,h,norm_one,mul_one,norm_mul,norm_inv,
        show ‖(Q:ℂ)+1‖ = (Q:ℝ)+1 by
          rw [← Nat.cast_one (R := ℂ),← Nat.cast_add,Complex.norm_natCast];simp]
      exact ⟨le_rfl,(le_inv_mul_iff₀ (by positivity : 0 < (Q:ℝ)+1)).mpr (by simpa using he)⟩
    | succ i ih =>
      refine ⟨ih.1.trans ih.2,?_⟩
      have u := norm_sub_norm_le (x*a (i+1)) ((Q:ℂ)*a i)
      rw [norm_mul,norm_mul,Complex.norm_natCast,← ha.2 i] at u
      linarith only [u,mul_le_mul_of_nonneg_left ih.2 (Nat.cast_nonneg (α := ℝ) Q),
        mul_le_mul_of_nonneg_right he (norm_nonneg (a (i+1)))]
  have := (mono n).1
  rw [hx,norm_zero] at this
  norm_num at this

lemma deriv_eq {q x : ℂ} (hq : q ≠ 0) {a d : ℕ → ℂ} (ha : recu q x a)
    (h0 : a 0 = 1) (d0 : d 0 = 0) (d1 : d 1 = (q+1)⁻¹)
    (hr : ∀ n, d (n+2) = a (n+1) + x*d (n+1) - q*d n) (n : ℕ) :
    (∑ i ∈ range (n+1), wt q i * a i * a i) =
    (d (n+1)*a n-d n*a (n+1))/q^n := by
  induction n with
  | zero => simp [wt,h0,d0,d1]
  | succ n ih =>
    rw [sum_range_succ,ih,hr n,ha.2 n,
      show wt q (n+1) = (q^(n+1))⁻¹ by simp [wt],pow_succ]
    field_simp
    ring

lemma vdm (m T N : ℕ) (z c : Fin m → ℂ) (hz : Function.Injective z)
    (h0 : ∀ i, z i ≠ 0) (hc : c ≠ 0) (hm : m ≤ N) :
    0 < ∑ n ∈ range N, ‖∑ i, c i * z i ^ (T+n)‖ ^ 2 := by
  by_contra! h
  have h1 := (sum_eq_zero_iff_of_nonneg (s := range N)
    (f := fun n => ‖∑ i, c i * z i ^ (T+n)‖ ^ 2) (fun _ _ => sq_nonneg _)).mp
    (le_antisymm h (sum_nonneg fun _ _ => sq_nonneg _))
  have eq : (fun i => c i * z i ^ T) = (0 : Fin m → ℂ) := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz
    intro i
    have he := h1 i (mem_range.mpr (i.isLt.trans_le hm))
    simpa [pow_add,mul_assoc] using he
  apply hc
  funext i
  simpa [h0] using congrFun eq i

lemma wave {q a : ℂ} (hq : q ≠ 0) (h1 : q+1 ≠ 0) (ha : a ≠ 0) (h2 : a^2 ≠ q^2) :
    recu q (a+q/a) (fun n => a^n + (q*(1-a^2)/(q^2-a^2))*(q/a)^n) := by
  have hd : q^2 - a^2 ≠ 0 := sub_ne_zero.mpr h2.symm
  constructor
  · simp only [pow_one,pow_zero]
    field_simp
    ring
  · intro n
    simp only [pow_add,pow_one]
    generalize (q/a)^n = u
    generalize a^n = v
    field_simp
    ring

set_option maxHeartbeats 1800000 in
lemma spectrum (Q : ℕ) (hQ : 1 < Q) (U : ℕ → Polynomial ℂ)
    (h0 : U 0 = 1) (h1 : U 1 = C (((Q:ℂ)+1)⁻¹) * X)
    (hr : ∀ n, U (n+2) = X * U (n+1) - C (Q:ℂ) * U n) (N : ℕ) :
    ∃ S : Finset ℝ, S.card = N ∧
      (∀ x ∈ S, |x| < (Q : ℝ) + 1) ∧
      (∀ x : ℂ, (U N).eval x = 0 ↔ ∃ y ∈ S, x = (y : ℂ)) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ∑ i ∈ range N, wt Q i * (U i).eval (x : ℂ) * (U i).eval (y : ℂ) = 0 := by
  classical
  have hp : 0 < Q := by omega
  have hq : (Q:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have ht : (Q:ℂ)+1 ≠ 0 := by exact_mod_cast (show Q+1 ≠ 0 by omega)
  have hc : conj (Q:ℂ) = Q := by simp
  have deg (n : ℕ) : (U n).natDegree = n := by
    induction n using Nat.twoStepInduction with
    | zero => simp [h0]
    | one => rw [h1,natDegree_C_mul_X _ (inv_ne_zero ht)]
    | more n h k =>
      have ne : U (n+1) ≠ 0 := ne_zero_of_natDegree_gt (by rw [k];omega : 0 < _)
      rw [hr,natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_mul ne,k]
      rw [natDegree_C_mul hq,natDegree_X_mul ne,h,k]
      omega
  have hn : U N ≠ 0 := by
    by_cases he : N = 0
    · simp [he,h0]
    · exact ne_zero_of_natDegree_gt (show 0 < (U N).natDegree by rw [deg];omega)
  let a (x : ℂ) (n : ℕ) := (U n).eval x
  have u0 (x : ℂ) : a x 0 = 1 := by simp [a,h0]
  have recA (x : ℂ) : recu Q x (a x) := by
    constructor
    · simp [a,h0,h1]
    · intro n; simp [a,hr]
  have real (x : ℂ) (hx : a x N = 0) : (x.re:ℂ) = x := by
    obtain _|n := N
    · exact (one_ne_zero ((u0 x).symm.trans hx)).elim
    have w := wr hq (recA x) (conjugate hc (recA x)) n
    rw [hx,star_zero,zero_mul,mul_zero,sub_zero,zero_div] at w
    have he : x - star x = 0 := (mul_eq_zero.mp w).resolve_right (positive hp _ (u0 x) n)
    exact Complex.conj_eq_iff_re.mp (sub_eq_zero.mp he).symm
  have cr (x : ℂ) (hx : a x N = 0) (i) : star (a x i) = a x i := by
    have he : star x = x := Complex.conj_eq_iff_re.mpr (real x hx)
    have co := conjugate hc (recA x)
    rw [he] at co
    induction i using Nat.twoStepInduction with
    | zero => simp [u0]
    | one => rw [(recA x).1,u0];simp [Complex.star_def,show conj x = x from he]
    | more i p q =>
      change (fun k => star (a x k)) (i+2) = _
      rw [co.2 i,(recA x).2 i]
      simp only [p,q]
  have nod : (U N).roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro x
    rw [count_roots]
    by_contra! h
    obtain ⟨hrx,hdx⟩ := (one_lt_rootMultiplicity_iff_isRoot hn).mp h
    let d := fun i => (derivative (U i)).eval x
    change a x N = 0 at hrx
    change d N = 0 at hdx
    have der (n) : d (n+2) = a x (n+1) + x*d (n+1) - Q*d n := by
      simp [d,a,hr,derivative_mul]
    have realA := cr x hrx
    obtain _|n := N
    · exact one_ne_zero ((u0 x).symm.trans hrx)
    have he := deriv_eq (d := d) hq (recA x) (u0 x)
      (by simp [d,h0]) (by simp [d,h1,derivative_mul]) der n
    rw [hrx,hdx,zero_mul,mul_zero,sub_zero,zero_div] at he
    have pos := positive hp _ (u0 x) n
    simp_rw [realA] at pos
    exact pos he
  let A := (U N).roots.toFinset
  have mem (x : ℂ) : x ∈ A ↔ a x N = 0 := by
    rw [show A = _ from rfl,Multiset.mem_toFinset,mem_roots hn]
    rfl
  let S := A.image Complex.re
  have spec (x : ℝ) (hx : x ∈ S) : a x N = 0 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [real y ((mem y).mp hy)]
    exact (mem y).mp hy
  refine ⟨S,?_,?_,?_,?_⟩
  · have inj : Set.InjOn Complex.re (↑A) := by
      intro x hx y hy e
      rw [← real x ((mem x).mp hx),← real y ((mem y).mp hy),e]
    unfold S A
    rw [card_image_of_injOn inj,Multiset.toFinset_card_of_nodup nod,
      splits_iff_card_roots.mp (IsAlgClosed.splits _),deg]
  · intro x hx
    simpa using noescape (recA (x:ℂ)) (u0 _) N (spec x hx)
  · intro x
    constructor
    · intro hx
      exact ⟨x.re,mem_image_of_mem _ ((mem x).mpr hx),(real x hx).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact spec y hy
  · intro x hx y hy hne
    have hX := spec x hx
    have hY := spec y hy
    obtain _|n := N
    · simp
    have w := wr hq (recA (x:ℂ)) (recA (y:ℂ)) n
    rw [hX,hY,zero_mul,mul_zero,sub_zero,zero_div] at w
    exact (mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))
end MSId
open MSId
set_option maxHeartbeats 1800000 in

theorem Conjectures.Liuxiv.MaassSelbergEisenstein : (∀ (Q : ℕ), 1 < Q →
  let q : ℂ := Q
  let M := fun a : ℂ => q * (1 - a^2) / (q^2 - a^2)
  let E := fun (a : ℂ) (n : ℕ) => a^n + M a * (q/a)^n
  let L := fun a : ℂ => a + q/a
  let w := fun n : ℕ => if n = 0 then (q+1)⁻¹ else (q^n)⁻¹
  let C := Polynomial.C (R := ℂ)
  let X : Polynomial ℂ := Polynomial.X
  let P := C q * (1-X^2)
  let D := C (q^2) - X^2
  (∀ a : ℂ, a ≠ 0 → a^2 ≠ 1 → a^2 ≠ q^2 →
    M a * M (q/a) = 1 ∧ ∀ n, E a n = M a * E (q/a) n) ∧
  (∀ a : ℂ, a^2 = q^2 →
    D.rootMultiplicity a = 1 ∧ P.eval a ≠ 0 ∧
    ∀ n : ℕ, (D * X^(2*n) + P * C (q^n)).eval a ≠ 0) ∧
  P * (C q * (X^2 - C (q^2))) = D * (C (q^2) * (X^2-1)) ∧
  (∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a^2 ≠ q^2 → b^2 ≠ q^2 →
    ∀ N : ℕ, (L a - star (L b)) *
      (∑ n ∈ Finset.range (N+1), w n * E a n * star (E b n)) =
      (E a (N+1) * star (E b N) - E a N * star (E b (N+1))) / q^N) ∧
  (∀ U : ℕ → Polynomial ℂ, U 0 = 1 → U 1 = C ((q+1)⁻¹) * X →
    (∀ n, U (n+2) = X * U (n+1) - C q * U n) →
    ∀ N, ∃ S : Finset ℝ, S.card = N ∧
      (∀ x ∈ S, |x| < (Q : ℝ) + 1) ∧
      (∀ x : ℂ, (U N).eval x = 0 ↔ ∃ y ∈ S, x = (y : ℂ)) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ∑ i ∈ Finset.range N, w i * (U i).eval (x : ℂ) * (U i).eval (y : ℂ) = 0) ∧
  (∀ (m T N : ℕ) (z c : Fin m → ℂ), Function.Injective z →
    (∀ i, z i ≠ 0) → c ≠ 0 → m ≤ N →
    0 < ∑ n ∈ Finset.range N, ‖∑ i, c i * z i ^ (T+n)‖ ^ 2)) := by
  classical
  intro Q hQ q M E L w C X P D
  have hq : q ≠ 0 := by unfold q;exact_mod_cast (show Q ≠ 0 by omega)
  have ht : q+1 ≠ 0 := by unfold q;exact_mod_cast (show Q+1 ≠ 0 by omega)
  have hs : q^2 ≠ 1 := by
    unfold q
    exact_mod_cast (show Q^2 ≠ 1 by nlinarith)
  have hc : conj q = q := by simp [q]
  refine ⟨?_,?_,?_,?_,spectrum Q hQ,vdm⟩
  · intro a ha h1 h2
    have hd : q^2-a^2 ≠ 0 := sub_ne_zero.mpr h2.symm
    have hn : q^2-(q/a)^2 ≠ 0 := by
      intro e
      field_simp at e
      apply h1
      apply mul_left_cancel₀ (pow_ne_zero 2 hq)
      linear_combination e
    have mm : M a*M (q/a) = 1 := by
      unfold M
      field_simp
      ring
    refine ⟨mm,fun n => ?_⟩
    have he : q / (q / a) = a := by field_simp
    unfold E
    rw [he,mul_add,← mul_assoc,mm,one_mul,add_comm]
  · intro a ha
    have an : a ≠ 0 := by
      rintro rfl
      exact (pow_ne_zero 2 hq) (ha.symm.trans (by simp))
    have ed : D.eval a = 0 := by simp [D,C,X,ha]
    have ep : P.eval a ≠ 0 := by simp [P,C,X,ha,hq,sub_ne_zero.mpr hs.symm]
    refine ⟨simple ed ?_,ep,fun n => ?_⟩
    · simp [D,C,X,derivative_pow,an]
    · simp only [eval_add,eval_mul,ed,zero_mul,zero_add,C,eval_C]
      exact mul_ne_zero ep (pow_ne_zero _ hq)
  · unfold P D C
    rw [map_pow]
    ring
  · intro a b ha hb ha' hb' n
    exact wr hq (wave hq ht ha ha') (conjugate hc (wave hq ht hb hb')) n
