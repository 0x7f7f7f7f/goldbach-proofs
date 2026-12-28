import Mathlib

/-!
# Digits of equal-characteristic principal units

Finite jets suffice for all the algebra. Each positive degree is reached
by one prime-free index and one Frobenius step. Its change of coordinate
is the corresponding Frobenius twist of the given basis. Compactness
then upgrades surjectivity at each finite precision to surjectivity.
-/
noncomputable section
namespace PrincipalDigits
open PowerSeries

abbrev D (p : ℕ) := {d : ℕ // 0 < d ∧ ¬p ∣ d}
abbrev A (p f : ℕ) [Fact p.Prime] := D p → Fin f → ℤ_[p]

variable {p f : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]

lemma splitDegree (p : ℕ) [h : Fact p.Prime] (j : ℕ) (hj : 0 < j) :
    ∃! a : D p × ℕ, j = a.1.val * p ^ a.2 := by
  have hval (d : D p) (k : ℕ) : (d.val * p ^ k).factorization p = k := by
    rw [Nat.factorization_mul d.property.1.ne' (pow_ne_zero _ h.out.ne_zero),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd d.property.2,
      Nat.factorization_pow_self h.out,zero_add]
  obtain ⟨k,d,hd,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj.ne' p h.out.ne_one
  rw [mul_comm] at he
  let u : D p := ⟨d,Nat.pos_of_ne_zero (fun e => hd (e.symm ▸ dvd_zero p)),hd⟩
  refine ⟨(u,k),he,?_⟩
  rintro ⟨v,l⟩ (hv : j = v.val * p ^ l)
  have h' : v.val * p ^ l = u.val * p ^ k := hv.symm.trans he
  have hl : l = k := by rw [← hval v l,h',hval]
  subst l
  have hvu : v = u := Subtype.ext (Nat.eq_of_mul_eq_mul_right (pow_pos h.out.pos k) h')
  rw [hvu]

def J (n : ℕ) (K : Type) [Field K] :=
  Ideal.Quotient.mk (Ideal.span {(X : PowerSeries K)^n})

lemma jet {n : ℕ} {s t : PowerSeries K} :
    J n K s = J n K t ↔ ∀ i < n, coeff i s = coeff i t := by
  simp only [J, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff,
    map_sub, sub_eq_zero]

def unitAt (d : ℕ) (c : K) : PowerSeries K := 1 - C c * X^d

lemma trunc_unit {d n : ℕ} (h : n ≤ d) (c : K) : J n K (unitAt d c) = 1 := by
  rw [← map_one (J n K),jet]
  intro i hi
  rw [unitAt,map_sub,coeff_C_mul_X_pow,ite_eq_right (ne_of_lt (hi.trans_le h)),sub_zero]

lemma unit_sum {n : ℕ} (hn : 0 < n) (c a : K) :
    J (n+1) K (unitAt n (c+a)) = J (n+1) K (unitAt n c) * J (n+1) K (unitAt n a) := by
  rw [← map_mul]
  unfold J
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
  refine (pow_dvd_pow X (show n+1 ≤ n+n by omega)).trans ?_
  rw [pow_add]
  refine ⟨-(C c * C a),?_⟩
  simp only [unitAt,map_add]
  ring

lemma unit_many {n : ℕ} (hn : 0 < n) (s : ℕ) (c : K) :
    J (n+1) K (unitAt n c)^s = J (n+1) K (unitAt n (s • c)) := by
  induction s with
  | zero => simp [unitAt]
  | succ s ih => rw [pow_succ _ s,ih,succ_nsmul,unit_sum hn]

variable [CharP K p]

lemma unit_pow (p : ℕ) [Fact p.Prime] [CharP K p] (c : K) (d k : ℕ) :
    unitAt d c ^ (p^k) = unitAt (d*p^k) (c^(p^k)) := by
  let : CharP (PowerSeries K) p := charP_of_injective_ringHom
    (C : K →+* PowerSeries K).injective p
  rw [unitAt,sub_pow_expChar_pow,one_pow,mul_pow,← map_pow,← pow_mul]
  rfl

def twist [Fintype K] [Algebra (ZMod p) K] (k : ℕ) : K ≃ₗ[ZMod p] K :=
  { (iterateFrobeniusEquiv K p k).toAddEquiv with
    map_smul' := fun c x => ZMod.map_smul (iterateFrobeniusEquiv K p k) c x }

lemma twist_apply [Fintype K] [Algebra (ZMod p) K] (k : ℕ) (x : K) :
    twist (p := p) k x = x^(p^k) := by rfl

def digit (m : ℕ) (x : ℤ_[p]) := (PadicInt.toZModPow m x).val

lemma mod_dvd {x : ℤ_[p]} {k : ℕ} :
    (p : ℤ_[p])^k ∣ x ↔ PadicInt.toZModPow k x = 0 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]

lemma digit_sub (x : ℤ_[p]) (m : ℕ) : (p : ℤ_[p])^m ∣ x - digit m x := by
  rw [mod_dvd,map_sub,map_natCast,digit,ZMod.natCast_zmod_val,sub_self]

lemma one_digit (y : ℤ_[p]) : (p : ℤ_[p]) ∣ y - (PadicInt.toZMod y).val := by
  rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]

lemma residue_pow {n d k a b : ℕ} (c : K) (hn : n ≤ d * p^k)
    (h : (p : ℤ_[p])^k ∣ (a : ℤ_[p]) - b) :
    J n K (unitAt d c ^ a) = J n K (unitAt d c ^ b) := by
  rw [mod_dvd,map_sub,map_natCast,map_natCast,sub_eq_zero,ZMod.natCast_eq_natCast_iff] at h
  rw [map_pow,map_pow]
  apply pow_eq_pow_of_modEq h
  rw [← map_pow,unit_pow]
  exact trunc_unit hn _

lemma big_pow (p : ℕ) [h : Fact p.Prime] {d m : ℕ} (hd : 0 < d) : m < d * p^m :=
  (Nat.lt_two_pow_self).trans_le ((Nat.pow_le_pow_left h.out.two_le m).trans
    (Nat.le_mul_of_pos_left _ hd))

def read (x : A p f) (d : ℕ) (e : Fin f) :=
  if h : 0 < d ∧ ¬p ∣ d then x ⟨d,h⟩ e else 0

def piece (b : Fin f → K) (m : ℕ) (x : A p f) (d : ℕ) (e : Fin f) :=
  unitAt d (b e) ^ digit m (read x d e)

def P (b : Fin f → K) (m : ℕ) (x : A p f) :=
  ∏ d ∈ Finset.range m, ∏ e : Fin f, piece b m x d e

omit [CharP K p] in
lemma invalid {d : ℕ} (h : ¬(0 < d ∧ ¬p ∣ d)) (b : Fin f → K)
    (m : ℕ) (x : A p f) (e : Fin f) : piece b m x d e = 1 := by
  simp [piece,read,h,digit]

lemma stable (b : Fin f → K) (x : A p f) {n m : ℕ} (h : n ≤ m) :
    J n K (P b n x) = J n K (P b m x) := by
  simp only [P,map_prod]
  refine Eq.trans ?_ (Finset.prod_subset (Finset.range_mono h) (f :=
    fun d => ∏ e, J n K (piece b m x d e)) ?_)
  · refine Finset.prod_congr rfl fun d _ => Finset.prod_congr rfl fun e _ => ?_
    by_cases hd : 0 < d ∧ ¬p ∣ d
    · apply residue_pow _ (big_pow p (m := n) hd.1).le
      simpa only [sub_sub_sub_cancel_left] using
        dvd_sub ((pow_dvd_pow (p : ℤ_[p]) h).trans (digit_sub (read x d e) m))
          (digit_sub (read x d e) n)
    · rw [invalid hd,invalid hd]
  · intro d _ hd
    refine Finset.prod_eq_one fun e _ => ?_
    rw [piece,map_pow,trunc_unit (Nat.le_of_not_gt (mt Finset.mem_range.mpr hd)),one_pow]

lemma same (b : Fin f → K) (x : A p f) {i m : ℕ} (h : i < m) :
    coeff i (P b (i+1) x) = coeff i (P b m x) := jet.mp (stable b x h) i (Nat.lt_succ_self i)

def phi (b : Fin f → K) (x : A p f) := PowerSeries.mk (fun i => coeff i (P b (i+1) x))

lemma agree (b : Fin f → K) (x : A p f) (n : ℕ) :
    J n K (phi b x) = J n K (P b n x) := by
  apply jet.mpr
  intro i hi
  rw [phi,coeff_mk]
  exact same b x hi

lemma phi_zero (b : Fin f → K) : phi b (0 : A p f) = 1 := by
  ext i
  refine (jet (n := i+1)).mp ?_ i (Nat.lt_succ_self i)
  rw [agree]
  have h (d : ℕ) (e : Fin f) : read (0 : A p f) d e = 0 := by simp [read]
  simp [P,piece,h,digit]

omit [CharP K p] in
lemma phi_const (b : Fin f → K) (x : A p f) : constantCoeff (phi b x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,phi,coeff_mk]
  have h : ¬(0 < (0:ℕ) ∧ ¬p ∣ 0) := by simp
  simp [P,invalid h]

lemma phi_add (b : Fin f → K) (x y : A p f) :
    phi b (x+y) = phi b x * phi b y := by
  ext i
  refine (jet (n := i+1)).mp ?_ i (Nat.lt_succ_self i)
  rw [agree,map_mul,agree,agree]
  simp only [P,map_prod,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ => Finset.prod_congr rfl fun e _ => ?_
  by_cases hd : 0 < d ∧ ¬p ∣ d
  · rw [← map_mul,piece,piece,piece,← pow_add]
    apply residue_pow _ (big_pow p (m := i+1) hd.1).le
    rw [mod_dvd,map_sub,sub_eq_zero,Nat.cast_add,map_add]
    simp [digit,read,hd]
  · simp only [invalid hd,map_one,mul_one]

def Deep (n : ℕ) (x : A p f) : Prop :=
  ∀ d e k, d.val * p^k < n → (p : ℤ_[p])^(k+1) ∣ x d e

lemma deep_order {n : ℕ} {x : A p f} (h : Deep n x) (d : D p) (k : ℕ)
    (hk : ∀ i < k, d.val*p^i < n) (e : Fin f) : (p : ℤ_[p])^k ∣ x d e := by
  cases k with
  | zero => simp
  | succ k => exact h d e k (hk k (Nat.lt_succ_self k))

lemma quiet {n : ℕ} {x : A p f} (h : Deep n x) (d : D p) (e : Fin f) (c : K)
    (hd : ∀ i, n ≠ d.val*p^i) :
    J (n+1) K (piece (fun _ => c) (n+1) x d.val e) = 1 := by
  have he : ∃ i : ℕ, n < d.val * p^i := ⟨n,big_pow p d.property.1⟩
  let i := Nat.find he
  have hi : n < d.val * p^i := Nat.find_spec he
  have hu : (p : ℤ_[p])^i ∣ x d e :=
    deep_order h d i (fun l hl => lt_of_le_of_ne (not_lt.mp (Nat.find_min he hl)) (hd l).symm) e
  have hil : i ≤ n := Nat.find_min' he (big_pow p d.property.1)
  have hv := dvd_sub hu ((pow_dvd_pow (p : ℤ_[p]) (hil.trans n.le_succ)).trans (digit_sub (x d e) (n+1)))
  rw [sub_sub_cancel] at hv
  simp only [piece,read,dite_eq_left d.property]
  rw [residue_pow (a := digit _ _) (b := 0) c hi (by simpa using hv),pow_zero,map_one]

variable [Algebra (ZMod p) K]

lemma front (d : D p) (k : ℕ) (y : ℤ_[p]) (c : K) {n : ℕ}
    (hn : n = d.val*p^k) :
    J (n+1) K (unitAt d.val c ^ digit (n+1) ((p : ℤ_[p])^k * y)) =
      J (n+1) K (unitAt n (PadicInt.toZMod y • c^(p^k))) := by
  have hk : k < n := hn.symm ▸ big_pow p d.property.1
  have hn' : 0 < n := by omega
  have hs : n+1 ≤ d.val*p^(k+1) := by
    rw [pow_succ,← mul_assoc,← hn]
    exact Nat.succ_le_of_lt (lt_mul_of_one_lt_right hn' hp.out.one_lt)
  let z := (PadicInt.toZMod y).val
  have hz : (p : ℤ_[p])^(k+1) ∣ (p : ℤ_[p])^k*y - ↑(p^k*z) := by
    rw [Nat.cast_mul,Nat.cast_pow,← mul_sub,pow_succ]
    exact mul_dvd_mul_left _ (one_digit y)
  have hh := dvd_sub hz ((pow_dvd_pow (p : ℤ_[p]) (Nat.succ_le_succ hk.le)).trans
    (digit_sub ((p : ℤ_[p])^k * y) (n+1)))
  rw [sub_sub_sub_cancel_left] at hh
  rw [residue_pow c hs hh,pow_mul,unit_pow,← hn,map_pow,unit_many hn']
  have he : z • c^(p^k) = PadicInt.toZMod y • c^(p^k) := by
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod p),show (z : ZMod p) = _ from
      ZMod.natCast_zmod_val (PadicInt.toZMod y)]
  rw [he]

lemma leading {n : ℕ} {x : A p f} (h : Deep n x) (d : D p) (k : ℕ)
    (hn : n = d.val*p^k) (y : Fin f → ℤ_[p]) (hy : ∀ e, x d e = (p : ℤ_[p])^k * y e)
    (b : Fin f → K) :
    J (n+1) K (phi b x) =
      J (n+1) K (unitAt n (∑ e, PadicInt.toZMod (y e) • (b e)^(p^k))) := by
  have hpos : 0 < n := hn.symm ▸ mul_pos d.property.1 (pow_pos hp.out.pos _)
  have hd : d.val < n+1 := Nat.lt_succ_of_le (hn.symm ▸ Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _))
  rw [agree,P,map_prod,Finset.prod_eq_single_of_mem d.val (Finset.mem_range.mpr hd)]
  · rw [map_prod]
    have hsum (s : Finset (Fin f)) :
        ∏ e ∈ s, J (n+1) K (piece b (n+1) x d.val e) =
          J (n+1) K (unitAt n (∑ e ∈ s, PadicInt.toZMod (y e) • (b e)^(p^k))) := by
      induction s using Finset.induction_on with
      | empty => simp [unitAt]
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi,Finset.sum_insert hi,unit_sum hpos,ih]
        simp only [piece,read,dite_eq_left d.property,hy]
        rw [front d k _ _ hn]
    exact hsum _
  · intro m _ hne
    rw [map_prod]
    refine Finset.prod_eq_one fun e _ => ?_
    by_cases hm : 0 < m ∧ ¬p ∣ m
    · apply quiet h (⟨m,hm⟩ : D p) e (b e)
      intro i hi
      have eq : ((⟨m,hm⟩ : D p),i) = (d,k) := (splitDegree p n hpos).unique hi hn
      exact hne (congrArg (fun a : D p × ℕ => a.1.val) eq)
    · rw [invalid hm,map_one]

lemma strict_before (d : D p) {i k : ℕ} (h : i < k) : d.val * p^i < d.val * p^k :=
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.out.one_lt h) d.property.1

variable [Fintype K] (b : Module.Basis (Fin f) (ZMod p) K)

lemma independent (k : ℕ) : LinearIndependent (ZMod p) (fun e => (b e)^(p^k)) :=
  (b.map (twist k)).linearIndependent

lemma test (x : A p f) (n : ℕ) : J n K (phi b x) = 1 ↔ Deep n x := by
  induction n with
  | zero =>
    constructor
    · intro _ d e k hk
      omega
    · intro _
      rw [← map_one (J 0 K),jet]
      exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      constructor
      · intro _ d e k hk
        have := mul_pos d.property.1 (pow_pos hp.out.pos k)
        omega
      · intro _
        rw [← map_one (J 1 K),jet]
        intro i hi
        rw [show i = 0 by omega,coeff_zero_eq_constantCoeff_apply,phi_const,
          coeff_zero_eq_constantCoeff_apply,map_one]
    obtain ⟨⟨d,k⟩,hk,_⟩ := splitDegree p n (Nat.pos_of_ne_zero hn)
    change n = d.val*p^k at hk
    have step (h : Deep n x) :
        J (n+1) K (phi b x) = 1 ↔ ∀ e, (p : ℤ_[p])^(k+1) ∣ x d e := by
      choose y hy using deep_order h d k (fun i hi => hk.symm ▸ strict_before d hi)
      rw [leading h d k hk y hy]
      let v := fun e => PadicInt.toZMod (y e)
      have div (e : Fin f) : (p : ℤ_[p])^(k+1) ∣ x d e ↔ v e = 0 := by
        rw [hy,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)),
          ← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
          ← PadicInt.ker_toZMod,RingHom.mem_ker]
      simp only [div]
      constructor
      · intro he
        rw [← map_one (J (n+1) K),jet] at he
        have hu := he n n.lt_succ_self
        rw [unitAt,map_sub,coeff_C_mul_X_pow,ite_eq_left rfl,sub_eq_self] at hu
        exact Fintype.linearIndependent_iff.mp (independent b k) v hu
      · intro he
        change ∀ e, PadicInt.toZMod (y e) = 0 at he
        simp [he,unitAt]
    constructor
    · intro he
      have h : Deep n x := by
        apply ih.mp
        rw [← map_one (J _ K),jet] at he ⊢
        exact fun i hi => he i (by omega)
      intro l e i hl
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with ht | ht
      · exact h l e i ht
      · have heq : (l,i) = (d,k) := (splitDegree p n (Nat.pos_of_ne_zero hn)).unique ht.symm hk
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
        exact (step h).mp he e
    · intro h
      exact (step (fun l e i hi => h l e i (hi.trans n.lt_succ_self))).mpr
        (fun e => h d e k (by omega))

lemma raise (n : ℕ) (hn : 0 < n) (c : K) :
    ∃ x : A p f, J (n+1) K (phi b x) = J (n+1) K (unitAt n c) := by
  obtain ⟨⟨d,k⟩,hk,_⟩ := splitDegree p n hn
  change n = d.val*p^k at hk
  let B := b.map (twist k)
  let y := fun e => ((B.repr c e).val : ℤ_[p])
  let x : A p f := fun l e => if l = d then (p : ℤ_[p])^k * y e else 0
  have hx : Deep n x := by
    intro l e i hi
    by_cases h : l = d
    · subst l
      have hil : i < k := by
        by_contra! hn'
        have h' := Nat.mul_le_mul_left d.val (Nat.pow_le_pow_right hp.out.pos hn')
        omega
      simp only [x,ite_eq_left rfl]
      exact (pow_dvd_pow _ hil).trans (dvd_mul_right _ _)
    · simp [x,h]
  refine ⟨x,?_⟩
  rw [leading hx d k hk y (by intro e; simp [x])]
  have hv (e : Fin f) : PadicInt.toZMod (y e) = B.repr c e := by
    simp only [y,map_natCast,ZMod.natCast_zmod_val]
  have hr : (∑ e, PadicInt.toZMod (y e) • (b e)^(p^k)) = c := by
    simp only [hv]
    exact B.sum_repr c
  rw [hr]

lemma onto_jet (t : PowerSeries K) (ht : constantCoeff t = 1) (n : ℕ) :
    ∃ x : A p f, J n K (phi b x) = J n K t := by
  induction n with
  | zero => exact ⟨0,jet.mpr (fun i h => False.elim (Nat.not_lt_zero i h))⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases hn : n = 0
    · subst n
      refine ⟨x,jet.mpr ?_⟩
      intro i hi
      rw [show i = 0 by omega,coeff_zero_eq_constantCoeff_apply,phi_const,
        coeff_zero_eq_constantCoeff_apply,ht]
    let c := coeff n (phi b x) - coeff n t
    obtain ⟨z,hz⟩ := raise b n (Nat.pos_of_ne_zero hn) c
    refine ⟨x+z,?_⟩
    rw [phi_add,map_mul,hz,← map_mul,jet]
    intro i hi
    rw [unitAt,mul_sub,mul_one,← mul_assoc,map_sub]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [jet.mp hx i h,(X_pow_dvd_iff.mp (dvd_mul_left (X^n) (phi b x * C c))) i h,sub_zero]
    · have he (s : PowerSeries K) : coeff i (s * X^i) = constantCoeff s := by
        simpa only [zero_add,coeff_zero_eq_constantCoeff_apply] using coeff_mul_X_pow s i 0
      rw [he,map_mul,phi_const,one_mul,constantCoeff_C]
      exact sub_sub_cancel _ _

lemma inject : Function.Injective (fun x : A p f => phi b x) := by
  intro x y h
  change phi b x = phi b y at h
  have H : phi b (x-y) = 1 := by rw [sub_eq_add_neg,phi_add,h,← phi_add,add_neg_cancel,phi_zero]
  have hd (n : ℕ) : Deep n (x-y) := (test b _ n).mp (by rw [H,map_one])
  apply sub_eq_zero.mp
  funext d e
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  change PadicInt.toZModPow k ((x-y) d e) = PadicInt.toZModPow k 0
  rw [map_zero,← mod_dvd]
  exact (pow_dvd_pow _ k.le_succ).trans (hd _ d e k (Nat.lt_succ_self _))

lemma cutoff (n : ℕ) (k : D p → ℕ) (hk : ∀ d, n ≤ d.val*p^(k d) ∧
    ∀ i < k d, d.val*p^i < n) (x : A p f) :
    (∀ i < n, coeff i (phi b x) = coeff i 1) ↔ ∀ d e, (p : ℤ_[p])^k d ∣ x d e := by
  rw [← jet,map_one,test]
  refine ⟨fun h d => deep_order h d _ (hk d).2,?_⟩
  intro h d e i hi
  have hil : i < k d := by
    by_contra! hn'
    exact hi.not_ge ((hk d).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos hn')))
  exact (pow_dvd_pow _ hil).trans (h d e)

open Filter Topology

lemma digit_lc (m : ℕ) : IsLocallyConstant (fun x : ℤ_[p] => digit m x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  filter_upwards [Metric.ball_mem_nhds x (show (0:ℝ) < (p:ℝ)^(-(m:ℤ)) by positivity)] with y hy
  rw [Metric.mem_ball,dist_eq_norm] at hy
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ m).mp hy.le
  rw [← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero] at h
  rw [digit,digit,h]

omit [Fintype K] [Algebra (ZMod p) K] [CharP K p] in
lemma p_lc (c : Fin f → K) (m : ℕ) : IsLocallyConstant (fun x : A p f => P c m x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
  intro x
  have hm : ∀ᶠ y : A p f in 𝓝 x, ∀ d ∈ Finset.range m, ∀ e : Fin f,
      digit m (read y d e) = digit m (read x d e) := by
    refine (eventually_all_finset _).mpr fun d _ => eventually_all.mpr fun e => ?_
    by_cases hd : 0 < d ∧ ¬p ∣ d
    · simp only [read,dite_eq_left hd]
      exact ((digit_lc m).comp_continuous
        (show Continuous (fun y : A p f => y ⟨d,hd⟩ e) by fun_prop)).eventually_eq x
    · simp [read,hd]
  filter_upwards [hm] with y hy
  refine Finset.prod_congr rfl fun d hd => Finset.prod_congr rfl fun e _ => ?_
  rw [piece,piece,hy d hd e]

omit [Fintype K] [Algebra (ZMod p) K] [CharP K p] in
lemma coeff_lc (c : Fin f → K) (i : ℕ) :
    IsLocallyConstant (fun x : A p f => coeff i (phi c x)) := by
  simp only [phi,coeff_mk]
  exact (p_lc c (p := p) (i+1)).comp (coeff i)

lemma onto (t : PowerSeries K) (ht : constantCoeff t = 1) : ∃ x : A p f, phi b x = t := by
  let S := fun n => {x : A p f | ∀ i < n, coeff i (phi b x) = coeff i t}
  have hc (n) : IsClosed (S n) := by
    rw [show S n = ⋂ i, ⋂ (_ : i < n), {x : A p f | coeff i (phi b x) = coeff i t} by
          ext; simp [S]]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
    exact ((coeff_lc (p := p) b i).isClopen_fiber (coeff i t)).isClosed
  have he (n) : (S n).Nonempty := by
    obtain ⟨x,hx⟩ := onto_jet b t ht n
    exact ⟨x,jet.mp hx⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun n _ h i hi => h i (hi.trans n.lt_succ_self)) he (hc 0).isCompact hc
  exact ⟨x,PowerSeries.ext (fun i => Set.mem_iInter.mp hx (i+1) i i.lt_succ_self)⟩

open MeasureTheory

/-- Two invariant probabilities correspond under a continuous change from
additive to multiplicative coordinates. No multiplicative group structure
on the target needs to be registered to apply this version. -/
lemma transport {G V : Type} [AddCommGroup G] [TopologicalSpace G] [ContinuousAdd G]
    [TopologicalSpace V] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology G]
    (m : V → V → V) (u : G ≃ₜ V) (hu : ∀ a b, u (a+b) = m (u a) (u b))
    (μ : Measure G) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ a : G, ∀ s : Set G, MeasurableSet s → μ ((fun x => a+x) ⁻¹' s) = μ s)
    (hn : ∀ a : V, ∀ s : Set V, MeasurableSet s → ν (m a ⁻¹' s) = ν s) :
    Measure.map u μ = ν := by
  ext s hs
  rw [Measure.map_apply u.continuous.measurable hs]
  let Z := (fun z : G × V => u (z.1 + u.symm z.2)) ⁻¹' s
  have hz : MeasurableSet Z := by
    have hf : Measurable (fun z : G × V => u (z.1 + u.symm z.2)) :=
      u.continuous.measurable.comp (measurable_fst.add (u.symm.continuous.measurable.comp measurable_snd))
    exact hf hs
  have ra (a : G) : ν (Prod.mk a ⁻¹' Z) = ν s := by
    have he : Prod.mk a ⁻¹' Z = m (u a) ⁻¹' s := by ext x; simp [Z,hu]
    rw [he,hn _ _ hs]
  have cb (v : V) : μ ((fun x => (x,v)) ⁻¹' Z) = μ (u ⁻¹' s) := by
    have he : (fun x => (x,v)) ⁻¹' Z = (fun x => u.symm v+x) ⁻¹' (u ⁻¹' s) := by
      ext x
      change u (x+u.symm v) ∈ s ↔ u (u.symm v+x) ∈ s
      rw [add_comm]
    rw [he,hm _ _ (u.continuous.measurable hs)]
  have eq := (Measure.prod_apply_symm (μ := μ) (ν := ν) hz).symm.trans (Measure.prod_apply hz)
  simpa only [cb,ra,lintegral_const,measure_univ,mul_one] using eq

end PrincipalDigits

open PrincipalDigits PowerSeries in
theorem Conjectures.EdgePublic.HcPrincipalUnitPowerLatticeCoordinates : (by
  classical
  exact (∀ (p : ℕ) [Fact p.Prime] (f : ℕ) (K : Type) [Field K] [Fintype K]
      [Algebra (ZMod p) K] [TopologicalSpace K] [DiscreteTopology K]
      (b : Module.Basis (Fin f) (ZMod p) K),
    let D := {d : ℕ // 0 < d ∧ ¬p ∣ d}
    let A := D → Fin f → ℤ_[p]
    let U := {s : PowerSeries K // PowerSeries.constantCoeff s = 1}
    letI : TopologicalSpace U := TopologicalSpace.induced
      (fun s : U => fun i : ℕ => PowerSeries.coeff i s.val) inferInstance
    letI : MeasurableSpace U := borel U
    letI : MeasurableSpace A := borel A
    let mul := fun x y : U => (⟨x.val * y.val, by
      rw [map_mul, x.property, y.property, one_mul]⟩ : U)
    let eqn := fun (n : ℕ) (s t : PowerSeries K) =>
      ∀ i < n, PowerSeries.coeff i s = PowerSeries.coeff i t
    let u := fun (d : ℕ) e =>
      (1 : PowerSeries K) - PowerSeries.C (b e) * PowerSeries.X ^ d
    let get := fun (x : A) (d : ℕ) (e : Fin f) =>
      if h : (0 < d ∧ ¬p ∣ d) then x ⟨d,h⟩ e else 0
    let prod := fun (n : ℕ) (x : A) =>
      ∏ d ∈ Finset.range n, ∏ e : Fin f, (u d e) ^
        (PadicInt.toZModPow (p := p) n (get x d e)).val
    (∀ j : ℕ, 0 < j → ∃! a : D × ℕ, j = a.1.val * p ^ a.2) ∧
    (∀ k : ℕ, LinearIndependent (ZMod p) (fun e => (b e) ^ (p ^ k)) ∧
      ∀ d : D, ∀ e, let s := (u d.val e) ^ (p ^ k) - 1
      eqn (d.val * p ^ k) s 0 ∧
      PowerSeries.coeff (d.val * p ^ k) s = -((b e) ^ (p ^ k))) ∧
    ∃ φ : A ≃ₜ U,
      (∀ x y, φ (x+y) = mul (φ x) (φ y)) ∧
      (∀ x n m, n ≤ m → eqn n (φ x).val (prod m x)) ∧
      (∀ (n : ℕ) (k : D → ℕ), (∀ d : D, n ≤ d.val * p ^ k d ∧
        ∀ a : ℕ, a < k d → d.val * p ^ a < n) →
        ∀ x : A, (eqn n (φ x).val 1 ↔ ∀ d e, (p : ℤ_[p]) ^ k d ∣ x d e)) ∧
      (∀ (μ : MeasureTheory.Measure A) (ν : MeasureTheory.Measure U),
        MeasureTheory.IsProbabilityMeasure μ → MeasureTheory.IsProbabilityMeasure ν →
        (∀ a : A, ∀ s : Set A, MeasurableSet s → μ ((fun x => a+x) ⁻¹' s) = μ s) →
        (∀ a : U, ∀ s : Set U, MeasurableSet s → ν (mul a ⁻¹' s) = ν s) →
        MeasureTheory.Measure.map φ μ = ν))) := by
  classical
  intro p hp f K _ _ _ _ _ b D A U mul eqn u get prod
  let : TopologicalSpace U := TopologicalSpace.induced (fun t : U => fun i : ℕ => coeff i t.val) inferInstance
  let : MeasurableSpace U := borel U
  let : MeasurableSpace A := borel A
  let : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  refine ⟨splitDegree p,fun k => ⟨independent b k,?_⟩,?_⟩
  · intro d e
    change (∀ i < d.val*p^k, coeff i (unitAt d.val (b e) ^ (p^k) - 1) = coeff i 0) ∧
      coeff (d.val*p^k) (unitAt d.val (b e) ^ (p^k) - 1) = -((b e)^(p^k))
    rw [unit_pow,unitAt,sub_right_comm,sub_self,zero_sub]
    exact ⟨fun i hi => by rw [map_neg,coeff_C_mul_X_pow,ite_eq_right hi.ne,neg_zero,map_zero],
      by rw [map_neg,coeff_C_mul_X_pow,ite_eq_left rfl]⟩
  let F : A → U := fun x => ⟨phi b x,phi_const b x⟩
  have hF : Function.Bijective F := by
    refine ⟨fun _ _ h => inject b (congrArg Subtype.val h),?_⟩
    intro t
    obtain ⟨x,hx⟩ := onto b t.val t.property
    exact ⟨x,Subtype.ext hx⟩
  let co : U → ℕ → K := fun t i => coeff i t.val
  have he : Topology.IsEmbedding co := by
    refine ⟨⟨rfl⟩,fun s t h => Subtype.ext (PowerSeries.ext (fun i => congrFun h i))⟩
  let : T2Space U := he.t2Space
  have hc : Continuous F := he.continuous_iff.mpr (continuous_pi fun i =>
    (coeff_lc (p := p) b i).continuous)
  let g := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF) hc
  have hg (x y : A) : g (x+y) = mul (g x) (g y) := Subtype.ext (phi_add b x y)
  refine ⟨g,hg,?_,cutoff b,?_⟩
  · intro x n m h i hi
    exact (jet.mp (agree b x m) i (hi.trans_le h))
  · intro μ ν hμ hν hm hn
    let : BorelSpace U := ⟨rfl⟩
    let : BorelSpace A := ⟨rfl⟩
    exact transport mul g hg μ ν hm hn
