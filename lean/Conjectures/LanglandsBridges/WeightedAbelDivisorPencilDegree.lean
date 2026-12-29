import Mathlib

private theorem wpWedge {E A : Type} [Field E] [CharZero E] [Ring A] [Algebra E A]
    (g : ℕ) (u : Fin (2*g) → Fin g → A)
    (hc : ∀ i j x y, u i x * u j y = -(u j y * u i x))
    (ht : ∀ i j l x, u i x * u j x * u l x = 0) (n : Fin g → E) :
    (List.ofFn (fun j => ∑ i, n i • u j i)).prod =
      (∏ i, n i ^ 2) • (List.ofFn (fun j => ∑ i, u j i)).prod := by
  classical
  -- Expand in the given order. Multiplication in A need not commute.
  have expand (d : ℕ) (v : Fin d → Fin g → A) :
      (List.ofFn (fun j => ∑ i, v j i)).prod =
        ∑ f : Fin d → Fin g, (List.ofFn (fun j => v j (f j))).prod := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [List.ofFn_succ, List.prod_cons, ih (fun j => v j.succ),
        ← (Fin.consEquiv (fun _ : Fin (d+1) => Fin g)).sum_comp, Fintype.sum_prod_type,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      rw [List.ofFn_succ, List.prod_cons]
      simp [Fin.consEquiv]
  have weighted (d : ℕ) (a : Fin d → E) (v : Fin d → A) :
      (List.ofFn (fun j => a j • v j)).prod =
        (∏ j, a j) • (List.ofFn v).prod := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [List.ofFn_succ, List.prod_cons, ih (fun j => a j.succ) (fun j => v j.succ),
        Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [expand _ (fun j i => n i • u j i), expand _ u, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro f _
  let v := fun j => u j (f j)
  rw [weighted _ (fun j => n (f j)) v]
  -- Swapping two adjacent factors preserves vanishing of the whole product.
  have perm {s t : List (Fin (2*g))} (h : s.Perm t) (a : A) :
      a * (s.map v).prod = 0 ↔ a * (t.map v).prod = 0 := by
    induction h generalizing a with
    | nil => rfl
    | cons i _ ih =>
      simp only [List.map_cons, List.prod_cons, ← mul_assoc]
      exact ih _
    | swap i j s =>
      have hv : v j * v i = -(v i * v j) := hc _ _ _ _
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc (v j), hv, neg_mul, mul_neg, neg_eq_zero, mul_assoc (v i)]
    | trans _ _ ih1 ih2 => exact (ih1 a).trans (ih2 a)
  let c (x : Fin g) := (Finset.univ.filter (fun j => f j = x)).card
  by_cases h : ∀ x, c x ≤ 2
  · have hs : ∑ x, c x = ∑ _ : Fin g, (2 : ℕ) := by
      unfold c
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp [mul_comm]
    have heq := (Finset.sum_eq_sum_iff_of_le (fun x _ => h x)).mp hs
    have hw : (∏ j, n (f j)) = ∏ i, n i ^ 2 := by
      rw [← Finset.prod_fiberwise' Finset.univ f n]
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.prod_const]
      exact congrArg (fun a => n i ^ a) (heq i hi)
    rw [hw]
  · push Not at h
    obtain ⟨x, hx⟩ := h
    let L := List.finRange (2*g)
    let p := fun j => decide (f j = x)
    have hlen : 2 < (L.filter p).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter p),
        List.toFinset_filter, List.toFinset_finRange]
      simpa [p, c] using hx
    have hvan : (List.ofFn v).prod = 0 := by
      rw [List.ofFn_eq_map, ← one_mul (List.map v _).prod, ← perm (List.filter_append_perm p L)]
      rw [one_mul, List.map_append, List.prod_append]
      suffices (List.map v (List.filter p L)).prod = 0 by rw [this, zero_mul]
      have hcol (i : Fin (2*g)) (hi : i ∈ L.filter p) : f i = x :=
        of_decide_eq_true (List.mem_filter.mp hi).2
      generalize L.filter p = l at hlen hcol ⊢
      match l with
      | [] | [_] | [_,_] => simp at hlen
      | i :: j :: k :: rest =>
        have hi := hcol i (by simp)
        have hj := hcol j (by simp)
        have hk := hcol k (by simp)
        simp only [List.map_cons, List.prod_cons, v, hi, hj, hk, ← mul_assoc, ht, zero_mul]
    change _ = _ • (List.ofFn v).prod
    rw [hvan, smul_zero, smul_zero]

open scoped Classical in
private theorem wpDivUnique {g : ℕ} {L X : Type} (Y : L → Type) (pts : ∀ n, Y n → Fin g → X)
    (hpts : ∀ n, Function.Injective (pts n)) (hinj : ∀ n y, Function.Injective (pts n y))
    (w : L → Fin g → ℕ) (hw : Function.Injective w)
    (hmono : ∀ n, StrictMono (w n)) (hpos : ∀ n i, 0 < w n i)
    (div : (Σ n, Y n) → X → ℕ)
    (hd : ∀ n y x, div ⟨n,y⟩ x = ∑ i, if pts n y i = x then w n i else 0) :
    Function.Injective div := by
  have eval (n : L) (y : Y n) (i : Fin g) : div ⟨n,y⟩ (pts n y i) = w n i := by
    rw [hd]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact ite_eq_left rfl
    · intro j _ hj
      exact ite_eq_right (fun h => hj (hinj n y h))
  have matchPt {n n' : L} {y : Y n} {y' : Y n'}
      (h : div ⟨n,y⟩ = div ⟨n',y'⟩) (i : Fin g) :
      ∃ j, pts n' y' j = pts n y i ∧ w n' j = w n i := by
    have he := eval n y i
    rw [h] at he
    have hex : ∃ j, pts n' y' j = pts n y i := by
      by_contra! hn
      have hzero : div ⟨n',y'⟩ (pts n y i) = 0 := by
        rw [hd]
        exact Finset.sum_eq_zero fun j _ => ite_eq_right (hn j)
      exact (hpos n i).ne' (he.symm.trans hzero)
    obtain ⟨j,hj⟩ := hex
    rw [← hj, eval] at he
    exact ⟨j, hj, he⟩
  have sub {n n' : L} {y : Y n} {y' : Y n'}
      (h : div ⟨n,y⟩ = div ⟨n',y'⟩) : Set.range (w n) ⊆ Set.range (w n') := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,_,hj⟩ := matchPt h i
    exact ⟨j,hj⟩
  rintro ⟨n,y⟩ ⟨n',y'⟩ h
  have he : n = n' := hw
    (((hmono n).range_inj_of_wellFoundedLT (hmono n')).mp
      (Set.Subset.antisymm (sub h) (sub h.symm)))
  subst n'
  have hy : y = y' := by
    apply hpts n
    funext i
    obtain ⟨j,hj,hji⟩ := matchPt h i
    rwa [(hmono n).injective hji, eq_comm] at hj
  rw [hy]

open scoped Classical in
private theorem wpDivisor (g m : ℕ) : (by
  classical
  exact
    let I := Fin g
    let L := {n : I → ℕ // StrictMono n ∧ (∑ i, n i) = m ∧
      ∀ i, 0 < n i ∧ ¬ 3 ∣ n i}
    ∀ (Y : L → Type) (X : Type) (pts : ∀ n, Y n → I → X),
      (∀ n, Function.Injective (pts n)) →
      (∀ n y, Function.Injective (pts n y)) →
      let B := Σ n, Y n
      let div := fun (b : B) (x : X) => ∑ i, if pts b.1 b.2 i = x then b.1.val i else 0
      Function.Injective div) := by
  intro I L Y X pts hpts hinj B div
  exact wpDivUnique Y pts hpts hinj (fun n => n.val) Subtype.val_injective
    (fun n => n.property.1) (fun n i => (n.property.2.2 i).1) div (fun _ _ _ => rfl)

private theorem wpPencil {Ω B : Type} [Field Ω] [Finite B] (a : ℕ) (s : B → Fin a → Ω)
    (hne : ∀ b, s b ≠ 0)
    (hin : ∀ b c (t : Ω), t ≠ 0 → s b = t • s c → b = c) :
    let ev := fun (w : Fin a → Ω) b => ∑ i, w i * s b i
    let H := fun b => {w : Fin a → Ω | ev w b = 0}
    Function.Injective H ∧
    ∃ P : MvPolynomial (Bool × Fin a) Ω, P ≠ 0 ∧
      ∀ w : Bool × Fin a → Ω, (MvPolynomial.eval w P ≠ 0 →
        ∃ r : B → Ω, Function.Injective r ∧
          ∀ b t, ((fun i => w (false,i) + t * w (true,i)) ∈ H b ↔ t = r b)) := by
  classical
  intro ev H
  let _ := Fintype.ofFinite B
  have nz (b : B) : ∃ i, s b i ≠ 0 := by
    by_contra! h
    exact hne b (funext h)
  have minor (b c : B) (hbc : b ≠ c) :
      ∃ i j, s b i * s c j ≠ s c i * s b j := by
    by_contra! h
    obtain ⟨j, hj⟩ := nz c
    have he : s b = (s b j / s c j) • s c := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj,
        mul_comm (s b j), h i j]
    have ht : s b j / s c j ≠ 0 := by
      intro ht
      rw [ht, zero_smul] at he
      exact hne b he
    exact hbc (hin b c _ ht he)
  constructor
  · intro b c h
    by_contra hbc
    obtain ⟨i, j, hij⟩ := minor b c hbc
    let w := fun l => (if i = l then s c j else 0) - (if j = l then s c i else 0)
    have hw (d : B) : ev w d = s c j * s d i - s c i * s d j := by
      simp [ev, w, sub_mul, Finset.sum_sub_distrib, ite_mul]
    have hc : w ∈ H c := (hw c).trans (sub_eq_zero.mpr (mul_comm _ _))
    have hb : ev w b = 0 := (show w ∈ H b by rwa [h])
    rw [hw, sub_eq_zero, mul_comm (s c j)] at hb
    exact hij hb
  let L (u : Bool) (b : B) : MvPolynomial (Bool × Fin a) Ω :=
    ∑ i, MvPolynomial.X (u, i) * MvPolynomial.C (s b i)
  let D := fun b c => L false b * L true c - L false c * L true b
  have valL (w : Bool × Fin a → Ω) (u : Bool) (b : B) :
      MvPolynomial.eval w (L u b) = ev (fun i => w (u,i)) b := by
    simp [L, ev]
  let δ := fun i j : Fin a => if i = j then (1 : Ω) else 0
  have test (i : Fin a) (b : B) : ev (δ i) b = s b i := by
    simp [ev, δ, ite_mul]
  have hl (b : B) : L true b ≠ 0 := by
    obtain ⟨i, hi⟩ := nz b
    intro he
    have ht := valL (fun p => δ i p.2) true b
    rw [he, map_zero, test] at ht
    exact hi ht.symm
  have hd (b c : B) (hbc : b ≠ c) : D b c ≠ 0 := by
    obtain ⟨i, j, hij⟩ := minor b c hbc
    let w := fun p : Bool × Fin a => if p.1 then δ j p.2 else δ i p.2
    intro he
    have ht : MvPolynomial.eval w (D b c) = 0 := by rw [he, map_zero]
    simp only [D, map_sub, map_mul, valL, w, Bool.false_eq_true, ↓reduceIte, test,
      sub_eq_zero] at ht
    exact hij ht
  let M := fun b c => if b = c then 1 else D b c
  refine ⟨(∏ b, L true b) * ∏ b, ∏ c, M b c, ?_, ?_⟩
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun b _ => hl b)
      (Finset.prod_ne_zero_iff.mpr fun b _ => Finset.prod_ne_zero_iff.mpr fun c _ => ?_)
    dsimp only [M]
    split
    · exact one_ne_zero
    · exact hd b c ‹_›
  intro w hw
  rw [map_mul, map_prod, map_prod] at hw
  have h₁ := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hw)
  have h₂ := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw)
  let y := fun i => w (false, i)
  let z := fun i => w (true, i)
  have hz (b : B) : ev z b ≠ 0 := by
    rw [← valL w true]
    exact h₁ b (Finset.mem_univ b)
  refine ⟨fun b => -ev y b / ev z b, ?_, ?_⟩
  · intro b c he
    by_contra hbc
    have hm := h₂ b (Finset.mem_univ b)
    rw [map_prod] at hm
    have hc := Finset.prod_ne_zero_iff.mp hm c (Finset.mem_univ c)
    rw [show M b c = D b c from ite_eq_right hbc] at hc
    simp only [D, map_sub, map_mul, valL] at hc
    have hs := (div_eq_div_iff (hz b) (hz c)).mp he
    rw [neg_mul, neg_mul, neg_inj] at hs
    exact hc (sub_eq_zero.mpr hs)
  · intro b t
    have ht : ev (fun i => w (false,i) + t * w (true,i)) b = ev y b + t * ev z b := by
      simp only [ev, y, z, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    change ev (fun i => w (false,i) + t * w (true,i)) b = 0 ↔ _
    rw [ht, eq_div_iff (hz b), add_eq_zero_iff_eq_neg']

namespace AbelDerivative
open MvPolynomial
variable {k K J : Type} [Field k] [IsAlgClosed k] [CommRing K] [IsDomain K] [Algebra k K]
  [Fintype J] [DecidableEq J]

set_option maxHeartbeats 750000 in
private lemma grad (β : J → K) (P : MvPolynomial J k) (hp : P ≠ 0)
    (hz : MvPolynomial.aeval β P = 0)
    (hm : ∀ Q : MvPolynomial J k, Q ≠ 0 → MvPolynomial.aeval β Q = 0 →
      Q.vars ⊆ P.vars → P.totalDegree ≤ Q.totalDegree) :
    ∃ i, MvPolynomial.aeval β (MvPolynomial.pderiv i P) ≠ 0 := by
  classical
  have pos : 0 < P.totalDegree := by
    by_contra! h
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have h0 : P.coeff 0 = 0 := by
      rw [he,aeval_C] at hz
      exact (algebraMap k K).injective (hz.trans (map_zero _).symm)
    exact hp (he.trans (by rw [h0,map_zero]))
  have lower (Q : MvPolynomial J k) (hQ : aeval β Q = 0)
      (hs : ∀ d ∈ Q.support, ∃ e ∈ P.support, d.support ⊆ e.support ∧
        Finsupp.degree d < P.totalDegree) : Q = 0 := by
    by_contra hq
    have hv : Q.vars ⊆ P.vars := by
      intro i hi
      obtain ⟨d,hd,hdi⟩ := (mem_vars_iff_mem_support _).mp hi
      obtain ⟨e,he,hsub,_⟩ := hs d hd
      exact (mem_vars_iff_mem_support _).mpr ⟨e,he,hsub hdi⟩
    have ht : Q.totalDegree ≤ P.totalDegree - 1 := by
      refine Finset.sup_le fun d hd => ?_
      obtain ⟨_,_,_,hlt⟩ := hs d hd
      exact Nat.le_sub_one_of_lt hlt
    have := hm Q hq hQ hv
    omega
  by_contra! h
  have dz (i : J) : pderiv i P = 0 := by
    apply lower _ (h i)
    intro d hd
    have he : d + Finsupp.single i 1 ∈ P.support := by
      rw [mem_support_iff,coeff_pderiv] at hd
      exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
    refine ⟨_,he, ?_, ?_⟩
    · intro j hj
      rw [Finsupp.mem_support_iff] at hj ⊢
      rw [Finsupp.add_apply]
      omega
    · have hle : Finsupp.degree (d + Finsupp.single i 1) ≤ P.totalDegree := le_totalDegree he
      rw [map_add,Finsupp.degree_single] at hle
      exact hle
  obtain ⟨p,cp⟩ := CharP.exists k
  have dvdexp (d : J →₀ ℕ) (hd : d ∈ P.support) (i : J) : p ∣ d i := by
    by_cases hi : d i = 0
    · rw [hi]; exact dvd_zero _
    have hi' : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    let m := d - Finsupp.single i 1
    have eq : m + Finsupp.single i 1 = d := tsub_add_cancel_of_le hi'
    have hd' : m i + 1 = d i := by simpa using DFunLike.congr_fun eq i
    have hv := coeff_pderiv (i := i) P m
    rw [dz,show (0 : MvPolynomial J k).coeff m = 0 by rfl,eq,← Nat.cast_one (R := k),← Nat.cast_add,hd'] at hv
    exact (CharP.cast_eq_zero_iff k p _).mp
      ((mul_eq_zero.mp hv.symm).resolve_left (mem_support_iff.mp hd))
  rcases CharP.char_is_prime_or_zero k p with hpr | hzero
  · let : Fact p.Prime := ⟨hpr⟩
    choose c hc using fun d : J →₀ ℕ => IsAlgClosed.exists_pow_nat_eq (P.coeff d) hpr.pos
    let div : (J →₀ ℕ) → (J →₀ ℕ) := fun d => Finsupp.mapRange (· / p) (Nat.zero_div p) d
    have ed (d : J →₀ ℕ) (hd : d ∈ P.support) : p • div d = d := by
      ext i
      rw [Finsupp.smul_apply,smul_eq_mul]
      exact Nat.mul_div_cancel' (dvdexp d hd i)
    let Q := ∑ d ∈ P.support, monomial (div d) (c d)
    have qe : Q ^ p = P := by
      dsimp [Q]
      rw [sum_pow_char]
      refine (Finset.sum_congr rfl (g := fun d => monomial d (P.coeff d)) ?_).trans
        (support_sum_monomial_coeff P)
      intro d hd
      rw [monomial_pow,ed d hd,hc]
    have q0 : aeval β Q = 0 := by
      rw [← qe,map_pow] at hz
      exact eq_zero_of_pow_eq_zero hz
    have hq : Q = 0 := by
      apply lower Q q0
      intro d hd
      obtain ⟨e,he,he'⟩ := Finset.mem_biUnion.mp (support_sum hd)
      have hde : div e = d := by
        rw [mem_support_iff,coeff_monomial] at he'
        exact by_contra fun hne => he' (ite_eq_right hne)
      have eq := ed e he
      rw [hde] at eq
      refine ⟨e,he, ?_, ?_⟩
      · intro i hi
        rw [← eq, Finsupp.mem_support_iff,Finsupp.smul_apply,smul_eq_mul]
        exact mul_ne_zero hpr.ne_zero (Finsupp.mem_support_iff.mp hi)
      · have hle : Finsupp.degree e ≤ P.totalDegree := le_totalDegree he
        rw [← eq,map_nsmul,smul_eq_mul] at hle
        have hm' := (Nat.mul_le_mul_right (Finsupp.degree d) hpr.two_le).trans hle
        omega
    exact hp (by rw [← qe,hq,zero_pow hpr.ne_zero])
  · have hle : P.totalDegree ≤ 0 := by
      refine Finset.sup_le fun d hd => ?_
      have eq : d = 0 := by
        ext i
        have hi := dvdexp d hd i
        rw [hzero,zero_dvd_iff] at hi
        exact hi
      change Finsupp.degree d ≤ 0
      rw [eq,map_zero]
    omega

end AbelDerivative

namespace AbelDerivative
open MvPolynomial Finset
noncomputable section
variable {k K J : Type} [Field k] [CommRing K] [Algebra k K]

private lemma least_relation (β : J → K) (P : MvPolynomial J k) (hp : P ≠ 0) (hz : aeval β P = 0)
    (R : MvPolynomial J k → Prop) (hr : R P) :
    ∃ Q : MvPolynomial J k, Q ≠ 0 ∧ aeval β Q = 0 ∧ R Q ∧
      ∀ U : MvPolynomial J k, U ≠ 0 → aeval β U = 0 → R U → Q.totalDegree ≤ U.totalDegree := by
  classical
  have hm : ∃ n : ℕ, ∃ Q : MvPolynomial J k,
      Q ≠ 0 ∧ aeval β Q = 0 ∧ R Q ∧ Q.totalDegree = n := ⟨_,P,hp,hz,hr,rfl⟩
  obtain ⟨Q,hq,hQ,hR,he⟩ := Nat.find_spec hm
  exact ⟨Q,hq,hQ,hR,fun U hu hU hru => he.le.trans (Nat.find_min' hm ⟨U,hu,hU,hru,rfl⟩)⟩

end
end AbelDerivative

namespace AbelDerivative
open MvPolynomial Finset
noncomputable section
variable {k K J : Type} [Field k] [CommRing K] [Algebra k K] [Fintype J] [DecidableEq J]

private lemma derive (D : Derivation k K K) (β : J → K) (P : MvPolynomial J k) :
    D (aeval β P) = ∑ j, D (β j) * aeval β (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq,mul_add,sum_add_distrib]
  | mul_X p j hp =>
    have he : (∑ i, D (β i) * (aeval β p * aeval β (pderiv i (X j : MvPolynomial J k)))) =
        D (β j) * aeval β p := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [pderiv_X_of_ne (Ne.symm hb),map_zero,mul_zero,mul_zero]
      · simp
    simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,hp,map_add,
      mul_add,sum_add_distrib,he]
    rw [Finset.mul_sum]
    rw [mul_comm (aeval β p) (D (β j))]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

end
end AbelDerivative


open MvPolynomial in
private theorem wpIndependent {k S I : Type} [Field k] [IsAlgClosed k] [CommRing S] [IsDomain S]
    [Algebra k S] [Fintype I] [DecidableEq I] (x : S →ₐ[k] k)
    (D : I → Derivation k S S) (p : I → S)
    (h : (Matrix.of (fun i j => x (D i (p j)))).det ≠ 0) :
    AlgebraicIndependent k p := by
  classical
  let M := Matrix.of (fun i j => D i (p j))
  have det : M.det ≠ 0 := by
    intro h0
    have he := x.map_det M
    rw [h0, map_zero] at he
    exact h he.symm
  rw [algebraicIndependent_iff]
  intro P hz
  by_contra h
  obtain ⟨Q,hq,hQ,_,hm⟩ := AbelDerivative.least_relation p P h hz (fun _ => True) trivial
  obtain ⟨j,hj⟩ := AbelDerivative.grad p Q hq hQ (fun r hr h0 _ => hm r hr h0 trivial)
  let v := fun j => aeval p (pderiv j Q)
  have hm0 : M.mulVec v = 0 := by
    funext i
    have hv := AbelDerivative.derive (D i) p Q
    rw [hQ,map_zero] at hv
    exact hv.symm
  exact hj (congrFun (Matrix.eq_zero_of_mulVec_eq_zero det hm0) j)

theorem Conjectures.LanglandsBridges.WeightedAbelDivisorPencilDegree : (by
  classical
  exact
    ∀ (g m a : ℕ), 1 < g → 30*(2*g-2) < m → a = m+1-g →
      let I := Fin g
      let J := Fin (2*g)
      let L := {n : I → ℕ // StrictMono n ∧ (∑ i, n i) = m ∧
        ∀ i, 0 < n i ∧ ¬ 3 ∣ n i}
      ∀ (k Ω E A : Type) [Field k] [CharP k 3] [IsAlgClosed k]
        [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Field E] [CharZero E]
        [Ring A] [Algebra E A]
        (u : J → I → A) (tr : A →ₗ[E] E),
        let deg := fun n : I → ℕ =>
          tr (List.ofFn (fun j : J => ∑ i : I, (n i : E) • u j i)).prod
        (∀ i j x y, u i x * u j y = -(u j y * u i x)) →
        (∀ i j l x, u i x * u j x * u l x = 0) →
        deg (fun _ => 1) = (g.factorial : E) →
        ∀ (R S : L → Type) [∀ n, CommRing (R n)] [∀ n, CommRing (S n)]
          [∀ n, IsDomain (S n)] [∀ n, Algebra k (R n)] [∀ n, Algebra k (S n)]
          (f : ∀ n, R n →ₐ[k] S n) (η : ∀ n, R n →ₐ[k] Ω)
          (z : ∀ n, I → R n) (D : ∀ n, I → Derivation k (S n) (S n))
          (x : ∀ n, S n →ₐ[k] k) (M : Matrix I I k),
          let p := fun n j => f n (z n j)
          let jac := fun n => Matrix.of fun i j : I => x n (D n i (p n j))
          let Y := fun n => {y : S n →ₐ[k] Ω // y.comp (f n) = η n}
          M.det ≠ 0 →
          (∀ n i j, jac n i j = (n.val i : k) * M i j) →
          (∀ n, (AlgebraicIndependent k (p n) → (jac n).det ≠ 0 →
            Finite (Y n) ∧ (Nat.card (Y n) : E) = deg n.val)) →
          (∀ n, AlgebraicIndependent k (p n) ∧ (jac n).det ≠ 0 ∧ Finite (Y n) ∧
            Nat.card (Y n) = g.factorial * ∏ i, (n.val i)^2) ∧
          ∀ (X : Type) (pts : ∀ n, Y n → I → X),
            (∀ n, Function.Injective (pts n)) →
            (∀ n y, Function.Injective (pts n y)) →
            let B := Σ n, Y n
            let div := fun (b : B) (x : X) =>
              ∑ i, if pts b.1 b.2 i = x then b.1.val i else 0
            Function.Injective div ∧
            ∀ s : B → Fin a → Ω,
              (∀ b, s b ≠ 0) →
              (∀ b c (t : Ω), (t ≠ 0 → s b = t • s c → div b = div c)) →
              let ev := fun (w : Fin a → Ω) b => ∑ i, w i * s b i
              let H := fun b => {w : Fin a → Ω | ev w b = 0}
              Function.Injective H ∧
              ∃ P : MvPolynomial (Bool × Fin a) Ω, P ≠ 0 ∧
                ∀ w : Bool × Fin a → Ω, (MvPolynomial.eval w P ≠ 0 →
                  ∃ r : B → Ω, Function.Injective r ∧
                    ∀ b t, ((fun i => w (false,i) + t * w (true,i)) ∈ H b ↔ t = r b))) := by
  classical
  intro g m a _ _ _ I J L k Ω E A _ _ _ _ _ _ _ _ _ _ u tr deg hc ht hdeg
    R S _ _ _ _ _ f η z D x M p jac Y hM hj hcount
  have h1 : tr (List.ofFn (fun j : J => ∑ i : I, u j i)).prod = (g.factorial : E) := by
    simpa only [deg, Nat.cast_one, one_smul] using hdeg
  have hmain (n : L) : AlgebraicIndependent k (p n) ∧ (jac n).det ≠ 0 ∧ Finite (Y n) ∧
      Nat.card (Y n) = g.factorial * ∏ i, (n.val i)^2 := by
    have heq : jac n = Matrix.diagonal (fun i => (n.val i : k)) * M := by
      ext i j
      rw [hj, Matrix.diagonal_mul]
    have hdet : (jac n).det ≠ 0 := by
      rw [heq, Matrix.det_mul, Matrix.det_diagonal]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) hM
      intro i _
      exact mt (CharP.cast_eq_zero_iff k 3 (n.val i)).mp (n.2.2.2 i).2
    have hai := wpIndependent (x n) (D n) (p n) hdet
    obtain ⟨hfin, hval⟩ := hcount n hai hdet
    refine ⟨hai, hdet, hfin, Nat.cast_injective (R := E) ?_⟩
    rw [hval]
    unfold deg
    rw [wpWedge g u hc ht (fun i => (n.val i : E)), map_smul, h1, smul_eq_mul,
      Nat.cast_mul, Nat.cast_prod, mul_comm]
    simp only [Nat.cast_pow]
    rfl
  refine ⟨hmain, ?_⟩
  intro X pts hi hi' B div
  have hd : Function.Injective div := wpDivisor g m Y X pts hi hi'
  refine ⟨hd, ?_⟩
  intro s hs hs'
  have bound (n : L) (i : I) : n.val i < m+1 := by
    apply Nat.lt_succ_of_le
    exact le_trans (Finset.single_le_sum (f := n.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) n.2.2.1.le
  let e := fun (n : L) (i : I) => (⟨n.val i, bound n i⟩ : Fin (m+1))
  let instL : Finite L := Finite.of_injective e (by
    intro n n' h
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))
  let instY : ∀ n, Finite (Y n) := fun n => (hmain n).2.2.1
  exact wpPencil a s hs fun b c t ht he => hd (hs' b c t ht he)
