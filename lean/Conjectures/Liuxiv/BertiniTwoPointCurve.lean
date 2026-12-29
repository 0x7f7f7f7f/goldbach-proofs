import Mathlib


namespace BertMove


open Polynomial

theorem simple {n : ℕ} (hn : 2 ≤ n) (P : Polynomial ℂ) (hp : P.natDegree = n)
    (ha : P.eval 0 ≠ 0) (u : ℂ) (hu : u ≠ 0) :
    ∃ T : Finset ℂ, ∀ r : ℂ, r ∉ T → ∃ S : Finset ℂ, S.card = n ∧
      ∀ t : ℂ, P.eval t + r * t * u = 0 ↔ t ∈ S := by
  classical
  let Q := X * derivative P - P
  have hQ : Q ≠ 0 := by
    intro h
    have he := congrArg (fun A : Polynomial ℂ => A.eval 0) h
    simp [Q,ha] at he
  refine ⟨Q.roots.toFinset.image (fun t => -(derivative P).eval t / u), ?_⟩
  intro r hr
  let F := P + C (r*u) * X
  have hd : F.natDegree = n := by
    have hlt : (C (r*u) * X).natDegree < P.natDegree :=
      (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X,hp]; omega)
    exact (natDegree_add_eq_left_of_natDegree_lt hlt).trans hp
  have hF : F ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    omega
  have hnd : F.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro t
    rw [count_roots]
    by_contra! h
    obtain ⟨h₁,h₂⟩ := (one_lt_rootMultiplicity_iff_isRoot hF).mp h
    have hval : P.eval t + r*u*t = 0 := by
      simpa only [IsRoot,F,eval_add,eval_mul,eval_C,eval_X] using h₁
    have hder : (derivative P).eval t + r*u = 0 := by
      simpa [IsRoot,F,derivative_mul] using h₂
    apply hr
    refine Finset.mem_image.mpr ⟨t, Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr ?_), ?_⟩
    · simp only [Q,IsRoot,eval_sub,eval_mul,eval_X]
      linear_combination t*hder - hval
    · apply (div_eq_iff hu).mpr
      linear_combination -hder
  refine ⟨F.roots.toFinset,?_,?_⟩
  · rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hd]
  · intro t
    rw [Multiset.mem_toFinset, mem_roots hF]
    simp only [IsRoot,F,eval_add,eval_mul,eval_C,eval_X,mul_right_comm r u t]



theorem pickExtend {E : Type} [AddCommGroup E] [Module ℂ E] {r m : ℕ}
    (v : Fin r → E) (hv : LinearIndependent ℂ v) (h : r ≤ m)
    (hm : m ≤ Module.finrank ℂ E) :
    ∃ u : Fin m → E, LinearIndependent ℂ u ∧
      ∀ i : Fin r, u ⟨i.val, lt_of_lt_of_le i.isLt h⟩ = v i := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨v, hv, fun _ => rfl⟩
  | succ n hn ih =>
    obtain ⟨u, hu, he⟩ := ih (by omega)
    obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hu hm
    refine ⟨Fin.snoc u x, hx, fun i => ?_⟩
    exact (Fin.snoc_castSucc (α := fun _ : Fin (n+1) => E) x u ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).trans (he i)

theorem pick {n : ℕ} (hn : 2 ≤ n) (a b : Fin (n+1) → ℂ) (hab : LinearIndependent ℂ ![a,b])
    (L : Finset ((Fin (n+1) → ℂ) →ₗ[ℂ] ℂ)) (hL : ∀ h ∈ L, h ≠ 0) :
    ∃ v : Fin (n+1) → (Fin (n+1) → ℂ), v 0 = a ∧ v (Fin.last n) = b ∧
      LinearIndependent ℂ v ∧ ∀ h ∈ L, h (v ⟨1,by omega⟩) ≠ 0 := by
  classical
  let U := Submodule.span ℂ (Set.range ![a,b])
  have hd : Module.finrank ℂ (Fin (n+1) → ℂ) = n+1 := by simp
  have hU : U ≠ ⊤ := by
    intro he
    have h := finrank_le_of_span_eq_top (v := ![a,b]) (R := ℂ) he
    rw [hd, Fintype.card_fin] at h
    omega
  let S := insert U (L.image LinearMap.ker)
  have hS : ⊤ ∉ S := by
    intro he
    rcases Finset.mem_insert.mp he with he | he
    · exact hU he.symm
    obtain ⟨h, hh, eq⟩ := Finset.mem_image.mp he
    exact hL h hh (LinearMap.ker_eq_top.mp eq)
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (Subspace.biUnion_ne_univ_of_top_notMem hS)
  have hw' (p : Submodule ℂ (Fin (n+1) → ℂ)) (hp : p ∈ S) : w ∉ p :=
    fun h => hw (Set.mem_iUnion₂.mpr ⟨p, hp, h⟩)
  have hwU := hw' U (Finset.mem_insert_self _ _)
  have hwL (h) (hh : h ∈ L) : h w ≠ 0 :=
    hw' (LinearMap.ker h) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hh))
  obtain ⟨u, hu, he⟩ := pickExtend _ (hab.finCons hwU) (show 3 ≤ n+1 by omega) hd.ge
  let i : Fin (n+1) := ⟨1, by omega⟩
  let j : Fin (n+1) := ⟨2, by omega⟩
  have h0 : u 0 = w := he 0
  have hi : u i = a := he 1
  have hj : u j = b := he 2
  let e : Equiv.Perm (Fin (n+1)) := (Equiv.swap 0 i).trans (Equiv.swap (Fin.last n) j)
  have h0j : (0 : Fin (n+1)) ≠ j := by simp [j, Fin.ext_iff]
  have h0n : (0 : Fin (n+1)) ≠ Fin.last n := by simp [Fin.ext_iff]; omega
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hin : i ≠ Fin.last n := by simp [i, Fin.ext_iff]; omega
  refine ⟨u ∘ e, ?_, ?_, hu.comp e e.injective, ?_⟩
  · simpa only [Function.comp_apply, e, Equiv.trans_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hin hij] using hi
  · simpa only [Function.comp_apply, e, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne h0n.symm hin.symm, Equiv.swap_apply_left] using hj
  · intro h hh
    change h (u (e i)) ≠ 0
    rw [show e i = 0 by
      unfold e
      rw [Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h0n h0j], h0]
    exact hwL h hh



theorem avoid (P Q : Polynomial ℂ) (u v : ℂ) (h : P.eval 0 * v - Q.eval 0 * u ≠ 0) :
    ∃ T : Finset ℂ, ∀ r : ℂ, r ∉ T → ∀ t : ℂ,
      P.eval t + r * t * u ≠ 0 ∨ Q.eval t + r * t * v ≠ 0 := by
  classical
  let D := P * Polynomial.C v - Q * Polynomial.C u
  have hD (z : ℂ) : D.eval z = P.eval z * v - Q.eval z * u := by simp [D]
  have h0 : D.eval 0 ≠ 0 := by rwa [hD]
  have hne : D ≠ 0 := by
    intro hz
    exact h0 (by rw [hz, Polynomial.eval_zero])
  let param := fun t => (P.eval t * Q.eval 0 - Q.eval t * P.eval 0) /
    (t * (P.eval 0 * v - Q.eval 0 * u))
  refine ⟨D.roots.toFinset.image param, ?_⟩
  intro r hr t
  by_contra! hboth
  obtain ⟨hp, hq⟩ := hboth
  have hd : D.eval t = 0 := by
    rw [hD]
    linear_combination v * hp - u * hq
  have ht : t ≠ 0 := by
    intro ht
    exact h0 (ht ▸ hd)
  apply hr
  refine Finset.mem_image.mpr ⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hd), ?_⟩
  apply (div_eq_iff (mul_ne_zero ht h)).mpr
  linear_combination Q.eval 0 * hp - P.eval 0 * hq

theorem form {V : Type} [AddCommGroup V] [Module ℂ V] (f g : V →ₗ[ℂ] ℂ) (a : V)
    (hi : LinearIndependent ℂ ![f,g]) (ha : f a ≠ 0 ∨ g a ≠ 0) :
    f a • g - g a • f ≠ 0 := by
  intro h
  have hz := Fintype.linearIndependent_iff.mp hi ![-g a, f a] (by
    simpa [Fin.sum_univ_two, sub_eq_add_neg, add_comm] using h)
  rcases ha with hf | hg
  · exact hf (hz 1)
  · exact hg (neg_eq_zero.mp (hz 0))


theorem homog {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (v : Fin (n+1) → V) (s t : ℂ) (hs : s ≠ 0) :
    (∑ i : Fin (n+1), (s^(n-i.val) * t^i.val) • v i) =
      (s^n) • (∑ i : Fin (n+1), ((t/s)^i.val) • v i) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul,div_pow,← mul_div_assoc]
  congr 1
  apply (eq_div_iff (pow_ne_zero _ hs)).mpr
  rw [mul_right_comm,← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]

theorem infinity {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (v : Fin (n+1) → V) (t : ℂ) :
    (∑ i : Fin (n+1), ((0:ℂ)^(n-i.val) * t^i.val) • v i) =
      (t^n) • v (Fin.last n) := by
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro i _ hi
    have hne : i.val ≠ n := fun h => hi (Fin.ext h)
    have hlt := i.isLt
    rw [zero_pow (show n-i.val ≠ 0 by omega), zero_mul, zero_smul]
  · exact fun h => (h (Finset.mem_univ _)).elim


open Polynomial

noncomputable def poly {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (v : Fin (n+1) → V) (h : V →ₗ[ℂ] ℂ) : Polynomial ℂ :=
  ∑ i, C (h (v i)) * X^i.val

theorem index {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (v : Fin (n+1) → V) (h : V →ₗ[ℂ] ℂ) (j : Fin (n+1)) :
    (poly v h).coeff j.val = h (v j) := by
  rw [poly, finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro i _ hij
    have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    simp [Ne.symm hne]

theorem start {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (v : Fin (n+1) → V) (h : V →ₗ[ℂ] ℂ) : (poly v h).eval 0 = h (v 0) := by
  rw [← coeff_zero_eq_eval_zero]
  exact index v h 0

theorem degreeEq {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (v : Fin (n+1) → V) (h : V →ₗ[ℂ] ℂ) (hb : h (v (Fin.last n)) ≠ 0) :
    (poly v h).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [poly, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : i.val ≠ m := by omega
    simp [Ne.symm hne]
  · have hc : (poly v h).coeff n = h (v (Fin.last n)) := index v h (Fin.last n)
    rw [hc]
    exact hb

noncomputable def scale {n : ℕ} (j : Fin (n+1)) (r : ℂ) (i : Fin (n+1)) :=
  if i = j then 1 + r else (1 : ℂ)

theorem evalShift {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (v : Fin (n+1) → V) (h : V →ₗ[ℂ] ℂ) (j : Fin (n+1)) (hj : j.val = 1)
    (r t : ℂ) :
    h (∑ i, (t^i.val) • (scale j r i • v i)) = (poly v h).eval t + r*t*h (v j) := by
  rw [map_sum, poly, eval_finsetSum]
  have he (i : Fin (n+1)) :
      h ((t^i.val) • (scale j r i • v i)) =
        (C (h (v i)) * X^i.val).eval t + (if i = j then r*t*h (v i) else 0) := by
    by_cases e : i = j
    · subst i
      simp [scale, hj]
      ring
    · simp [scale, e]
      ring
  simp_rw [he, Finset.sum_add_distrib]
  simp

end BertMove

theorem Conjectures.Liuxiv.BertiniTwoPointCurve : (∀ n : ℕ, 2 ≤ n →
  let I := Fin (n+1)
  let V := I → ℂ
  let D := V →ₗ[ℂ] ℂ
  ∀ (a b : V), LinearIndependent ℂ ![a,b] →
  ∀ (bad : Finset (D × D)) (cuts : Finset D),
    (∀ d ∈ bad, LinearIndependent ℂ ![d.1,d.2] ∧
      (d.1 a ≠ 0 ∨ d.2 a ≠ 0) ∧ (d.1 b ≠ 0 ∨ d.2 b ≠ 0)) →
    (∀ h ∈ cuts, h a ≠ 0 ∧ h b ≠ 0) →
    ∃ v : I → V, v 0 = a ∧ v (Fin.last n) = b ∧ LinearIndependent ℂ v ∧
      let c := fun s t : ℂ => ∑ i : I, (s^(n-i.val) * t^i.val) • v i
      (∀ s t, s ≠ 0 ∨ t ≠ 0 → ∀ d ∈ bad, d.1 (c s t) ≠ 0 ∨ d.2 (c s t) ≠ 0) ∧
      (∀ h ∈ cuts, ∃ S : Finset ℂ, S.card = n ∧ ∀ t, h (c 1 t) = 0 ↔ t ∈ S)) := by
  classical
  intro n hn I V D a b hab bad cuts hbad hcuts
  let det : D × D → D := fun d => d.1 a • d.2 - d.2 a • d.1
  let L := cuts ∪ bad.image det
  have hL : ∀ h ∈ L, h ≠ 0 := by
    intro h hh
    rcases Finset.mem_union.mp hh with hc | himg
    · intro he
      exact (hcuts h hc).1 (by rw [he]; rfl)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp himg
      exact BertMove.form d.1 d.2 a (hbad d hd).1 (hbad d hd).2.1
  obtain ⟨v, hv0, hvn, hli, hL'⟩ := BertMove.pick hn a b hab L hL
  let j : Fin (n+1) := ⟨1, by omega⟩
  let P := fun h : D => BertMove.poly v h
  have hstart (h : D) : (P h).eval 0 = h a := by unfold P; rw [BertMove.start, hv0]
  have havoid : ∀ d ∈ bad, ∃ T : Finset ℂ, ∀ r : ℂ, r ∉ T → ∀ t : ℂ,
      (P d.1).eval t + r*t*d.1 (v j) ≠ 0 ∨ (P d.2).eval t + r*t*d.2 (v j) ≠ 0 := by
    intro d hd
    apply BertMove.avoid
    rw [hstart, hstart]
    have h := hL' (det d) (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem det hd)))
    exact h
  have hcut : ∀ h ∈ cuts, ∃ T : Finset ℂ, ∀ r : ℂ, r ∉ T →
      ∃ S : Finset ℂ, S.card = n ∧ ∀ t : ℂ, (P h).eval t + r*t*h (v j) = 0 ↔ t ∈ S := by
    intro h hh
    apply BertMove.simple hn
    · apply BertMove.degreeEq
      rw [hvn]
      exact (hcuts h hh).2
    · rw [hstart]
      exact (hcuts h hh).1
    · exact hL' h (Finset.mem_union.mpr (Or.inl hh))
  choose! U hu using havoid
  choose! W hw using hcut
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset
    (insert (-1 : ℂ) (bad.biUnion U ∪ cuts.biUnion W))
  have hr1 : 1+r ≠ 0 := by
    intro e
    apply hr
    apply Finset.mem_insert.mpr
    left
    linear_combination e
  have hr' : r ∉ bad.biUnion U ∪ cuts.biUnion W := fun h => hr (Finset.mem_insert_of_mem h)
  let z := fun i => BertMove.scale j r i • v i
  have hn' : Fin.last n ≠ j := by
    intro he
    have hh := congrArg Fin.val he
    change n = 1 at hh
    omega
  have hz : z (Fin.last n) = b := by simp [z, BertMove.scale, hn', hvn]
  have h0 : (0 : Fin (n+1)) ≠ j := by
    intro he
    have hh := congrArg Fin.val he
    exact Nat.zero_ne_one hh
  refine ⟨z, by simp [z, BertMove.scale, h0, hv0], hz, ?_, ?_, ?_⟩
  · apply hli.smul_of_isRightRegular (w := BertMove.scale j r)
    intro i
    refine (IsRegular.of_ne_zero ?_).right
    unfold BertMove.scale
    split
    · exact hr1
    · exact one_ne_zero
  · intro s t hst d hd
    change d.1 (∑ i, (s^(n-i.val) * t^i.val) • z i) ≠ 0 ∨
      d.2 (∑ i, (s^(n-i.val) * t^i.val) • z i) ≠ 0
    by_cases hs : s = 0
    · subst s
      have ht := hst.resolve_left (not_not.mpr rfl)
      rw [BertMove.infinity, hz, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact (hbad d hd).2.2.imp (mul_ne_zero (pow_ne_zero _ ht)) (mul_ne_zero (pow_ne_zero _ ht))
    · have hrU : r ∉ U d := fun hm => hr' (Finset.mem_union.mpr
        (Or.inl (Finset.mem_biUnion.mpr ⟨d, hd, hm⟩)))
      have ht := hu d hd r hrU (t/s)
      rw [BertMove.homog z s t hs, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      unfold z
      rw [BertMove.evalShift v d.1 j rfl, BertMove.evalShift v d.2 j rfl]
      exact ht.imp (mul_ne_zero (pow_ne_zero _ hs)) (mul_ne_zero (pow_ne_zero _ hs))
  · intro h hh
    have hrW : r ∉ W h := fun hm => hr' (Finset.mem_union.mpr
      (Or.inr (Finset.mem_biUnion.mpr ⟨h, hh, hm⟩)))
    obtain ⟨S,hS,hS'⟩ := hw h hh r hrW
    refine ⟨S,hS,fun t => ?_⟩
    change h (∑ i, ((1:ℂ)^(n-i.val) * t^i.val) • z i) = 0 ↔ t ∈ S
    simp only [one_pow, one_mul, z]
    rw [BertMove.evalShift v h j rfl]
    exact hS' t
