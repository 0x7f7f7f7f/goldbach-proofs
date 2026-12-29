import Mathlib

namespace ClusterSeat

theorem generate {k R W X Z : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup W] [Module k W] [Fintype X] [Fintype Z]
    (ε : R →ₐ[k] k) (d : R →ₗ[k] W) (z : Z → R) (G : X → R)
    (hc : Fintype.card X = Fintype.card Z) (hu : ∀ x, IsUnit x ↔ ε x ≠ 0)
    (hd : ∀ x y, d (x*y) = ε x • d y + ε y • d x) (hz : ∀ i, ε (z i) = 0)
    (hg : ∀ i, G i ∈ Ideal.span (Set.range z))
    (hi : LinearIndependent k (fun i => d (G i))) :
    Ideal.span (Set.range z) = Ideal.span (Set.range G) := by
  classical
  let e : Z ≃ X := Fintype.equivOfCardEq hc.symm
  have hrow (i : Z) : ∃ c : Z → R, ∑ j, c j * z j = G (e i) :=
    Ideal.mem_span_range_iff_exists_fun.mp (hg (e i))
  choose c hcm using hrow
  let A : Matrix Z Z R := Matrix.of c
  have hm : A.mulVec z = G ∘ e := funext hcm
  have hli : LinearIndependent k (ε.mapMatrix A).row := by
    apply LinearIndependent.of_comp (Fintype.linearCombination k (fun j => d (z j)))
    have he : Fintype.linearCombination k (fun j => d (z j)) ∘ (ε.mapMatrix A).row =
        (fun i => d (G i)) ∘ e := by
      funext i
      change (∑ j, ε (c i j) • d (z j)) = d (G (e i))
      rw [← hcm i, map_sum]
      simp only [hd, hz, zero_smul, add_zero]
    rw [he]
    exact hi.comp e e.injective
  have hdet : IsUnit A.det := by
    rw [hu, ε.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero
  have hz' : A⁻¹.mulVec (G ∘ e) = z := by
    rw [← hm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    rw [← congrFun hz' j]
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self (e i)))
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact hg i

end ClusterSeat

namespace ClusterSeat

theorem cubic (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] :
    ∀ p q : k, ((∃ s : k, s^3 + p*s + q = 0 ∧ s^2+p = 0) ↔ q = 0) := by
  intro p q
  have aux (s : k) (hs : s ^ 2 + p = 0) : s ^ 3 + p * s = 0 := by
    rw [pow_succ, ← add_mul, hs, zero_mul]
  constructor
  · rintro ⟨s, h, hs⟩
    rwa [aux s hs, zero_add] at h
  · intro h
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-p) (n := 2) (by omega)
    have hs' : s ^ 2 + p = 0 := by rw [hs, neg_add_cancel]
    exact ⟨s, by rw [aux s hs', h, zero_add], hs'⟩

theorem support (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] {I : Type} [Fintype I] :
    ∀ S : Finset I, S.Nonempty →
      ((∃ U : I → k, (∑ i, U i) = 0 ∧ (∀ i, (U i ≠ 0 ↔ i ∈ S))) ↔ 2 ≤ S.card) := by
  classical
  intro S hS
  constructor
  · rintro ⟨U, hu, hm⟩
    by_contra h
    have hpos := Finset.card_pos.mpr hS
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    have ha : U a = 0 := by
      rw [← hu]
      symm
      apply Fintype.sum_eq_single a
      intro i hi
      exact not_ne_iff.mp (fun hne => hi (Finset.mem_singleton.mp ((hm i).mp hne)))
    exact (hm a).mpr (Finset.mem_singleton_self a) ha
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
    have hbe : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    let R := (S.erase a).erase b
    let v := ∑ _i ∈ R, (1 : k)
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({0, -v} : Finset k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hz' : -v - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz.2)
    let U := fun i : I => if i = a then z else if i = b then -v - z else if i ∈ S then 1 else 0
    have hm (i : I) : U i ≠ 0 ↔ i ∈ S := by
      by_cases hia : i = a
      · subst i
        simp [U, hz.1, ha]
      by_cases hib : i = b
      · subst i
        simp [U, hab.symm, hz', hb]
      simp [U, hia, hib]
    refine ⟨U, ?_, hm⟩
    have hv : (∑ i ∈ R, U i) = v := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      obtain ⟨hib, hi⟩ := Finset.mem_erase.mp hi
      obtain ⟨hia, hi⟩ := Finset.mem_erase.mp hi
      simp [U, hia, hib, hi]
    have hr : (∑ i ∈ S, U i) = ∑ i, U i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
        not_ne_iff.mp (fun hne => hi ((hm i).mp hne))
    rw [← hr, ← Finset.sum_erase_add S U ha, ← Finset.sum_erase_add _ U hbe]
    change (∑ i ∈ R, U i) + U b + U a = 0
    rw [hv, show U a = z by simp [U], show U b = -v - z by simp [U, hab.symm]]
    ring

end ClusterSeat

namespace ClusterSeat

theorem relation : (by
  classical
  exact
    ∀ (k R : Type) [Field k] [CharP k 2] [IsAlgClosed k]
      [CommRing R] [Algebra k R] (h : ℕ), 2 ≤ h →
      let r := 2*h-2
      let I := Fin r
      let V := Fin (5*h-5) → k
      ∀ (ε : R →ₐ[k] k) (d : R →ₗ[k] Module.Dual k V)
        (z : Fin (2*r-1) → R) (A B : I → R)
        (a b : I → k) (u v : V →ₗ[k] (I → k)),
        let J := Ideal.span (Set.range z)
        (∀ x, (IsUnit x ↔ ε x ≠ 0)) →
        (∀ x y, d (x*y) = ε x • d y + ε y • d x) →
        (∀ i, ε (z i) = 0) →
        (∀ i, A i ∈ J ∧ B i ∈ J ∧ a i ≠ 0) →
        Module.finrank k ↥(LinearMap.ker (u.prod v)) = h →
        (∀ x, (∑ i, v x i / (a i)^2) = 0) →
        (∀ x i, u x i = (a i)^3 * d (B i) x ∧
          v x i = (a i)^3 * d (A i) x + (a i)^2 * b i * d (B i) x) →
        (∀ f g : I → k,
          ((∑ i, (f i • d (A i) + g i • d (B i))) = 0 ↔
            ∃ t : k, (∀ i, f i = t * a i) ∧ (∀ i, g i = t * b i)))) := by
  intro k R _ _ _ _ _ h hh r I V ε d z A B a b u v J _ _ _ hab hk hs huv
  let W := (I → k) × (I → k)
  let P : V →ₗ[k] W :=
    (LinearMap.pi fun i => d (A i)).prod (LinearMap.pi fun i => d (B i))
  let coord (f : I → k) : Module.Dual k (I → k) := ∑ i, f i • LinearMap.proj i
  let form (f g : I → k) : Module.Dual k W := (coord f).coprod (coord g)
  have value (f g : I → k) (p : W) :
      form f g p = ∑ i, (f i * p.1 i + g i * p.2 i) := by
    change coord f p.1 + coord g p.2 = _
    simp only [coord, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply, Finset.sum_add_distrib]
  have proj (f : I → k) (i : I) : coord f (Pi.single i 1) = f i := by
    simp [coord, LinearMap.sum_apply, Pi.single_apply]
  have left (f g : I → k) (i : I) : form f g (Pi.single i 1, 0) = f i := by
    change coord f (Pi.single i 1) + coord g 0 = _
    rw [proj, map_zero, add_zero]
  have right (f g : I → k) (i : I) : form f g (0, Pi.single i 1) = g i := by
    change coord f 0 + coord g (Pi.single i 1) = _
    rw [proj, map_zero, zero_add]
  have eval (f g : I → k) (x : V) :
      (∑ i, (f i • d (A i) + g i • d (B i))) x = form f g (P x) := by
    rw [value, LinearMap.sum_apply]
    rfl
  have hn : form a b ≠ 0 := by
    let j : I := ⟨0, by dsimp [r]; omega⟩
    intro he
    have hj := LinearMap.congr_fun he (Pi.single j 1, 0)
    apply (hab j).2.2
    simpa only [left, LinearMap.zero_apply]
      using hj
  have hzero (x : V) : form a b (P x) = 0 := by
    rw [value, ← hs x]
    refine Finset.sum_congr rfl fun i _ => ?_
    change a i * d (A i) x + b i * d (B i) x = v x i / (a i)^2
    rw [(huv x i).2]
    apply (eq_div_iff (pow_ne_zero _ (hab i).2.2)).mpr
    ring
  have hker : LinearMap.ker P ≤ LinearMap.ker (u.prod v) := by
    intro x hx
    have he : P x = 0 := hx
    have hA (i : I) : d (A i) x = 0 := congrArg (fun y : W => y.1 i) he
    have hB (i : I) : d (B i) x = 0 := congrArg (fun y : W => y.2 i) he
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · funext i
      change u x i = 0
      rw [(huv x i).1, hB, mul_zero]
    · funext i
      change v x i = 0
      rw [(huv x i).2, hA, hB, mul_zero, mul_zero, add_zero]
  have him : LinearMap.range P = LinearMap.ker (form a b) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x, rfl⟩
      exact hzero x
    · have hk' := (Submodule.finrank_mono hker).trans_eq hk
      have hr := P.finrank_range_add_finrank_ker
      have hw := Module.Dual.finrank_ker_add_one_of_ne_zero hn
      have nv : Module.finrank k V = 5*h-5 := by
        simp only [V, Module.finrank_pi, Fintype.card_fin]
      have nw : Module.finrank k W = r + r := by
        simp only [W, I, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
      rw [nv] at hr
      rw [nw] at hw
      dsimp [r] at hw
      omega
  intro f g
  constructor
  · intro hfg
    have hvan (w : W) (hw : form a b w = 0) : form f g w = 0 := by
      have hr : w ∈ LinearMap.range P := by
        rw [him]
        exact hw
      obtain ⟨x, rfl⟩ := hr
      rw [← eval, hfg, LinearMap.zero_apply]
    obtain ⟨w,hw⟩ := LinearMap.surjective hn 1
    have hprop (p : W) : form f g p = form f g w * form a b p := by
      have hz := hvan (p - form a b p • w)
        (by rw [map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self])
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, mul_comm (form a b p)] at hz
      exact hz
    refine ⟨form f g w, ?_, ?_⟩
    · intro i
      simpa only [left] using
        hprop (Pi.single i 1, 0)
    · intro i
      simpa only [right] using
        hprop (0, Pi.single i 1)
  · rintro ⟨t, hf, hg⟩
    apply LinearMap.ext
    intro x
    rw [eval, LinearMap.zero_apply]
    calc
      _ = t * form a b (P x) := by
        rw [value, value, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hf, hg, mul_assoc, mul_assoc, mul_add]
      _ = 0 := by rw [hzero, mul_zero]

end ClusterSeat

namespace ClusterSeat

theorem dropSum {I W : Type} [Fintype I] [DecidableEq I] [AddCommMonoid W] (j : I) (f : I → W) :
    (∑ i, f i) = f j + ∑ i : {i : I // i ≠ j}, f i.val := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i = j) f]
  congr 1
  simp

theorem independent {k I W : Type} [Field k] [Fintype I]
    [AddCommGroup W] [Module k W] (A B : I → W) (a b : I → k)
    (ha : ∀ i, a i ≠ 0)
    (hr : ∀ f g : I → k, (∑ i, (f i • A i + g i • B i)) = 0 ↔
      ∃ t : k, (∀ i, f i = t * a i) ∧ ∀ i, g i = t * b i)
    (j : I) (v : I → k) (hv : ∀ i, v i ≠ 0) :
    LinearIndependent k (Sum.elim (fun i : {i : I // i ≠ j} => v i.val • A i.val) B) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let f := fun i : I => if h : i = j then 0 else c (.inl ⟨i,h⟩) * v i
  let g := fun i : I => c (.inr i)
  have hf (i : {i : I // i ≠ j}) : f i.val = c (.inl i) * v i.val := by
    simp [f, i.property]
  have he : ∑ i, (f i • A i + g i • B i) = 0 := by
    rw [Finset.sum_add_distrib, dropSum j (fun i => f i • A i)]
    have hz : f j = 0 := by simp [f]
    rw [hz, zero_smul, zero_add]
    rw [Fintype.sum_sum_type] at hc
    simp only [hf, mul_smul]
    exact hc
  obtain ⟨t,ht,hu⟩ := (hr f g).mp he
  have ht0 : t = 0 := by
    apply (mul_eq_zero.mp (show t * a j = 0 by rw [← ht]; simp [f])).resolve_right (ha j)
  subst t
  rintro (i | i)
  · exact (mul_eq_zero.mp ((hf i).symm.trans ((ht _).trans (zero_mul _)))).resolve_right (hv _)
  · exact (hu i).trans (zero_mul _)

end ClusterSeat

theorem Conjectures.LanglandsBridges.TripleClusterNormalEquations : (by
  classical
  exact
    ∀ (k R : Type) [Field k] [CharP k 2] [IsAlgClosed k]
      [CommRing R] [Algebra k R] (h : ℕ), 2 ≤ h →
      let r := 2*h-2
      let I := Fin r
      let V := Fin (5*h-5) → k
      ∀ (ε : R →ₐ[k] k) (d : R →ₗ[k] Module.Dual k V)
        (z : Fin (2*r-1) → R) (A B : I → R)
        (a b : I → k) (u v : V →ₗ[k] (I → k)),
        let J := Ideal.span (Set.range z)
        (∀ x, (IsUnit x ↔ ε x ≠ 0)) →
        (∀ x y, d (x*y) = ε x • d y + ε y • d x) →
        (∀ i, ε (z i) = 0) →
        (∀ i, A i ∈ J ∧ B i ∈ J ∧ a i ≠ 0) →
        Module.finrank k ↥(LinearMap.ker (u.prod v)) = h →
        (∀ x, (∑ i, v x i / (a i)^2) = 0) →
        (∀ x i, u x i = (a i)^3 * d (B i) x ∧
          v x i = (a i)^3 * d (A i) x + (a i)^2 * b i * d (B i) x) →
        (∀ p q : k, ((∃ s : k, s^3 + p*s + q = 0 ∧ s^2+p = 0) ↔ q = 0)) ∧
        LinearIndependent k (fun i => d (B i)) ∧
        (∀ f g : I → k,
          ((∑ i, (f i • d (A i) + g i • d (B i))) = 0 ↔
            ∃ t : k, (∀ i, f i = t * a i) ∧ (∀ i, g i = t * b i))) ∧
        (∃ w : I → R,
          (∀ i, IsUnit (w i) ∧ ε (w i) = a i) ∧
          (∑ i, w i * A i) ∈ Ideal.span (Set.range B) ∧
          ∀ j : I,
            let X := {i : I // i ≠ j} ⊕ I
            let G : X → R := Sum.elim (fun i => w i.val * A i.val) B
            J = Ideal.span (Set.range G) ∧ LinearIndependent k (fun i => d (G i))) ∧
        (∀ S : Finset I, S.Nonempty →
          ((∃ U : I → k, (∑ i, U i) = 0 ∧ (∀ i, (U i ≠ 0 ↔ i ∈ S))) ↔ 2 ≤ S.card))) := by
  classical
  intro k R _ _ _ _ _ h hh r I V ε d z A B a b u v J hu hd hz hj hdim hv huv
  have hr := ClusterSeat.relation k R h hh ε d z A B a b u v hu hd hz hj hdim hv huv
  have ha (i : I) : a i ≠ 0 := (hj i).2.2
  have hn : 0 < r := by dsimp [r]; omega
  let l : I := ⟨0,hn⟩
  have he (x : R) (hx : x ∈ J) : ε x = 0 := by
    obtain ⟨q,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
    simp [smul_eq_mul, map_sum, hz]
  have hB : LinearIndependent k (fun i => d (B i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    obtain ⟨s,hf,hg'⟩ := (hr (fun _ => 0) g).mp (by simpa using hg)
    have hs : s = 0 := (mul_eq_zero.mp (hf l).symm).resolve_right (ha l)
    simpa [hs] using hg'
  refine ⟨ClusterSeat.cubic k, hB, hr, ?_, ClusterSeat.support k⟩
  have deleted (j : I) (w : I → R) (hw : ∀ i, ε (w i) ≠ 0) :
      let X := {i : I // i ≠ j} ⊕ I
      let G : X → R := Sum.elim (fun i => w i.val * A i.val) B
      J = Ideal.span (Set.range G) ∧ LinearIndependent k (fun i => d (G i)) := by
    intro X G
    have hc : Fintype.card X = Fintype.card (Fin (2*r-1)) := by
      have hc' : Fintype.card {i : I // i ≠ j} = r - 1 := by
        rw [Fintype.card_subtype_compl (fun i : I => i = j)]
        simp [I]
      rw [Fintype.card_sum, hc', Fintype.card_fin, Fintype.card_fin]
      omega
    have hG (i : X) : G i ∈ J := by
      rcases i with i | i
      · exact J.mul_mem_left _ (hj i.val).1
      · exact (hj i).2.1
    have hlin : LinearIndependent k (fun i => d (G i)) := by
      have hi := ClusterSeat.independent (fun i => d (A i)) (fun i => d (B i)) a b ha hr j
        (fun i => ε (w i)) hw
      have hfun : (fun i => d (G i)) =
          Sum.elim (fun i : {i : I // i ≠ j} => ε (w i.val) • d (A i.val))
            (fun i => d (B i)) := by
        funext i
        rcases i with i | i
        · change d (w i.val * A i.val) = _
          rw [hd, he _ (hj i.val).1, zero_smul, add_zero]
          rfl
        · rfl
      rw [hfun]
      exact hi
    exact ⟨ClusterSeat.generate ε d z G hc hu hd hz hG hlin, hlin⟩
  let X := {i : I // i ≠ l} ⊕ I
  let G : X → R := Sum.elim (fun i => A i.val) B
  have hgen : J = Ideal.span (Set.range G) := by
    simpa only [G, one_mul] using (deleted l (fun _ => 1) (by simp)).1
  let e := algebraMap k R (a l)
  have hx : -(e * A l) ∈ Ideal.span (Set.range G) := by
    rw [← hgen]
    exact J.neg_mem (J.mul_mem_left _ (hj l).1)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
  let w : I → R := fun i => if hi : i = l then e else c (Sum.inl ⟨i,hi⟩)
  let q := fun i : I => c (Sum.inr i)
  have hw (i : {i : I // i ≠ l}) : w i.val = c (Sum.inl i) := by simp [w,i.property]
  have hw0 : w l = e := by simp [w]
  have eq0 : (∑ i, w i * A i) + ∑ i, q i * B i = 0 := by
    rw [ClusterSeat.dropSum l (fun i => w i * A i), hw0, add_assoc]
    simp only [hw]
    rw [Fintype.sum_sum_type] at hc
    exact (congrArg (fun x => e * A l + x) hc).trans (add_neg_cancel _)
  have deq : ∑ i, (ε (w i) • d (A i) + ε (q i) • d (B i)) = 0 := by
    have hm := congrArg d eq0
    rw [map_add, map_sum, map_sum, map_zero] at hm
    simp only [hd, fun i => he (A i) (hj i).1, fun i => he (B i) (hj i).2.1,
      zero_smul, add_zero] at hm
    rw [Finset.sum_add_distrib]
    exact hm
  obtain ⟨s, hs, _⟩ := (hr (fun i => ε (w i)) (fun i => ε (q i))).mp deq
  have hs1 : s = 1 := by
    apply (mul_eq_right₀ (ha l)).mp
    rw [← hs, hw0]
    exact ε.commutes (a l)
  have hwa (i : I) : ε (w i) = a i := by rw [hs, hs1, one_mul]
  have hwu (i : I) : ε (w i) ≠ 0 := by rw [hwa]; exact ha i
  refine ⟨w, fun i => ⟨(hu _).mpr (hwu i), hwa i⟩, ?_, fun j => deleted j w hwu⟩
  rw [eq_neg_of_add_eq_zero_left eq0]
  apply Submodule.neg_mem
  exact (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨q, rfl⟩
