import Mathlib

open Polynomial in
theorem riAdd {k V O : Type} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup O]
    (inc : V →+ O) (f : V → V)
    (hf : ∀ (a : k) v, inc (a • v) = inc (a ^ 2 • f v)) (z : V) : inc z = 0 := by
  classical
  let N := Module.finrank k V
  let v : ℕ → V := fun i => (f^[i]) z
  have he (i : ℕ) (a : k) : inc (a • z) = inc ((a ^ 2 ^ i) • v i) := by
    induction i with
    | zero => simp [v]
    | succ i ih =>
      rw [ih,hf (a ^ 2 ^ i),pow_succ (2:ℕ) i, pow_mul]
      simp only [v,Function.iterate_succ_apply']
  have hdep : ¬ LinearIndependent k (fun i : Fin (N+1) => v i) := by
    intro h
    have hn := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hn
    exact (Nat.not_succ_le_self N) hn
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  choose b hb using fun i : Fin (N+1) =>
    IsAlgClosed.exists_pow_nat_eq (c i) (show 0 < 2 ^ i.val by positivity)
  let d := fun i : Fin (N+1) => 2 ^ (N - i.val)
  have hd : Function.Injective d := by
    intro i l h
    have h' : N - i.val = N - l.val := Nat.pow_right_injective (by decide : 2 ≤ 2) h
    exact Fin.ext (by omega)
  let P : Polynomial k := (∑ i, C (b i) * X ^ d i) - 1
  have dp : 0 < d j := by unfold d; positivity
  have cp : P.coeff (d j) = b j := by
    unfold P
    rw [coeff_sub,finsetSum_coeff,coeff_one,if_neg (by omega : d j ≠ 0),sub_zero,
      Finset.sum_eq_single j]
    · simp [coeff_C_mul_X_pow]
    · intro i _ hi
      rw [coeff_C_mul_X_pow,if_neg (fun h => hi (hd h.symm))]
    · simp
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P (by
    intro h
    have hn : P.natDegree = 0 := by simp [natDegree, h]
    have hz := coeff_eq_zero_of_natDegree_lt (show P.natDegree < d j by omega)
    rw [cp] at hz
    exact hj (by rw [← hb j,hz,zero_pow (by positivity)]))
  have et : ∑ i, b i * t ^ d i = 1 := by
    simpa only [IsRoot.def,P,eval_sub,eval_one,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,sub_eq_zero] using ht
  calc
    inc z = inc ((∑ i, b i * t ^ d i) • z) := by rw [et,one_smul]
    _ = ∑ i, inc ((b i * t ^ d i) • z) := by rw [Finset.sum_smul,map_sum]
    _ = ∑ i : Fin (N+1), inc (t ^ (2 ^ N) • c i • v i) := by
      apply Finset.sum_congr rfl
      intro i _
      have hdi : d i * 2 ^ i.val = 2 ^ N := by
        unfold d
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [he i,mul_pow,hb,← pow_mul,hdi,mul_comm, mul_smul]
    _ = 0 := by rw [← map_sum, ← Finset.smul_sum, hc, smul_zero,map_zero]


theorem riLin {k J V O : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    [AddCommGroup J] [Module k J] [FiniteDimensional k J]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup O] (D : (Fin 4 → J) →ₗ[k] Module.Dual k V)
    (Q : ↥(LinearMap.ker D) →+ J) (inc : J →+ O)
    (out : O →+ ((Module.Dual k V) ⧸ LinearMap.range D))
    (hQ : ∀ (c : k) x, Q (c • x) = c ^ 2 • Q x)
    (hi : ∀ z, inc z = 0 ↔ ∃ x : ↥(LinearMap.ker D), x.val 1 + Q x = z)
    (ho : ∀ o, out o = 0 ↔ ∃ z, inc z = o) (hs : Function.Surjective out) :
    ((∀ x : V, (∀ z : Fin 4 → J, z 1 = 0 → D z x = 0) → x = 0) → Subsingleton O) ∧
    ((∀ x, Q x = 0) → Subsingleton O → ∀ x : V, (∀ z : Fin 4 → J, z 1 = 0 → D z x = 0) → x = 0) := by
  classical
  constructor
  · intro h
    let P : (Fin 4 → J) →ₗ[k] J := LinearMap.proj 1
    let M := (LinearMap.ker P).map D
    have hz : M.dualCoannihilator = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      change x = 0
      apply h
      intro z hz
      exact (Submodule.mem_dualCoannihilator x).mp hx _ ⟨z,hz,rfl⟩
    have ht : M = ⊤ := by
      calc
        _ = M.dualCoannihilator.dualAnnihilator := Subspace.dualCoannihilator_dualAnnihilator_eq.symm
        _ = _ := by rw [hz]; simp
    have hall (f : Module.Dual k V) : ∃ z : Fin 4 → J, z 1 = 0 ∧ D z = f :=
      show f ∈ M from by rw [ht]; exact Submodule.mem_top
    have hr : LinearMap.range D = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro f
      obtain ⟨z,_,hz⟩ := hall f
      exact ⟨z,hz⟩
    have hu (j : J) : ∃ x : ↥(LinearMap.ker D), x.val 1 = j := by
      let z := fun _ : Fin 4 => j
      obtain ⟨w,hw,hw'⟩ := hall (D z)
      exact ⟨⟨z-w,LinearMap.mem_ker.mpr (by rw [map_sub,hw',sub_self])⟩,
        show z 1 - w 1 = j by rw [hw, sub_zero]⟩
    choose f hf using hu
    have ha (a : k) (j : J) : inc (a • j) = inc (a ^ 2 • Q (f j)) := by
      have he := (hi _).mpr ⟨a • f j,rfl⟩
      rw [map_add,hQ] at he
      change inc (a • (f j).val 1) + inc (a ^ 2 • Q (f j)) = 0 at he
      rw [hf] at he
      have htwo (u : J) : inc u + inc u = 0 := by
        have h2 : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
        rw [← map_add, ← two_smul k, h2,zero_smul,map_zero]
      exact add_right_cancel (he.trans (htwo _).symm)
    have hz' (o : O) : o = 0 := by
      have he : out o = 0 := by
        obtain ⟨y,hy⟩ := Submodule.mkQ_surjective (LinearMap.range D) (out o)
        rw [← hy, ← LinearMap.mem_ker,Submodule.ker_mkQ,hr]
        exact Submodule.mem_top
      obtain ⟨j,rfl⟩ := (ho o).mp he
      exact riAdd inc (fun j => Q (f j)) ha j
    exact ⟨fun a b => (hz' a).trans (hz' b).symm⟩
  · intro hq hO x hx
    by_contra h
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero k h
    obtain ⟨o,ho'⟩ := hs ((LinearMap.range D).mkQ l)
    have hr : l ∈ LinearMap.range D := by
      rw [← Submodule.ker_mkQ (LinearMap.range D),LinearMap.mem_ker,← ho',Subsingleton.elim o 0,map_zero]
    obtain ⟨z,rfl⟩ := hr
    obtain ⟨w,hw⟩ := (hi (z 1)).mp (Subsingleton.elim _ _)
    rw [hq,add_zero] at hw
    have he := hx (z-w.val) (by rw [Pi.sub_apply,hw,sub_self])
    rw [map_sub,LinearMap.mem_ker.mp w.property,sub_zero] at he
    exact hl he




theorem riJet : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]
      (F : Type) [Field F] [Algebra k F] (X : Type) (w : ℕ)
      (localize : X → F →+* HahnSeries ℤ k) (eta : X → HahnSeries ℤ k)
      (r dr dz : F) (S B : Finset X) (m e : X → ℕ) (root : X → k),
      let ev := fun (p : X) (d : ℕ) (a : F) => localize p a * eta p ^ d
      let cf := fun p d a (j : ℤ) => (ev p d a).coeff j
      let ord := fun p d a (j : ℤ) => ∀ i : ℤ, i < j → cf p d a i = 0
      let n := ∑ p ∈ S, m p
      0 < w → S.Nonempty → Disjoint S B → 30 * w < n →
      (∀ p, (p ∈ B ↔ 0 < e p) ∧ eta p ≠ 0 ∧
        ord p 18 r 0 ∧ ord p 19 dr (2 * (e p : ℤ)) ∧
        cf p 19 dr (2 * (e p : ℤ)) ≠ 0) →
      (∀ p ∈ S, root p ^ 2 = cf p 18 r 0) →
      dr ≠ 0 → (∀ z : F, z ^ 2 ≠ r) →
      (∀ (d : ℕ) (x : F) (T : Finset X) (v : X → ℕ), x ≠ 0 →
        (∀ p, ord p d x 0) → (∀ p ∈ T, ord p d x (v p)) →
        (∑ p ∈ T, v p) ≤ d * w) →
      let q := fun p => ((m p / 2 : ℕ) : ℤ)
      let a := fun (x : F × F) p => cf p 29 x.1
      let b := fun (x : F × F) p => cf p 20 x.2
      let poles := fun x : F × F => ∀ p,
        ord p 29 x.1 (-2 * (e p : ℤ)) ∧ ord p 20 x.2 (-2 * (e p : ℤ))
      let test := fun x : F × F => poles x ∧ (∀ p, ord p 20 x.2 0) ∧
        (∀ p ∈ B, ∀ j : ℤ, j < 0 → ¬ Even j → a x p j = 0) ∧
        ∀ p ∈ S, ord p 29 x.1 (q p) ∧ ord p 20 x.2 (q p) ∧
          (m p % 2 = 1 → a x p (q p) = root p * b x p (q p))
      let target := fun z : F => (∀ p, ord p 96 z 0) ∧
        (∀ p ∈ S, ord p 96 z (m p))
      let I := Σ p : ↥B, Fin (e p.val)
      let J := I → k
      let W := Fin 4 → J
      ∀ (P : Submodule k (F × F)) [FiniteDimensional k ↥P],
        (∀ x : F × F, x ∈ P ↔ (poles x ∧ ∀ p ∈ S, ord p 20 x.2 (q p) ∧
          ∀ i : ℤ, i < (((m p + 1) / 2 : ℕ) : ℤ) →
            a x p i + root p * b x p i = 0)) →
        ∀ (D : W →ₗ[k] Module.Dual k ↥P),
          (∀ (z : W) (x : ↥P), D z x =
            ∑ j : I,
              let p := j.1.val
              let i := -2 * (j.2.val : ℤ)
              z 0 j * a x.val p (i-1) + z 1 j * a x.val p (i-2) +
              z 2 j * b x.val p (i-1) + z 3 j * b x.val p (i-2)) →
          ((∀ x, test x → x = 0) ↔ ∀ x : ↥P, (∀ z : W, z 1 = 0 → D z x = 0) → x = 0)) := by
  classical
  intro k _ _ _ F _ _ X w localize eta r dr dz S B m e root ev cf ord n
    hw hS hSB hn hp hr hdr hnr hdeg q a b poles test target I J W P _ hP D hD
  have neg (p : X) (h : p ∉ B) : e p = 0 := by
    have hh : ¬ 0 < e p := fun hpos => h ((hp p).1.mpr hpos)
    omega
  constructor
  · intro h x hx
    apply Subtype.ext
    change x.val = 0
    apply h
    obtain ⟨hpol,hSx⟩ := (hP x.val).mp x.property
    have zero (j : I) :
        a x.val j.1.val (-2*(j.2.val:ℤ)-1) = 0 ∧
        b x.val j.1.val (-2*(j.2.val:ℤ)-1) = 0 ∧
        b x.val j.1.val (-2*(j.2.val:ℤ)-2) = 0 := by
      have f (u : Fin 4) (hu : u ≠ 1) :=
        hx (fun i t => if i = u ∧ t = j then 1 else 0) (by funext t; change (if (1:Fin 4) = u ∧ t = j then (1:k) else 0) = 0; simp [Ne.symm hu])
      have f0 := f 0 (by decide)
      have f2 := f 2 (by decide)
      have f3 := f 3 (by decide)
      rw [hD] at f0 f2 f3
      simpa [ite_mul] using And.intro f0 (And.intro f2 f3)
    refine ⟨hpol,?_,?_,?_⟩
    · intro p i hi
      by_cases hB : p ∈ B
      · by_cases hlow : i < -2*(e p:ℤ)
        · exact (hpol p).2 _ hlow
        let t := (-i-1).toNat / 2
        have ht : t < e p := by unfold t; omega
        let j : I := ⟨⟨p,hB⟩,⟨t,ht⟩⟩
        have hz := zero j
        change b x.val p i = 0
        rcases show i = -2*(t:ℤ)-1 ∨ i = -2*(t:ℤ)-2 by unfold t; omega with he|he
        · rw [he]; exact hz.2.1
        · rw [he]; exact hz.2.2
      · exact (hpol p).2 _ (by rw [neg p hB]; omega)
    · intro p hB i hi hodd
      by_cases hlow : i < -2*(e p:ℤ)
      · exact (hpol p).1 _ hlow
      let t := (-i-1).toNat / 2
      have ht : t < e p := by unfold t; omega
      have he : i = -2*(t:ℤ)-1 := by
        have hmod : i % 2 ≠ 0 := fun h => hodd ⟨i/2,by omega⟩
        unfold t
        omega
      rw [he]
      exact (zero ⟨⟨p,hB⟩,⟨t,ht⟩⟩).1
    · intro p hpS
      obtain ⟨hb,hx'⟩ := hSx p hpS
      refine ⟨?_,hb,?_⟩
      · intro i hi
        have hq := hx' i (by unfold q at hi; omega)
        have hv : b x.val p i = 0 := hb _ hi
        rw [hv,mul_zero,add_zero] at hq
        exact hq
      · intro ho
        have hq := hx' (q p) (by unfold q; omega)
        exact (eq_neg_of_add_eq_zero_left hq).trans (CharTwo.neg_eq _)
  · intro h x hx
    obtain ⟨hpol,hb,ha,hSx⟩ := hx
    have hp' : x ∈ P := by
      apply (hP x).mpr
      refine ⟨hpol, fun p hpS => ?_⟩
      obtain ⟨hu,hv,hw⟩ := hSx p hpS
      refine ⟨hv,fun i hi => ?_⟩
      by_cases hl : i < q p
      · rw [show a x p i = 0 from hu _ hl,show b x p i = 0 from hv _ hl,mul_zero,add_zero]
      · have he : i = q p := by unfold q at *; omega
        have ho : m p % 2 = 1 := by unfold q at *; omega
        rw [he,hw ho, CharTwo.add_self_eq_zero]
    have hz : (⟨x,hp'⟩ : ↥P) = 0 := by
      apply h
      intro z hz
      rw [hD]
      apply Finset.sum_eq_zero
      intro j _
      let p := j.1.val
      let i := -2 * (j.2.val:ℤ)
      have h1 : a x p (i-1) = 0 := ha p j.1.property _ (by unfold i; omega)
        (by rintro ⟨w,hw⟩; unfold i at hw; omega)
      have h2 : b x p (i-1) = 0 := hb p _ (by unfold i; omega)
      have h3 : b x p (i-2) = 0 := hb p _ (by unfold i; omega)
      change z 0 j * a x p (i-1) + z 1 j * a x p (i-2) + z 2 j * b x p (i-1) + z 3 j * b x p (i-2) = 0
      rw [h1,h2,h3,show z 1 j = 0 by rw [hz]; rfl]
      ring
    exact congrArg Subtype.val hz



open Finset Function HahnSeries Pointwise in
private theorem riLowerMul {k : Type} [Field k] {x y : HahnSeries ℤ k} {a b : ℤ}
    (hx : ∀ i, i < a → x.coeff i = 0) (hy : ∀ i, i < b → y.coeff i = 0) :
    (∀ i, i < a+b → (x*y).coeff i = 0) ∧ (x*y).coeff (a+b) = x.coeff a * y.coeff b := by
  constructor
  · intro i hi
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases (show p.1 < a ∨ p.2 < b by omega) with h | h
    · rw [hx _ h, zero_mul]
    · rw [hy _ h, mul_zero]
  · rw [HahnSeries.coeff_mul, Finset.sum_eq_single (a,b)]
    · rintro ⟨i,j⟩ hp hn
      rw [Finset.mem_antidiagonal] at hp
      have hs : i + j = a + b := hp.2.2
      have hn' : ¬ (i = a ∧ j = b) := fun h => hn (Prod.ext h.1 h.2)
      change x.coeff i * y.coeff j = 0
      rcases (show i < a ∨ j < b by omega) with h|h
      · rw [hx _ h, zero_mul]
      · rw [hy _ h, mul_zero]
    · intro h
      change x.coeff a * y.coeff b = 0
      by_contra hn
      apply h
      rw [Finset.mem_antidiagonal]
      exact ⟨(HahnSeries.mem_support _ _).mpr (left_ne_zero_of_mul hn), (HahnSeries.mem_support _ _).mpr (right_ne_zero_of_mul hn), rfl⟩


theorem riSeries : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]
      (F : Type) [Field F] [Algebra k F] (X : Type) (w : ℕ)
      (localize : X → F →+* HahnSeries ℤ k) (eta : X → HahnSeries ℤ k)
      (r dr dz : F) (S B : Finset X) (m e : X → ℕ) (root : X → k),
      let ev := fun (p : X) (d : ℕ) (a : F) => localize p a * eta p ^ d
      let cf := fun p d a (j : ℤ) => (ev p d a).coeff j
      let ord := fun p d a (j : ℤ) => ∀ i : ℤ, i < j → cf p d a i = 0
      let n := ∑ p ∈ S, m p
      0 < w → S.Nonempty → Disjoint S B → 30 * w < n →
      (∀ p, (p ∈ B ↔ 0 < e p) ∧ eta p ≠ 0 ∧
        ord p 18 r 0 ∧ ord p 19 dr (2 * (e p : ℤ)) ∧
        cf p 19 dr (2 * (e p : ℤ)) ≠ 0) →
      (∀ p ∈ S, root p ^ 2 = cf p 18 r 0) →
      dr ≠ 0 → (∀ z : F, z ^ 2 ≠ r) →
      (∀ (d : ℕ) (x : F) (T : Finset X) (v : X → ℕ), x ≠ 0 →
        (∀ p, ord p d x 0) → (∀ p ∈ T, ord p d x (v p)) →
        (∑ p ∈ T, v p) ≤ d * w) →
      let q := fun p => ((m p / 2 : ℕ) : ℤ)
      let a := fun (x : F × F) p => cf p 29 x.1
      let b := fun (x : F × F) p => cf p 20 x.2
      let poles := fun x : F × F => ∀ p,
        ord p 29 x.1 (-2 * (e p : ℤ)) ∧ ord p 20 x.2 (-2 * (e p : ℤ))
      let test := fun x : F × F => poles x ∧ (∀ p, ord p 20 x.2 0) ∧
        (∀ p ∈ B, ∀ j : ℤ, j < 0 → ¬ Even j → a x p j = 0) ∧
        ∀ p ∈ S, ord p 29 x.1 (q p) ∧ ord p 20 x.2 (q p) ∧
          (m p % 2 = 1 → a x p (q p) = root p * b x p (q p))
      let target := fun z : F => (∀ p, ord p 96 z 0) ∧
        (∀ p ∈ S, ord p 96 z (m p))
      (∀ x, test x → x ≠ 0 →
              let z := dr ^ 2 * (x.1 ^ 2 + r * x.2 ^ 2)
              z ≠ 0 ∧ target z)) := by
  classical
  intro k _ _ _ F _ _ X w localize eta r dr dz S B m e root ev cf ord n _ _ _ _ hp hroot hdr hr _ q a b poles test target x hx hne z
  haveI : CharP F 2 := charP_of_injective_ringHom (algebraMap k F).injective 2
  constructor
  · apply mul_ne_zero (pow_ne_zero 2 hdr)
    intro hz
    by_cases h : x.2 = 0
    · have h1 : x.1 = 0 := by simpa [h] using hz
      exact hne (Prod.ext h1 h)
    apply hr (x.1 / x.2)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 h)]
    exact (eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  have formula (p : X) : ev p 96 z = (ev p 19 dr * ev p 19 dr) *
      (ev p 29 x.1 * ev p 29 x.1 + ev p 18 r * (ev p 20 x.2 * ev p 20 x.2)) := by
    dsimp only [z,ev]
    rw [map_mul, map_add, map_pow, map_pow, map_mul, map_pow]
    ring
  have main (p : X) (l : ℤ) (hx1 : ord p 29 x.1 l) (hx2 : ord p 20 x.2 l) :
      let y := ev p 29 x.1 * ev p 29 x.1 + ev p 18 r * (ev p 20 x.2 * ev p 20 x.2)
      (∀ i, i < l + l → y.coeff i = 0) ∧
        y.coeff (l+l) = a x p l * a x p l + cf p 18 r 0 * (b x p l * b x p l) := by
    have h0 := (hp p).2.2.1
    dsimp only [ord,cf] at hx1 hx2 h0
    obtain ⟨ha, ha'⟩ := riLowerMul hx1 hx1
    obtain ⟨hb, hb'⟩ := riLowerMul hx2 hx2
    obtain ⟨hc, hc'⟩ := riLowerMul h0 hb
    rw [zero_add] at hc hc'
    dsimp only
    constructor
    · intro i hi
      rw [HahnSeries.coeff_add, ha _ hi, hc _ hi, zero_add]
    simp only [HahnSeries.coeff_add, ha', hc', hb', a,b,cf]
  have aux (p : X) := (hp p).2.2.2.1
  dsimp only [ord,cf] at aux
  constructor
  · intro p i hi
    have h := (main p _ (hx.1 p).1 (hx.1 p).2).1
    dsimp only [cf]
    rw [formula]
    exact (riLowerMul (riLowerMul (aux p) (aux p)).1 h).1 i (by omega)
  intro p hs i hi
  obtain ⟨hx1,hx2,hc⟩ := hx.2.2.2 p hs
  obtain ⟨hh,hval⟩ := main p _ hx1 hx2
  have hy : ∀ j, j < (m p : ℤ) → (ev p 29 x.1 * ev p 29 x.1 +
      ev p 18 r * (ev p 20 x.2 * ev p 20 x.2)).coeff j = 0 := by
    intro j hj
    by_cases hlt : j < q p + q p
    · exact hh j hlt
    have hq : j = q p + q p := by unfold q at hlt ⊢; omega
    have hodd : m p % 2 = 1 := by unfold q at hlt; omega
    rw [hq,hval,hc hodd,← hroot p hs, mul_mul_mul_comm (root p) _ (root p), ← sq, CharTwo.add_self_eq_zero]
  dsimp only [cf]
  rw [formula]
  exact (riLowerMul (riLowerMul (aux p) (aux p)).1 hy).1 i (by omega)


set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.ResidualInterpolationLinearTest : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]
      (F : Type) [Field F] [Algebra k F] (X : Type) (w : ℕ)
      (localize : X → F →+* HahnSeries ℤ k) (eta : X → HahnSeries ℤ k)
      (r dr dz : F) (S B : Finset X) (m e : X → ℕ) (root : X → k),
      let ev := fun (p : X) (d : ℕ) (a : F) => localize p a * eta p ^ d
      let cf := fun p d a (j : ℤ) => (ev p d a).coeff j
      let ord := fun p d a (j : ℤ) => ∀ i : ℤ, i < j → cf p d a i = 0
      let n := ∑ p ∈ S, m p
      0 < w → S.Nonempty → Disjoint S B → 30 * w < n →
      (∀ p, (p ∈ B ↔ 0 < e p) ∧ eta p ≠ 0 ∧
        ord p 18 r 0 ∧ ord p 19 dr (2 * (e p : ℤ)) ∧
        cf p 19 dr (2 * (e p : ℤ)) ≠ 0) →
      (∀ p ∈ S, root p ^ 2 = cf p 18 r 0) →
      dr ≠ 0 → (∀ z : F, z ^ 2 ≠ r) →
      (∀ (d : ℕ) (x : F) (T : Finset X) (v : X → ℕ), x ≠ 0 →
        (∀ p, ord p d x 0) → (∀ p ∈ T, ord p d x (v p)) →
        (∑ p ∈ T, v p) ≤ d * w) →
      let q := fun p => ((m p / 2 : ℕ) : ℤ)
      let a := fun (x : F × F) p => cf p 29 x.1
      let b := fun (x : F × F) p => cf p 20 x.2
      let poles := fun x : F × F => ∀ p,
        ord p 29 x.1 (-2 * (e p : ℤ)) ∧ ord p 20 x.2 (-2 * (e p : ℤ))
      let test := fun x : F × F => poles x ∧ (∀ p, ord p 20 x.2 0) ∧
        (∀ p ∈ B, ∀ j : ℤ, j < 0 → ¬ Even j → a x p j = 0) ∧
        ∀ p ∈ S, ord p 29 x.1 (q p) ∧ ord p 20 x.2 (q p) ∧
          (m p % 2 = 1 → a x p (q p) = root p * b x p (q p))
      let target := fun z : F => (∀ p, ord p 96 z 0) ∧
        (∀ p ∈ S, ord p 96 z (m p))
      let I := Σ p : ↥B, Fin (e p.val)
      let J := I → k
      let W := Fin 4 → J
      ∀ (P : Submodule k (F × F)) [FiniteDimensional k ↥P],
        (∀ x : F × F, x ∈ P ↔ (poles x ∧ ∀ p ∈ S, ord p 20 x.2 (q p) ∧
          ∀ i : ℤ, i < (((m p + 1) / 2 : ℕ) : ℤ) →
            a x p i + root p * b x p i = 0)) →
        ∀ (D : W →ₗ[k] Module.Dual k ↥P),
          (∀ (z : W) (x : ↥P), D z x =
            ∑ j : I,
              let p := j.1.val
              let i := -2 * (j.2.val : ℤ)
              z 0 j * a x.val p (i-1) + z 1 j * a x.val p (i-2) +
              z 2 j * b x.val p (i-1) + z 3 j * b x.val p (i-2)) →
          let U := LinearMap.ker D
          ∀ (Q : ↥U →+ J) (O : Type) [AddCommGroup O]
            (inc : J →+ O) (out : O →+ ((Module.Dual k ↥P) ⧸ LinearMap.range D)),
            (∀ (c : k) x, Q (c • x) = c ^ 2 • Q x) →
            (dz = 0 → ∀ x, Q x = 0) →
            (∀ z, inc z = 0 ↔ ∃ x : ↥U, x.val 1 + Q x = z) →
            (∀ o, out o = 0 ↔ ∃ z, inc z = o) → Function.Surjective out →
            let noPair := ∀ x, test x → x = 0
            (noPair → Subsingleton O) ∧
            (dz = 0 → Subsingleton O → noPair) ∧
            (∀ x, test x → x ≠ 0 →
              let z := dr ^ 2 * (x.1 ^ 2 + r * x.2 ^ 2)
              z ≠ 0 ∧ target z) ∧
            ((∀ z, target z → z = 0) → Subsingleton O) ∧
            (96 * w < n → Subsingleton O)) := by
  classical
  intro k _ _ _ F _ _ X w localize eta r dr dz S B m e root ev cf ord n
    hw hS hd hn he hr hdr hns hdeg q a b poles test target I J W P _ hP D hD U Q O _ inc out
    hQ hdq hi ho hs noPair
  have hj : noPair ↔ ∀ x : ↥P, (∀ z : W, z 1 = 0 → D z x = 0) → x = 0 :=
    riJet k F X w localize eta r dr dz S B m e root hw hS hd hn he hr hdr hns hdeg P hP D hD
  have ht : ∀ x, test x → x ≠ 0 →
      let z := dr ^ 2 * (x.1 ^ 2 + r * x.2 ^ 2)
      z ≠ 0 ∧ target z :=
    riSeries k F X w localize eta r dr dz S B m e root hw hS hd hn he hr hdr hns hdeg
  obtain ⟨h1,h2⟩ := riLin D Q inc out hQ hi ho hs
  have hp : noPair → Subsingleton O := fun h => h1 (hj.mp h)
  have hz : (∀ z, target z → z = 0) → Subsingleton O := by
    intro hh
    apply hp
    intro x hx
    by_contra hu
    obtain ⟨h₁,h₂⟩ := ht x hx hu
    exact h₁ (hh _ h₂)
  refine ⟨hp,fun h h' => hj.mpr (h2 (hdq h) h'),ht,hz,?_⟩
  intro hh
  apply hz
  intro z h
  by_contra h'
  exact (Nat.not_le.mpr hh) (hdeg 96 z S m h' h.1 h.2)


