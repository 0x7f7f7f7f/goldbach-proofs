import Mathlib

namespace IsogenyDescent
theorem finite_quot {A L : Type} [CommGroup A] [CommGroup L] (deg : A →* L) (sur : Function.Surjective deg)
    (M J : Subgroup A) (fm : Finite (L ⧸ M.map deg)) (fj : Finite (deg.ker ⧸ J.subgroupOf deg.ker)) :
    Finite (A ⧸ (J ⊔ M)) := by
  let N := J ⊔ M
  apply Subgroup.finiteIndex_iff_finite_quotient.mp
  apply Subgroup.finiteIndex_iff.mpr
  change N.index ≠ 0
  rw [← Subgroup.relIndex_mul_index (show N ≤ N ⊔ deg.ker from le_sup_left),Subgroup.relIndex_sup_left]
  apply mul_ne_zero
  · intro h
    have bad := Subgroup.relIndex_eq_zero_of_le_left (show J ≤ N from le_sup_left) h
    exact Subgroup.index_ne_zero_of_finite bad
  · have index : (M ⊔ deg.ker).index ≠ 0 := by
      rw [← Subgroup.comap_map_eq,Subgroup.index_comap_of_surjective _ sur]
      exact Subgroup.index_ne_zero_of_finite
    exact fun eq => index (by rw [← Subgroup.relIndex_mul_index
      (show M ⊔ deg.ker ≤ N ⊔ deg.ker from sup_le_sup_right le_sup_right _),eq,mul_zero])

variable {k G B V : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommGroup G] [Finite G] [Group B] [AddCommGroup V] [Module k V]

theorem vanish [Fintype G] (w : G → V)
    (a : ∀ χ : G →* kˣ, ∑ x : G, (χ x : k) • w x = 0) : w 1 = 0 := by
  classical
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G k
  letI := Fintype.ofEquiv G e.symm.toEquiv
  have aux (x : G) (hx : x ≠ 1) : ∑ χ : G →* kˣ, (χ x : k) = 0 := by
    obtain ⟨ψ,hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G k hx
    have ha : (ψ x : k) ≠ 1 := fun h => hψ (Units.ext h)
    apply (mul_eq_zero.mp (show ((ψ x : k)-1) * (∑ χ : G →* kˣ, (χ x : k)) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr ha)
    rw [sub_mul,one_mul,sub_eq_zero,Finset.mul_sum]
    exact Equiv.sum_comp (Equiv.mulLeft ψ) (fun χ : G →* kˣ => (χ x : k))
  have z : ∑ χ : G →* kˣ, ∑ x : G, (χ x : k) • w x = 0 := Finset.sum_eq_zero fun i _ => a i
  rw [Finset.sum_comm,Finset.sum_eq_single (1 : G)] at z
  · rw [← Finset.sum_smul] at z
    simp only [map_one,Units.val_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at z
    exact (smul_eq_zero.mp z).resolve_left (by exact_mod_cast (Fintype.card_pos (α:=G →* kˣ)).ne')
  · intro x _ hx
    rw [← Finset.sum_smul,aux x hx,zero_smul]
  · simp

theorem fixed (ρ : B →* G) (T : B →* Module.End k V) (v : V)
    (ker : ∀ b, ρ b = 1 → T b v = v)
    (c : B →* kˣ)
    (S : Submodule k V) (sv : ∀ g, T g v ∈ S)
    (test : ∀ χ : G →* kˣ, ∀ y : V, y ∈ S →
      (∀ g : B, (χ (ρ g) : k) • T g y = y) → ∀ g, T g y = (c g : k) • y) :
    ∀ g, T g v = (c g : k) • v := by
  classical
  letI := Fintype.ofFinite G
  choose r hr using (fun x : ρ.range => x.property)
  let w (x : G) := if h : x ∈ ρ.range then T (r ⟨x,h⟩) v else 0
  have act (b : B) : w (ρ b) = T b v := by
    have h : ρ b ∈ ρ.range := ⟨b,rfl⟩
    dsimp only [w]
    rw [dif_pos h]
    have t := ker (b⁻¹ * r ⟨ρ b,h⟩) (by rw [map_mul,map_inv,hr];simp)
    have t' := congrArg (T b) t
    rwa [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] at t'
  have move (b : B) (x : G) : T b (w x) = w (ρ b * x) := by
    by_cases h : x ∈ ρ.range
    · obtain ⟨a,rfl⟩ := h
      rw [← map_mul,act,act,map_mul,Module.End.mul_apply]
    · have n : ρ b * x ∉ ρ.range := by
        intro m
        exact h ((ρ.range.mul_mem_cancel_left (show ρ b ∈ ρ.range from ⟨b,rfl⟩)).mp m)
      simp only [w,dif_neg h,dif_neg n,map_zero]
  let y (χ : G →* kˣ) := ∑ x : G, (χ x : k) • w x
  have hy (χ) (b : B) : (χ (ρ b) : k) • T b (y χ) = y χ := by
    unfold y
    rw [map_sum,Finset.smul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft (ρ b)) (fun x => (χ x : k) • w x))
    apply Finset.sum_congr rfl
    intro x _
    rw [map_smul,move,smul_smul]
    simp
  have mem (χ) : y χ ∈ S := by
    apply S.sum_mem
    intro x _
    apply S.smul_mem
    dsimp only [w]
    split
    · exact sv _
    · exact S.zero_mem
  intro g
  have z (χ : G →* kˣ) : ∑ x : G, (χ x : k) • (T g (w x) - (c g : k) • w x) = 0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,sub_eq_zero]
    have h := test χ (y χ) (mem χ) (hy χ) g
    unfold y at h
    rw [map_sum,Finset.smul_sum] at h
    simpa only [map_smul,smul_comm (c g : k)] using h
  have e := vanish (k:=k) (fun x => T g (w x) - (c g : k) • w x) z
  have one : w 1 = v := by simpa using act 1
  rwa [one,sub_eq_zero] at e
end IsogenyDescent

theorem Conjectures.LanglandsBridges.SplitIsogenyIntegralCharacterConductor : (by
  classical
  exact
    ∀ (k H D B Q A L I V : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [Group H] [Group D] [Group B] [CommGroup Q] [CommGroup A] [CommGroup L]
      [Group I] [AddCommGroup V] [Module k V]
      (p e r : ℕ) (b : B →* H) (u : B →* Q) (i : D →* B)
      (d : D →* H) (KB : ℕ → Subgroup B) (KH : ℕ → Subgroup H)
      (KD : ℕ → Subgroup D) (KQ : ℕ → Subgroup Q)
      (inc : Q →* A) (deg : A →* L) (M : Subgroup A)
      (θ : I → Fin r → kˣ) (art : Fin r → I → Q)
      (c : Q →* kˣ) (T : H →* Module.End k V),
      let fixes := fun (P : Subgroup H) (v : V) => ∀ g ∈ P, T g v = v
      let typeAt := fun (η : H →* kˣ) (v : V) =>
        ∀ h, T h v = (η h : k) • v
      let bound := fun n => KQ n ≤ c.ker
      (p.Prime → 0 < e →
        KB 0 = ⊤ → KH 0 = ⊤ → KD 0 = ⊤ → KQ 0 = ⊤ →
        (∀ n, (KB n).map b = KH n ∧ (KB n).map u = KQ n ∧
          (KD n).map i = KB n ⊓ u.ker) →
        (∀ g, d g = b (i g)) → (∀ g ∈ b.ker, c (u g) = 1) →
        (∀ n, (0 < n → ∀ x ∈ KQ n, ∃ t ∈ KB n, b t = 1 ∧ u t = x ^ e)) →
        (∀ n, (0 < n → ¬ p ∣ e → ∀ x ∈ KQ n, ∃ y ∈ KQ n, y ^ e = x)) →
        (∀ j g, c (art j g) = θ g j) →
        (∀ x : Q, ∃ t : Fin r → I, x = ∏ j, art j (t j)) →
        (∃ n, bound n) → Antitone KQ → Function.Surjective deg →
        (∀ x, deg (inc x) = 1) →
        (∀ x ∈ M, (deg x = 1 → x = 1)) → Finite (L ⧸ M.map deg) →
        (∀ v, Set.Finite (Set.range fun h => T h v)) →
        (∀ v : V, (fixes (Subgroup.map d ⊤) v → ∃ J : Subgroup A, J ≤ deg.ker ∧
          Finite (deg.ker ⧸ J.subgroupOf deg.ker) ∧
          (∀ g : B, (inc (u g) ∈ J → T (b g) v = v)) ∧
          ∀ χ : A →* kˣ, ((J ⊔ M) ≤ χ.ker → Set.Finite (Set.range χ) → v ≠ 0 →
            (∀ g : B, (χ (inc (u g)) : k) • T (b g) v = v) →
            ∀ j h, θ h j * χ (inc (art j h)) = 1))) →
        (∃! η : H →* kˣ, ∀ g, η (b g) = c (u g)) ∧
        (∀ η : H →* kˣ, ((∀ g, η (b g) = c (u g)) →
          (∀ v, (fixes (Subgroup.map d ⊤) v ↔ typeAt η v)) ∧
          (∀ v, (v ≠ 0 → typeAt η v → ∀ n, (fixes (KH n) v ↔ bound n))))) ∧
        (∃ n, bound n ∧ (∀ j, (bound j → n ≤ j)) ∧
          (n = 0 ↔ ∀ h j, θ h j = 1)) ∧
        (¬ p ∣ e → ∀ n : ℕ, (0 < n → (KD n).map d = KH n)))) := by
  classical
  intro k H D B Q A L I V _ _ _ _ _ _ _ _ _ _ _ _ p e r b u i d KB KH KD KQ inc deg M θ art c T
    fixes typeAt bound prime he kb kh kd kq maps hd ker lift roots eq gen ex anti sur hz free fin orbit eig
  have onto : Function.Surjective b := by
    intro h
    have h' : h ∈ (KB 0).map b := by rw [(maps 0).1,kh];trivial
    obtain ⟨g,_,rfl⟩ := h'
    exact ⟨g,rfl⟩
  have kd0 (x : D) : u (i x) = 1 := by
    have a : i x ∈ (KD 0).map i := ⟨x,by rw [kd];trivial,rfl⟩
    rw [(maps 0).2.2] at a
    exact a.2
  have cv : b.ker ≤ (c.comp u).ker := fun g hg => ker g hg
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨MonoidHom.liftOfSurjective b onto ⟨c.comp u,cv⟩,?_,?_⟩
    · intro g
      simp
    · intro η hη
      ext h
      obtain ⟨g,rfl⟩ := onto h
      simp [hη]
  · intro η hη
    constructor
    · intro v
      constructor
      · intro hv
        obtain ⟨J,hJ,fJ,fix,spec⟩ := eig v hv
        let P := J ⊔ M
        haveI : Finite (A ⧸ P) := IsogenyDescent.finite_quot deg sur M J fin fJ
        let π := QuotientGroup.mk' P
        let ρ := π.comp (inc.comp u)
        have hk (g) (hg : ρ g = 1) : T (b g) v = v := by
          have m : inc (u g) ∈ P := (QuotientGroup.eq_one_iff _).mp hg
          obtain ⟨x,hx,y,hy,e⟩ := Subgroup.mem_sup.mp m
          have e1 := congrArg deg e
          rw [map_mul,show deg x = 1 from hJ hx,one_mul,hz] at e1
          rw [free y hy e1,mul_one] at e
          exact fix g (e ▸ hx)
        intro h
        obtain ⟨g,rfl⟩ := onto h
        rw [hη]
        refine IsogenyDescent.fixed ρ (T.comp b) v hk (c.comp u) ⊤ (fun _ => Submodule.mem_top) ?_ g
        intro χ y _ act g
        change T (b g) y = (c (u g) : k) • y
        by_cases ny : y = 0
        · simp [ny]
        have fy : fixes (Subgroup.map d ⊤) y := by
          rintro _ ⟨x,_,rfl⟩
          have ee := act (i x)
          simpa [ρ,kd0,hd] using ee
        obtain ⟨J',hJ',fJ',fix',spec'⟩ := eig y fy
        let P' := J' ⊔ M
        haveI : Finite (A ⧸ P') := IsogenyDescent.finite_quot deg sur M J' fin fJ'
        let π' := QuotientGroup.mk' P'
        let ρ' := π'.comp (inc.comp u)
        have hk' (g) (hg : ρ' g = 1) : T (b g) y = y := by
          have m : inc (u g) ∈ P' := (QuotientGroup.eq_one_iff _).mp hg
          obtain ⟨x,hx,z,hy,e⟩ := Subgroup.mem_sup.mp m
          have e1 := congrArg deg e
          rw [map_mul,show deg x = 1 from hJ' hx,one_mul,hz] at e1
          rw [free z hy e1,mul_one] at e
          exact fix' g (e ▸ hx)
        have sy (g) : T (b g) y ∈ Submodule.span k {y} := by
          apply Submodule.mem_span_singleton.mpr
          refine ⟨(χ (ρ g) : k)⁻¹,?_⟩
          exact (inv_smul_eq_iff₀ (χ (ρ g)).ne_zero).mpr (act g).symm
        refine IsogenyDescent.fixed ρ' (T.comp b) y hk' (c.comp u) _ sy ?_ g
        intro β w mem ea l
        change T (b l) w = (c (u l) : k) • w
        by_cases nw : w = 0
        · simp [nw]
        obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp mem
        have es : s ≠ 0 := fun e => nw (by rw [e,zero_smul])
        have aa (g) : (β (ρ' g) : k) • T (b g) y = y := by
          have a := ea g
          rw [map_smul,smul_comm] at a
          exact smul_right_injective V es a
        have killed : P' ≤ (β.comp π').ker := by
          intro x hx
          change β (π' x) = 1
          rw [show π' x = 1 from (QuotientGroup.eq_one_iff _).mpr hx,map_one]
        have fc : Set.Finite (Set.range (β.comp π')) :=
          (Set.finite_range β).subset (by rintro _ ⟨x,rfl⟩;exact ⟨π' x,rfl⟩)
        have E := spec' (β.comp π') killed fc ny aa
        have heq : ∀ q, c q * β (π' (inc q)) = 1 := by
          intro q
          obtain ⟨t,rfl⟩ := gen q
          rw [map_prod,map_prod,map_prod,map_prod,← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one (fun j _ => by rw [eq];exact E j _)
        have a := congrArg (fun v : V => (c (u l) : k) • v) (aa l)
        change (c (u l) : k) • ((β (π' (inc (u l))) : k) • T (b l) y) = _ at a
        rw [smul_smul,← Units.val_mul,heq,Units.val_one,one_smul] at a
        rw [map_smul,a,smul_comm]
      · rintro ht _ ⟨g,_,rfl⟩
        rw [ht,hd,hη,kd0,map_one,Units.val_one,one_smul]
    · intro v vn ht n
      constructor
      · intro a x hx
        rw [← (maps n).2.1] at hx
        obtain ⟨g,hg,rfl⟩ := hx
        have z := a (b g) (by rw [← (maps n).1];exact ⟨g,hg,rfl⟩)
        rw [ht,hη] at z
        exact Units.ext (smul_left_injective k vn (z.trans (one_smul k v).symm))
      · intro a g hg
        rw [← (maps n).1] at hg
        obtain ⟨x,hx,rfl⟩ := hg
        have e : c (u x) = 1 := a (by rw [← (maps n).2.1];exact ⟨x,hx,rfl⟩)
        rw [ht,hη,e,Units.val_one,one_smul]
  · refine ⟨Nat.find ex,Nat.find_spec ex,fun j hj => Nat.find_min' ex hj,?_⟩
    constructor
    · intro h a j
      have H := Nat.find_spec ex
      rw [h] at H
      have h1 : c (art j a) = 1 := H (by rw [kq];trivial)
      rwa [eq] at h1
    · intro h
      have e0 : bound 0 := by
        intro x hx
        obtain ⟨t,rfl⟩ := gen x
        change c (∏ j, art j (t j)) = 1
        rw [map_prod]
        exact Finset.prod_eq_one fun j _ => (eq _ _).trans (h _ _)
      exact Nat.eq_zero_of_le_zero (Nat.find_min' ex e0)
  · intro pe n hn
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [hd,← (maps n).1]
      have iM : i x ∈ (KD n).map i := ⟨x,hx,rfl⟩
      rw [(maps n).2.2] at iM
      exact ⟨i x,iM.1,rfl⟩
    · intro h hm
      rw [← (maps n).1] at hm
      obtain ⟨g,hg,rfl⟩ := hm
      have hq : u g ∈ KQ n := by rw [← (maps n).2.1];exact ⟨g,hg,rfl⟩
      obtain ⟨y,hy,ey⟩ := roots n hn pe _ hq
      obtain ⟨t,ht,bt,ut⟩ := lift n hn y hy
      have hgt : g * t⁻¹ ∈ (KD n).map i := by
        rw [(maps n).2.2]
        refine ⟨(KB n).mul_mem hg ((KB n).inv_mem ht),?_⟩
        exact MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,ut,ey,mul_inv_cancel])
      obtain ⟨x,hx,ex⟩ := hgt
      exact ⟨x,hx,by rw [hd,ex,map_mul,map_inv,bt,inv_one,mul_one]⟩
