import Mathlib

/- Orbit lemmas adapted from our verified WeightedAbelEulerPair,
   Conjectures.LanglandsBridges, revision b8c418b8eb. -/
namespace PlaneCycles
noncomputable section
open Finset Equiv Equiv.Perm

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def orb (σ : Perm α) (x : α) : Finset α := by
  classical
  exact univ.filter fun y => ∃ z : ℤ, (σ ^ z) x = y

def cycles (σ : Perm α) := univ.image (orb σ)

variable {σ : Perm α} {S : Finset α} {x y : α}

omit [DecidableEq α] in
lemma mem_orb : y ∈ orb σ x ↔ σ.SameCycle x y := by
  classical
  simp [orb, SameCycle]

omit [DecidableEq α] in
lemma self_mem_orb (σ : Perm α) (x : α) : x ∈ orb σ x :=
  mem_orb.mpr (.refl _ _)

lemma mem_cycles : S ∈ cycles σ ↔ ∃ x, orb σ x = S := by simp [cycles]

lemma orb_mem_cycles (σ : Perm α) (x : α) : orb σ x ∈ cycles σ := mem_cycles.mpr ⟨x,rfl⟩

omit [DecidableEq α] in
lemma orb_eq (h : y ∈ orb σ x) : orb σ y = orb σ x := by
  replace h := mem_orb.mp h
  ext z
  rw [mem_orb, mem_orb]
  exact ⟨fun e => h.trans e, fun e => h.symm.trans e⟩

lemma orb_eq_of_mem (hS : S ∈ cycles σ) (h : x ∈ S) : orb σ x = S := by
  obtain ⟨y, rfl⟩ := mem_cycles.mp hS
  exact orb_eq h

lemma cycle_pos (h : S ∈ cycles σ) : 0 < S.card := by
  obtain ⟨x, rfl⟩ := mem_cycles.mp h
  exact Finset.card_pos.mpr ⟨_, self_mem_orb σ x⟩

lemma cycle_invariant (h : S ∈ cycles σ) (x : α) : σ x ∈ S ↔ x ∈ S := by
  obtain ⟨y, rfl⟩ := mem_cycles.mp h
  rw [mem_orb, mem_orb, sameCycle_apply_right]

lemma cycles_disjoint (σ : Perm α) :
    (↑(cycles σ) : Set (Finset α)).PairwiseDisjoint (fun c => c) := by
  rw [Finset.pairwiseDisjoint_iff]
  rintro c hc d hd ⟨x,hx⟩
  rw [← orb_eq_of_mem hc (mem_inter.mp hx).1, ← orb_eq_of_mem hd (mem_inter.mp hx).2]

lemma cycles_cover (σ : Perm α) : (cycles σ).biUnion (fun c => c) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_biUnion.mpr ⟨_, orb_mem_cycles σ x, self_mem_orb σ x⟩

lemma cycles_size (σ : Perm α) : ∑ c ∈ cycles σ, c.card = Fintype.card α := by
  rw [← Finset.card_biUnion (cycles_disjoint σ), cycles_cover, card_univ]

lemma cycles_sum (σ : Perm α) (f : α → ℕ) : ∑ c ∈ cycles σ, ∑ i ∈ c, f i = ∑ i, f i := by
  rw [← Finset.sum_biUnion (cycles_disjoint σ), cycles_cover]

lemma cycles_card_le (σ : Perm α) : (cycles σ).card ≤ Fintype.card α := by
  simpa only [card_univ, cycles] using card_image_le (s := (univ : Finset α)) (f := orb σ)

omit [DecidableEq α] in
lemma const_orb {A : Type} {d : α → A} (h : ∀ x, d (σ x) = d x)
    (hy : y ∈ orb σ x) : d y = d x := by
  obtain ⟨n,rfl⟩ := (mem_orb.mp hy).exists_nat_pow_eq
  clear hy
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, h, ih]

omit [DecidableEq α] [DecidableEq β] in
lemma orb_embed (e : α ↪ β) {τ : Perm β} (h : ∀ x, τ (e x) = e (σ x)) (x : α) :
    orb τ (e x) = (orb σ x).map e := by
  have hp (n : ℕ) : (τ ^ n) (e x) = e ((σ ^ n) x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, h]
  ext y
  rw [mem_map, mem_orb]
  constructor
  · intro hy
    obtain ⟨n,rfl⟩ := hy.exists_nat_pow_eq
    exact ⟨_, mem_orb.mpr ((SameCycle.refl σ x).pow_right (n := n)), (hp n).symm⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨n,rfl⟩ := (mem_orb.mp hz).exists_nat_pow_eq
    rw [← hp]
    exact (SameCycle.refl τ (e x)).pow_right

end
end PlaneCycles

open Equiv Finset in
open Equiv.Perm hiding Disjoint in
open PlaneCycles in
private theorem ppType : ∀ (n : ℕ) (τ : Equiv.Perm (Fin n)),
      (cycles τ).val.map Finset.card =
        τ.cycleType + Multiset.replicate (n - τ.cycleType.sum) 1 := by
  classical
  intro n τ
  let one : Fin n → Finset (Fin n) := fun x => {x}
  let A := τ.cycleFactorsFinset.image Equiv.Perm.support
  let B := τ.supportᶜ.image one
  have hs (x : Fin n) (hx : x ∈ τ.support) : (τ.cycleOf x).support = orb τ x := by
    ext y
    rw [mem_support_cycleOf_iff' (mem_support.mp hx), mem_orb]
  have hf (x : Fin n) (hx : x ∈ τ.supportᶜ) : one x = orb τ x := by
    ext y
    rw [mem_orb, show one x = {x} from rfl, mem_singleton]
    exact ⟨fun e => e ▸ SameCycle.refl τ x,
      fun e => (e.eq_of_left (notMem_support.mp (mem_compl.mp hx))).symm⟩
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro S hS hS'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hS
    obtain ⟨x, hx, he⟩ := mem_image.mp hS'
    exact mem_compl.mp hx (mem_cycleFactorsFinset_support_le hp (show x ∈ p.support by
      rw [← he]; exact mem_singleton_self x))
  have hdecomp : cycles τ = A.disjUnion B hdis := by
    ext S
    rw [mem_cycles, mem_disjUnion]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ τ.support
      · exact Or.inl (mem_image.mpr ⟨τ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr hx, hs x hx⟩)
      · exact Or.inr (mem_image.mpr ⟨x, mem_compl.mpr hx, hf x (mem_compl.mpr hx)⟩)
    · rintro (h | h)
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
        obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hp).1.nonempty_support
        exact ⟨x, by rw [cycle_is_cycleOf hx hp, hs x (mem_cycleFactorsFinset_support_le hp hx)]⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
        exact ⟨x, (hf x hx).symm⟩
  have hinj : Set.InjOn Equiv.Perm.support (τ.cycleFactorsFinset : Set (Equiv.Perm (Fin n))) := by
    intro p hp q hq e
    obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hp).1.nonempty_support
    have hy : x ∈ q.support := e ▸ hx
    exact (cycle_is_cycleOf hx hp).trans (cycle_is_cycleOf hy hq).symm
  have hi : Set.InjOn one (↑(τ.supportᶜ : Finset (Fin n)) : Set (Fin n)) := by
    intro x _ y _ he
    simpa [one] using he
  rw [hdecomp]
  change (A.val + B.val).map Finset.card = _
  dsimp only [A, B]
  rw [Multiset.map_add, image_val_of_injOn hinj, image_val_of_injOn hi, Multiset.map_map,
    Multiset.map_map, cycleType_def]
  congr 1
  simp only [Function.comp_def, one, card_singleton, Multiset.map_const']
  rw [← Finset.card_def, Finset.card_compl, Fintype.card_fin, ← sum_cycleType]
  rfl

open PlaneCycles in
private theorem ppSign {E : Type} [Field E] [CharZero E] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (hall : ∀ (n : ℕ) (τ : Equiv.Perm (Fin n)),
      (cycles τ).val.map Finset.card =
        τ.cycleType + Multiset.replicate (n - τ.cycleType.sum) 1) :
    ∀ u : Finset (Fin m), u = u.image σ →
      (-1 : E)^u.card * (-1 : E)^((u ×ˢ u).filter
        (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card =
      (-1 : E)^((cycles σ).filter (fun c => c ⊆ u)).card := by
  intro u hu
  have inv (x : Fin m) : σ x ∈ u ↔ x ∈ u := by
    calc
      σ x ∈ u ↔ σ x ∈ u.image σ := by rw [← hu]
      _ ↔ x ∈ u := by
        constructor
        · intro hx
          obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
          exact σ.injective he ▸ hy
        · intro hx
          exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  let f := u.orderEmbOfFin rfl
  let e := (u.orderIsoOfFin rfl).toEquiv
  let τ : Equiv.Perm (Fin u.card) := e.symm.permCongr (σ.subtypePerm (p := (· ∈ u)) inv)
  have comm (i : Fin u.card) : σ (f i) = f (τ i) := by
    change σ (e i).val = (e (τ i)).val
    unfold τ
    rw [Equiv.permCongr_apply, e.apply_symm_apply]
    rfl
  have mem (i : Fin u.card) : f i ∈ u := u.orderEmbOfFin_mem rfl i
  have cyc (i : Fin u.card) : (orb τ i).map f.toEmbedding = orb σ (f i) :=
    (orb_embed f.toEmbedding (σ := τ) (τ := σ) comm i).symm
  have cycles_eq : (cycles σ).filter (fun c => c ⊆ u) =
      (cycles τ).image (Finset.map f.toEmbedding) := by
    ext c
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hc, hcu⟩
      obtain ⟨x, rfl⟩ := mem_cycles.mp hc
      have hx := hcu (self_mem_orb σ x)
      refine ⟨orb τ (e.symm ⟨x,hx⟩), orb_mem_cycles _ _, ?_⟩
      rw [cyc]
      change orb σ (e (e.symm ⟨x,hx⟩)).val = _
      rw [e.apply_symm_apply]
    · rintro ⟨c, hc, rfl⟩
      constructor
      · obtain ⟨i, rfl⟩ := mem_cycles.mp hc
        rw [cyc]
        exact orb_mem_cycles _ _
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact mem i
  have hcard := congrArg Multiset.card (hall _ τ)
  simp only [Multiset.card_map, Finset.card_val, Multiset.card_add,
    Multiset.card_replicate] at hcard
  have prod (g : Fin m → ℤˣ) : (∏ i ∈ u, g i) = ∏ i, g (f i) := by
    have hp := Finset.prod_map Finset.univ f.toEmbedding g
    rw [show Finset.univ.map f.toEmbedding = u from u.map_orderEmbOfFin_univ rfl] at hp
    exact hp
  let N := ((u ×ˢ u).filter (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card
  have hsign : (-1 : ℤˣ)^N = Equiv.Perm.sign τ := by
    unfold N
    rw [← Finset.prod_const, Finset.prod_filter, Finset.prod_product, prod,
      Equiv.Perm.sign_eq_prod_prod_Ioi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [prod, show Finset.Ioi i = Finset.univ.filter (fun j => i < j) by ext; simp,
      Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [comm, f.lt_iff_lt]
    by_cases hij : i < j
    · rcases lt_or_gt_of_ne (τ.injective.ne hij.ne) with h|h
      · simp [hij,h,h.not_gt]
      · simp [hij,h,h.not_gt]
    · simp [hij]
  rw [Equiv.Perm.sign_of_cycleType] at hsign
  have hs : (-1 : E)^N = (-1 : E)^(τ.cycleType.sum + τ.cycleType.card) := by
    simpa using congrArg (fun z : ℤˣ => ((z : ℤ) : E)) hsign
  have hle : τ.cycleType.sum ≤ u.card := by simpa using τ.sum_cycleType_le
  have he : u.card + (τ.cycleType.sum + τ.cycleType.card) =
      (cycles τ).card + 2 * τ.cycleType.sum := by omega
  change (-1 : E)^u.card * (-1 : E)^N = _
  rw [cycles_eq, Finset.card_image_of_injective _ (Finset.map_injective _),
    hs, ← pow_add, he, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

open PlaneCycles in
private theorem ppFactors {E : Type} [Field E] [CharZero E] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (q : E) (hsign : ∀ u : Finset (Fin m), u = u.image σ →
      (-1 : E)^u.card * (-1 : E)^((u ×ˢ u).filter
        (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card =
      (-1 : E)^((cycles σ).filter (fun c => c ⊆ u)).card) :
    (∑ u : Finset (Fin m), if u = u.image σ then
      (-1 : E)^u.card * (-1 : E)^((u ×ˢ u).filter
        (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card * q^(m-u.card) else 0) =
      ∏ c ∈ cycles σ, (q^c.card - 1) := by
  classical
  let join (t : Finset (Finset (Fin m))) := t.biUnion (fun c => c)
  let pick (u : Finset (Fin m)) := (cycles σ).filter (fun c => c ⊆ u)
  have hmem (t : Finset (Finset (Fin m))) (ht : t ⊆ cycles σ) (x : Fin m) :
      x ∈ join t ↔ orb σ x ∈ t := by
    constructor
    · intro hx
      obtain ⟨c,hc,hx⟩ := Finset.mem_biUnion.mp hx
      rw [orb_eq_of_mem (ht hc) hx]
      exact hc
    · intro hx
      exact Finset.mem_biUnion.mpr ⟨_,hx,self_mem_orb σ x⟩
  have hpick (u : Finset (Fin m)) : pick u ⊆ cycles σ := Finset.filter_subset _ _
  have hinv (t : Finset (Finset (Fin m))) (ht : t ⊆ cycles σ) :
      join t = (join t).image σ := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨c,hc,hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨c,hc,(cycle_invariant (ht hc) x).mpr hx⟩
    · rw [Finset.card_image_of_injective _ σ.injective]
  have hleft (t : Finset (Finset (Fin m))) (ht : t ⊆ cycles σ) :
      pick (join t) = t := by
    ext c
    unfold pick
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hc,hs⟩
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (cycle_pos hc)
      rw [← orb_eq_of_mem hc hx]
      exact (hmem t ht x).mp (hs hx)
    · intro hc
      exact ⟨ht hc, fun x hx => Finset.mem_biUnion.mpr ⟨c,hc,hx⟩⟩
  have hright (u : Finset (Fin m)) (hu : u = u.image σ) :
      join (pick u) = u := by
    have he (x : Fin m) : (σ x ∈ u) = (x ∈ u) := by
      apply propext
      calc
        σ x ∈ u ↔ σ x ∈ u.image σ := by rw [← hu]
        _ ↔ x ∈ u := by simp [Finset.mem_image, σ.injective.eq_iff]
    ext x
    rw [hmem (pick u) (hpick u)]
    unfold pick
    rw [Finset.mem_filter]
    constructor
    · exact fun h => h.2 (self_mem_orb σ x)
    · intro hx
      refine ⟨orb_mem_cycles σ x, ?_⟩
      intro y hy
      rwa [const_orb (d := fun z => z ∈ u) he hy]
  have hsize (t : Finset (Finset (Fin m))) (ht : t ⊆ cycles σ) :
      (∑ c ∈ cycles σ \ t, c.card) = m - (join t).card := by
    have h := Finset.sum_sdiff (f := Finset.card) ht
    have hj : (join t).card = ∑ c ∈ t, c.card :=
      Finset.card_biUnion (fun _ hc _ hd hne => cycles_disjoint σ (ht hc) (ht hd) hne)
    rw [cycles_size, Fintype.card_fin] at h
    omega
  rw [← Finset.sum_filter]
  symm
  rw [show (∏ c ∈ cycles σ, (q ^ c.card - 1)) =
        ∏ c ∈ cycles σ, ((-1 : E) + q^c.card) from
      Finset.prod_congr rfl (fun _ _ => by rw [sub_eq_add_neg, add_comm]),
    Finset.prod_add]
  apply Finset.sum_nbij' join pick
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hinv t (Finset.mem_powerset.mp ht)⟩
  · intro u _
    exact Finset.mem_powerset.mpr (hpick u)
  · intro t ht
    exact hleft t (Finset.mem_powerset.mp ht)
  · intro u hu
    exact hright u (Finset.mem_filter.mp hu).2
  · intro t ht
    have hsub := Finset.mem_powerset.mp ht
    rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum, hsize t hsub, hsign _ (hinv t hsub)]
    rw [show ((cycles σ).filter (fun c => c ⊆ join t)) = t from hleft t hsub]

private theorem ppRank : (by
  classical
  exact
    ∀ (E : Type) [Field E] (m t : ℕ) (top : Fin m → Bool),
      let T := Fin t
      let d := ∏ i, if top i then (79 : ℕ) else 1
          let I := Finset (Fin m)
          let J := I × T
          let Z := J → E
          let A := Fin d → Z
          ∀ (wt : J → ℤ) (G : Matrix J J E),
            (∀ (a b : ℕ) (o : Fin d),
              let X := Fin a → E
              let Y := Fin b → E
              ∀ (f : X →ₗ[E] Y) (e : X →ₗ[E] A)
                (r : Module.End E X) (u : Module.End E Y)
                (P : ℤ → Module.End E X) (Q : ℤ → Module.End E Y),
                Function.Surjective e → LinearMap.ker f ≤ LinearMap.ker e →
                (∀ x, f (r x) = u (f x)) →
                (∀ x, e (r x) o = G.mulVec (e x o)) →
                (∀ j x, f (P j x) = Q j (f x)) →
                (∀ j x i, e (P j x) o i = if wt i = j then e x o i else 0) →
                ((∀ i, top i = true) → 158 ^ m * t ≤ b) ∧
                (∃ W : Submodule E Y, ∃ l : Y →ₗ[E] Z,
                  (∀ z, ∃ y ∈ W, l y = z) ∧
                  (∀ y ∈ W, u y ∈ W ∧ l (u y) = G.mulVec (l y)) ∧
                  (∀ j, ∀ y ∈ W, Q j y ∈ W ∧
                    ∀ i, l (Q j y) i = if wt i = j then l y i else 0)))) := by
  classical
  intro E _ m t top T d I J Z A wt G a b o X Y f e r u P Q he hk hr hu hp hq
  obtain ⟨B,hB⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  obtain ⟨R,hR⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let L := e.comp (R.comp B)
  have hl (x : X) : L (f x) = e x := by
    have h₁ : B (f x) = f.rangeRestrict x := DFunLike.congr_fun hB (f.rangeRestrict x)
    have h₂ : f (R (B (f x))) = f x := by
      rw [h₁]
      exact congrArg Subtype.val (DFunLike.congr_fun hR (f.rangeRestrict x))
    apply sub_eq_zero.mp
    have hh : R (B (f x)) - x ∈ f.ker := by rw [LinearMap.mem_ker, map_sub, h₂, sub_self]
    simpa only [L, LinearMap.comp_apply, map_sub] using LinearMap.mem_ker.mp (hk hh)
  constructor
  · intro ht
    have hs : Function.Surjective L := fun y => by
      obtain ⟨x, hx⟩ := he y
      exact ⟨f x, (hl x).trans hx⟩
    have hdim := LinearMap.finrank_le_finrank_of_surjective hs
    have hd : d = 79^m := by simp [d, ht]
    change Module.finrank E (Fin d → ((Finset (Fin m) × Fin t) → E)) ≤ Module.finrank E (Fin b → E) at hdim
    rw [Module.finrank_pi_fintype E] at hdim
    simpa only [hd, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_finset, ← mul_assoc, ← mul_pow, show (79:ℕ) * 2 = 158 from rfl] using hdim
  let l : Y →ₗ[E] Z := (LinearMap.proj o).comp L
  have hf (x : X) : l (f x) = e x o := congrFun (hl x) o
  refine ⟨f.range, l, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x, hx⟩ := he (fun _ => z)
    exact ⟨f x, ⟨x, rfl⟩, by rw [hf, hx]⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨r x, hr x⟩, by rw [← hr, hf, hf, hu]⟩
  · rintro j _ ⟨x, rfl⟩
    refine ⟨⟨P j x, hp j x⟩, ?_⟩
    intro i
    rw [← hp, hf, hf, hq]

theorem Conjectures.LanglandsBridges.PuncturedPlaneScalarReturn : (by
  classical
  exact
    ∀ (p q t : ℕ) [Fact p.Prime], p ≠ 2 → 1 < q →
      let E := AlgebraicClosure (Padic p)
      let T := Fin t
      ∀ (deg : T → ℤ) (F : Matrix T T E), (∀ i j, F i j ≠ 0 → deg i = deg j) →
        let tr := fun (u : ℤ) => if Even u then (1 : E) else -1
        let s := ∑ i, tr (deg i) * F i i
        (∀ (m : ℕ) (σ : Equiv.Perm (Fin m)) (top : Fin m → Bool),
          0 < m → (∀ i, top (σ i) = top i) →
          let d := ∏ i, if top i then (79 : ℕ) else 1
          let I := Finset (Fin m)
          let J := I × T
          let Z := J → E
          let A := Fin d → Z
          let wt : J → ℤ := fun x => deg x.2 + 2*(m : ℤ) - (x.1.card : ℤ)
          let sign := fun u : I => (-1 : E) ^
            ((u ×ˢ u).filter (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card
          ∀ G : Matrix J J E, G = Matrix.of (fun i j : J =>
            if i.1 = j.1.image σ then sign j.1 * (q : E) ^ (m-j.1.card) * F i.2 j.2
            else 0) →
            let c := ((q : E)-1) ^ (m - σ.cycleType.sum) *
              (σ.cycleType.map fun n => (q : E)^n - 1).prod
            let g := ∑ i, tr (wt i) * G i i
            (∀ (a b : ℕ) (o : Fin d),
              let X := Fin a → E
              let Y := Fin b → E
              ∀ (f : X →ₗ[E] Y) (e : X →ₗ[E] A)
                (r : Module.End E X) (u : Module.End E Y)
                (P : ℤ → Module.End E X) (Q : ℤ → Module.End E Y),
                Function.Surjective e → LinearMap.ker f ≤ LinearMap.ker e →
                (∀ x, f (r x) = u (f x)) →
                (∀ x, e (r x) o = G.mulVec (e x o)) →
                (∀ j x, f (P j x) = Q j (f x)) →
                (∀ j x i, e (P j x) o i = if wt i = j then e x o i else 0) →
                ((∀ i, top i = true) → 158 ^ m * t ≤ b) ∧
                (∃ W : Submodule E Y, ∃ l : Y →ₗ[E] Z,
                  (∀ z, ∃ y ∈ W, l y = z) ∧
                  (∀ y ∈ W, u y ∈ W ∧ l (u y) = G.mulVec (l y)) ∧
                  (∀ j, ∀ y ∈ W, Q j y ∈ W ∧
                    ∀ i, l (Q j y) i = if wt i = j then l y i else 0))) ∧
            g = c * s ∧
            (∀ (M : E) (n r a : ℕ), M ≠ 0 →
              s = ((q : E)-1) * (q : E) ^ ((n : ℤ) + r - a - 1) * M →
              g = c * ((q : E)-1) * (q : E) ^ ((n : ℤ) + r - a - 1) * M ∧ g ≠ 0)) ∧
        (∀ m b : ℕ → ℕ, Filter.Tendsto m Filter.atTop Filter.atTop →
          (∀ j, 158 ^ m j * t ≤ b j) →
          Filter.Tendsto (fun j => (b j : ℝ) / 158 ^ m j) Filter.atTop (nhds 0) →
          t = 0 ∧ s = 0)) := by
  classical
  intro p q t _ _ hq E T deg F _ tr s
  constructor
  · intro m σ top _ _ d I J Z A wt sign G hG c g
    refine ⟨ppRank E m t top wt G, ?_⟩
    have ht (x : I) (i : T) : tr (wt (x,i)) = (-1 : E)^x.card * tr (deg i) := by
      simp only [wt, tr, neg_one_pow_eq_ite, Int.even_iff, Nat.even_iff]
      split_ifs <;> first | omega | ring
    have hs : (∏ v ∈ PlaneCycles.cycles σ, ((q:E)^v.card - 1)) = c := by
      have hh := congrArg (fun u : Multiset ℕ => (u.map (fun n => (q:E)^n - 1)).prod) (ppType m σ)
      simpa only [Multiset.map_map, Function.comp_def, Multiset.map_add, Multiset.map_replicate,
        pow_one, Multiset.prod_add, Multiset.prod_replicate, mul_comm, c] using! hh
    have he : g = c * s := by
      have hsum := ppFactors σ (q:E) (ppSign σ ppType)
      rw [hs] at hsum
      change (∑ i : I × T, tr (wt i) * G i i) = c * s
      rw [Fintype.sum_prod_type, ← hsum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      unfold s
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ht, hG, Matrix.of_apply]
      by_cases hx : x = x.image σ
      · simp only [ite_eq_left hx, sign]
        ring
      · simp only [ite_eq_right hx, mul_zero, zero_mul]
    refine ⟨he, ?_⟩
    intro M n r a hM haux
    have hq' : (q:E) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hq1 : (q:E)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show q ≠ 1 by omega))
    have hc : c ≠ 0 := by
      rw [← hs]
      refine Finset.prod_ne_zero_iff.mpr fun v hv => sub_ne_zero.mpr ?_
      exact_mod_cast (show q ^ v.card ≠ 1 from ne_of_gt (one_lt_pow₀ hq (PlaneCycles.cycle_pos hv).ne'))
    rw [he, haux]
    exact ⟨by ring, mul_ne_zero hc (mul_ne_zero (mul_ne_zero hq1 (zpow_ne_zero _ hq')) hM)⟩
  intro m b _ hle hlim
  have ht : (t : ℝ) ≤ 0 := by
    apply ge_of_tendsto hlim
    apply Filter.Eventually.of_forall
    intro j
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 158 ^ m j)).mpr
    rw [mul_comm]
    exact_mod_cast hle j
  have hz : t = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast ht)
  refine ⟨hz, ?_⟩
  have hempty : IsEmpty T := by unfold T; rw [hz]; infer_instance
  exact Finset.sum_of_isEmpty _
