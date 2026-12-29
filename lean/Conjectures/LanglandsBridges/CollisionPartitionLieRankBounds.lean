import Mathlib

/- Contract each block against a dual row, and tensor these contractions
   over the blocks. Distinct partitions are then separated by the read map.
   Counting the partition fibres by their reordering groups gives the
   factorial bound. In codimension n-1 only one block can remain. -/

namespace CollisionRank
open Finset
variable {k : Type} [Field k]

lemma by_coordinates {I M : Type} [DecidableEq I] [AddCommGroup M] [Module k M]
    (u : I → M) (e : I → M →ₗ[k] k) (he : ∀ i j, e i (u j) = if i = j then 1 else 0) :
    LinearIndependent k u := by
  rw [linearIndependent_iff']
  intro s g h i hi
  have hh := congrArg (e i) h
  simpa [map_sum,he,smul_eq_mul,hi] using hh

lemma tensor_dual {B : Type} [DecidableEq B] [Fintype B] {W A : B → Type}
    [∀ b, Fintype (W b)] [∀ b, DecidableEq (A b)]
    (v : ∀ b, A b → W b → k) (hv : ∀ b, LinearIndependent k (v b)) (a : ∀ b, A b) :
    ∃ c : (∀ b, W b) → k, ∀ y : ∀ b, A b,
      (∑ x : ∀ b, W b, c x * ∏ b : B, v b (y b) (x b)) = if a = y then 1 else 0 := by
  classical
  have dual (b : B) : ∃ u : W b → k, ∀ i, (∑ j, v b i j * u j) = if a b = i then 1 else 0 := by
    let M : Matrix (A b) (W b) k := Matrix.of (v b)
    have h : LinearIndependent k M.row := hv b
    obtain ⟨u,hu⟩ := h.mulVec_surjective (fun i => if a b = i then 1 else 0)
    exact ⟨u,fun i => congrFun hu i⟩
  choose u hu using dual
  refine ⟨fun x => ∏ b, u b (x b),fun y => ?_⟩
  rw [show (∑ x : ∀ b, W b, (∏ b, u b (x b)) * ∏ b, v b (y b) (x b)) =
      ∏ b, ∑ j, v b (y b) j * u b j by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun x _ => by rw [prod_mul_distrib,mul_comm]]
  simp only [hu]
  by_cases ha : a = y
  · subst y
    simp
  obtain ⟨b,hb⟩ := Function.ne_iff.mp ha
  simp only [ha,↓reduceIte]
  exact prod_eq_zero (mem_univ b) (by simp [hb])

lemma slot_coordinates {B X J : Type} [DecidableEq B] [Fintype B]
    [DecidableEq J] {W A : B → Type} [∀ b, Fintype (W b)] [∀ b, DecidableEq (A b)]
    [DecidableEq (J × (∀ b, A b))]
    (v : ∀ b, A b → W b → k) (hv : ∀ b, LinearIndependent k (v b))
    (assemble : (∀ b, W b) → X)
    (u : J × (∀ b, A b) → J → X → k)
    (he : ∀ a j x, u a j (assemble x) = if j = a.1 then ∏ b, v b (a.2 b) (x b) else 0) :
    ∃ E : (J × (∀ b, A b)) → (J → X → k) →ₗ[k] k,
      ∀ i j, E i (u j) = if i = j then 1 else 0 := by
  classical
  choose c hc using tensor_dual v hv
  let proj (j : J) (x : ∀ b, W b) : (J → X → k) →ₗ[k] k :=
    (LinearMap.proj (assemble x) : (X → k) →ₗ[k] k).comp
      (LinearMap.proj j : (J → X → k) →ₗ[k] (X → k))
  refine ⟨fun i => ∑ x, c i.2 x • proj i.1 x,?_⟩
  rintro ⟨i,a⟩ ⟨j,y⟩
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,proj,LinearMap.comp_apply,
    LinearMap.proj_apply,he,smul_eq_mul]
  by_cases h : i = j
  · subst j
    simpa using hc a y
  simp [h]

end CollisionRank

namespace CollisionRank
open Finset
variable {k : Type} [Field k]

lemma disjoint_coordinates {I C T H : Type} [DecidableEq I] {D : I → Type}
    [∀ i, DecidableEq (D i)] [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
    [AddCommGroup H] [Module k H] (u : ∀ i, D i → T)
    (e : ∀ i, D i → T →ₗ[k] k) (he : ∀ i a b, e i a (u i b) = if a = b then 1 else 0)
    (inc : T →ₗ[k] H) (pr : H →ₗ[k] T) (hi : ∀ i a, pr (inc (u i a)) = u i a)
    (read : C →ₗ[k] (I → H)) (x : (Σ i, D i) → C)
    (hx : ∀ (d : Σ i, D i) q, read (x d) q = if q = d.1 then inc (u d.1 d.2) else 0) :
    LinearIndependent k x := by
  classical
  let E (d : Σ i, D i) : C →ₗ[k] k :=
    (e d.1 d.2).comp (pr.comp ((LinearMap.proj d.1 : (I → H) →ₗ[k] H).comp read))
  apply by_coordinates x E
  rintro ⟨i,a⟩ ⟨j,b⟩
  simp only [E,LinearMap.comp_apply,LinearMap.proj_apply,hx]
  by_cases h : i = j
  · subst j
    simp [hi,he]
  · simp [h]

lemma rank_of_lifts {I C : Type} [AddCommGroup C] [Module k C]
    {D U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
    [∀ i, FiniteDimensional k (U i)] [∀ i, Fintype (D i)]
    (j : ∀ i, U i →ₗ[k] C) (y : (d : Σ i, D i) → U d.1)
    (h : LinearIndependent k fun d : Σ i, D i => j d.1 (y d)) (i : I) :
    Fintype.card (D i) ≤ Module.finrank k (U i) := by
  have h' := h.comp (Sigma.mk i) (by intro a b hab; simpa using hab)
  let v : D i → U i := fun d => y ⟨i,d⟩
  have hi : LinearIndependent k ((j i) ∘ v) := h'
  exact (LinearIndependent.of_comp (j i) hi).fintype_card_le_finrank

end CollisionRank

namespace CollisionRank
open Finset
variable {Q : Type} [DecidableEq Q] [Fintype Q] (m len : Q → ℕ) {n : ℕ}

omit [DecidableEq Q] in
lemma slot_card (hs : (∑ q, len q * m q) = n) :
    Fintype.card (Σ h : (Σ q, Fin (m q)), Fin (len h.1)) = n := by
  rw [Fintype.card_sigma,Fintype.sum_sigma]
  simpa [mul_comm] using hs

lemma profile_card (hs : (∑ q, len q * m q) = n)
    (P : Type) [Fintype P]
    (sort : ((Σ h : (Σ q, Fin (m q)), Fin (len h.1)) ≃ Fin n) ≃
      P × (((q : Q) → Equiv.Perm (Fin (m q))) ×
          ((h : Σ q, Fin (m q)) → Equiv.Perm (Fin (len h.1))))) :
    n.factorial = Fintype.card P *
       ((∏ q, (m q).factorial) * (∏ q, (len q).factorial ^ (m q))) := by
  classical
  have hl := slot_card m len hs
  let e : (Σ h : (Σ q, Fin (m q)), Fin (len h.1)) ≃ Fin n :=
    Fintype.equivOfCardEq (hl.trans (Fintype.card_fin n).symm)
  have h := Fintype.card_congr sort
  rw [Fintype.card_equiv e,hl,Fintype.card_prod,Fintype.card_prod,Fintype.card_pi,
    Fintype.card_pi,Fintype.prod_sigma] at h
  simpa only [Fintype.card_perm,Fintype.card_fin,prod_const,card_univ] using h

omit [DecidableEq Q] in
lemma profile_quotient (w : Q → ℕ) (p : ℕ)
    (h : n.factorial = p * ((∏ q, (m q).factorial) * (∏ q, (len q).factorial ^ (m q)))) :
    (n.factorial : ℚ) * (∏ q, (w q : ℚ)^(m q) /
        (((len q).factorial : ℚ)^(m q) * ((m q).factorial : ℚ))) =
      (p : ℚ) * (∏ q, (w q : ℚ)^(m q)) := by
  have h' : (n.factorial : ℚ) = (p : ℚ) *
      ((∏ q, ((m q).factorial : ℚ)) * (∏ q, ((len q).factorial : ℚ) ^ (m q))) := by
    exact_mod_cast h
  rw [prod_div_distrib,prod_mul_distrib,← mul_div_assoc,div_eq_iff (by positivity),h']
  ring

lemma single_block (w : Q → ℕ) (hs : (∑ q, len q * m q) = n) (hc : (∑ q, m q) = 1)
    (l : ℕ → ℕ) (hw : ∀ q, w q = l (len q)) :
    (∏ q, w q ^ m q) = l n := by
  obtain ⟨i,hi⟩ := exists_ne_zero_of_sum_ne_zero (hc ▸ one_ne_zero : (∑ q, m q) ≠ 0)
  have hm : m i = 1 := by
    have := (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hc
    omega
  have h0 (j : Q) (_ : j ∈ univ) (hne : j ≠ i) : m j = 0 := by
    have hle := (sum_le_sum_of_subset (f := m) (subset_univ ({j,i} : Finset Q))).trans_eq hc
    rw [sum_pair hne,hm] at hle
    omega
  rw [sum_eq_single_of_mem i (mem_univ i) (fun j hj he => by rw [h0 j hj he,mul_zero]),hm,mul_one] at hs
  rw [prod_eq_single_of_mem i (mem_univ i) (fun j hj he => by rw [h0 j hj he,pow_zero]),hm,pow_one,hw,hs]

end CollisionRank

namespace CollisionRank
open Finset
lemma count_sigma {M Q : Type} [Fintype M] [DecidableEq Q] [Fintype Q] {n t : ℕ}
    (a : M → Q → ℕ) (len w : Q → ℕ) (P : M → Type) [∀ m, Fintype (P m)]
    (h : ∀ m, n.factorial = Fintype.card (P m) * ((∏ q, (a m q).factorial) *
      (∏ q, (len q).factorial ^ (a m q)))) :
    (t : ℚ) * (∑ m : M,
       (n.factorial : ℚ) * ∏ q : Q, (w q : ℚ)^(a m q) /
          (((len q).factorial : ℚ)^(a m q) * ((a m q).factorial : ℚ))) =
    (Fintype.card (Σ p : Σ m, P m,
       Fin t × ((i : Σ q, Fin (a p.1 q)) → Fin (w i.1))) : ℚ) := by
  classical
  rw [Fintype.card_sigma,Fintype.sum_sigma,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro m _
  rw [profile_quotient (a m) len w _ (h m)]
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_pi,Fintype.prod_sigma,
    prod_const,card_univ,sum_const,smul_eq_mul,Nat.cast_mul,Nat.cast_prod,Nat.cast_pow]
  ring

end CollisionRank

theorem Conjectures.LanglandsBridges.CollisionPartitionLieRankBounds : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (n r b t : ℕ) (l : ℕ → ℕ),
      2 ≤ n → r < n → 2 ≤ b →
      let Q := Fin n
      let len := fun q : Q => q.val+1
      let Profiles := {m : Q → Fin (n+1) //
        (∑ q, len q * (m q).val) = n ∧ (∑ q, (m q).val) = n-r}
      let Blocks := fun m : Profiles => Σ q : Q, Fin (m.val q).val
      let Slots := fun m : Profiles => Σ h : Blocks m, Fin (len h.1)
      let Reorder := fun m : Profiles =>
        ((q : Q) → Equiv.Perm (Fin (m.val q).val)) ×
          ((h : Blocks m) → Equiv.Perm (Fin (len h.1)))
      let Words := fun q : Q => (Fin (len q) → Fin b) → k
      let Data := fun m : Profiles =>
        Fin t × ((h : Blocks m) → Fin (l (len h.1)))
      let T := Fin t → (Fin n → Fin b) → k
      ∀ (P : Profiles → Type) [∀ m, Fintype (P m)]
        (sort : ∀ m, (Slots m ≃ Fin n) ≃ (P m × Reorder m))
        (v : ∀ q : Q, Fin (l (len q)) → Words q),
        (∀ q, LinearIndependent k (v q)) →
        let I := Σ m, P m
        let atom := fun (p : I) (a : Data p.1) =>
          let σ := (sort p.1).symm (p.2, (fun _ => 1, fun _ => 1))
          (fun (j : Fin t) (x : Fin n → Fin b) =>
            if j = a.1 then
              ∏ h : Blocks p.1, v h.1 (a.2 h) (fun i => x (σ ⟨h,i⟩))
            else 0 : T)
        ∀ (H C : Type) [AddCommGroup H] [Module k H]
          [AddCommGroup C] [Module k C] [FiniteDimensional k C]
          (A : I → Type) [∀ p, Ring (A p)] [∀ p, Algebra k (A p)]
          (ρ : ∀ p, A p →ₐ[k] Module.End k H)
          (e : ∀ p, A p)
          (inc : T →ₗ[k] H) (pr : H →ₗ[k] T)
          (U V : I → Type)
          [∀ p, AddCommGroup (U p)] [∀ p, Module k (U p)]
          [∀ p, FiniteDimensional k (U p)]
          [∀ p, AddCommGroup (V p)] [∀ p, Module k (V p)]
          (u : ∀ p, U p ≃ₗ[k] V p)
          (j : ∀ p, U p →ₗ[k] C) (read : C →ₗ[k] (I → H))
          (test : ∀ p, V p →ₗ[k] (I → H))
          (put : ∀ p, (A p →ₗ[k] H) →ₗ[k] V p),
          (∀ p, e p * e p = e p) →
          (∀ p a, pr (inc (atom p a)) = atom p a ∧
            ρ p (e p) (inc (atom p a)) = inc (atom p a)) →
          (∀ p x, read (j p x) = test p (u p x)) →
          (∀ p (f : A p →ₗ[k] H),
            ((∀ x y, f (x*y) = ρ p x (f y)) →
              (∀ x, f (x*e p) = f x) →
              ∀ q, test p (put p f) q = if q = p then f 1 else 0)) →
          (∀ p, LinearIndependent k (atom p)) ∧
          (∃ y : (d : Σ p : I, Data p.1) → U d.1,
            LinearIndependent k (fun d : Σ p : I, Data p.1 => j d.1 (y d)) ∧
            ∀ (d : Σ p : I, Data p.1) q, read (j d.1 (y d)) q =
              if q = d.1 then inc (atom d.1 d.2) else 0) ∧
          (t : ℚ) * (∑ m : Profiles,
            (n.factorial : ℚ) * ∏ q : Q,
              (l (len q) : ℚ)^(m.val q).val /
              ((Nat.factorial (len q) : ℚ)^(m.val q).val *
                (Nat.factorial (m.val q).val : ℚ))) ≤
              (Module.finrank k C : ℚ) ∧
          (r = n-1 → (∃ p : I, True) ∧
            ∀ p, t * l n ≤ Module.finrank k (U p))) := by
  classical
  intro k _ _ n r b t l hn _ _ Q len Profiles Blocks Slots Reorder Words Data T P _ sort v hv I atom
    H C _ _ _ _ _ A _ _ ρ e inc pr U V _ _ _ _ _ u j read test put _ hin hread htest
  have hd (p : I) : ∃ E : Data p.1 → T →ₗ[k] k,
      ∀ a b, E a (atom p b) = if a = b then 1 else 0 := by
    let σ := (sort p.1).symm (p.2, (fun _ => 1, fun _ => 1))
    let W := fun h : Blocks p.1 => Fin (len h.1) → Fin b
    let assemble : (∀ h : Blocks p.1, W h) → Fin n → Fin b :=
      fun x i => x (σ.symm i).1 (σ.symm i).2
    refine CollisionRank.slot_coordinates (B := Blocks p.1) (W := W)
      (A := fun h => Fin (l (len h.1))) (fun h => v h.1) (fun h => hv h.1)
      assemble (atom p) ?_
    intro a j x
    have hx (h : Blocks p.1) (i : Fin (len h.1)) : assemble x (σ ⟨h,i⟩) = x h i :=
      congrArg (fun z : Slots p.1 => x z.1 z.2) (σ.symm_apply_apply ⟨h,i⟩)
    change (if j = a.1 then ∏ h : Blocks p.1, v h.1 (a.2 h) (fun i => assemble x (σ ⟨h,i⟩)) else 0) = _
    simp only [hx]
  choose E hE using hd
  have hatom (p : I) := CollisionRank.by_coordinates (atom p) (E p) (hE p)
  let F (p : I) (a : Data p.1) : A p →ₗ[k] H :=
    (LinearMap.applyₗ (inc (atom p a)) : Module.End k H →ₗ[k] H).comp (ρ p).toLinearMap
  let y : (d : Σ p : I, Data p.1) → U d.1 :=
    fun d => (u d.1).symm (put d.1 (F d.1 d.2))
  have hy (d : Σ p : I, Data p.1) (q : I) :
      read (j d.1 (y d)) q = if q = d.1 then inc (atom d.1 d.2) else 0 := by
    obtain ⟨p,a⟩ := d
    have hf (x : A p) : F p a x = ρ p x (inc (atom p a)) := rfl
    have hf' (x z) : F p a (x*z) = ρ p x (F p a z) := by rw [hf,hf,map_mul]; rfl
    have he (x) : F p a (x*e p) = F p a x := by rw [hf',(show F p a (e p) = _ from (hin p a).2),hf]
    simp only [y,hread,LinearEquiv.apply_symm_apply,htest p _ hf' he,hf,map_one,show ∀ z : H, (1 : Module.End k H) z = z from fun _ => rfl]
  have hli := CollisionRank.disjoint_coordinates (D := fun p : I => Data p.1)
    atom E hE inc pr (fun p a => (hin p a).1) read (fun d => j d.1 (y d)) hy
  refine ⟨hatom,⟨y,hli,hy⟩,?_,?_⟩
  · have hcount := CollisionRank.count_sigma (t := t) (n := n)
      (fun m : Profiles => fun q => (m.val q).val) len (fun q => l (len q)) P
      (fun m => CollisionRank.profile_card (fun q => (m.val q).val) len m.property.1 (P m) (sort m))
    rw [hcount]
    exact_mod_cast hli.fintype_card_le_finrank
  · intro hr
    constructor
    · let last : Q := ⟨n-1,by omega⟩
      let z : Q → Fin (n+1) := fun q => if q = last then ⟨1,by omega⟩ else 0
      have hz (q : Q) : (z q).val = if q = last then 1 else 0 := by unfold z; split <;> rfl
      have hl : len last = n := by change n-1+1 = n; omega
      let m : Profiles := ⟨z,by simp [hz,mul_ite,hl],by simp [hz,hr,show n-(n-1) = 1 by omega]⟩
      have hc : Fintype.card (Slots m) = n :=
        CollisionRank.slot_card (fun q => (m.val q).val) len m.property.1
      let σ : Slots m ≃ Fin n := Fintype.equivOfCardEq (hc.trans (Fintype.card_fin _).symm)
      exact ⟨⟨m,(sort m σ).1⟩,trivial⟩
    · intro p
      have hle := CollisionRank.rank_of_lifts (D := fun p : I => Data p.1) j y hli p
      have hc := p.1.property.2.trans (show n-r = 1 by omega)
      have he := CollisionRank.single_block (fun q => (p.1.val q).val) len
        (fun q => l (len q)) p.1.property.1 hc l (fun _ => rfl)
      simpa only [Data,Blocks,Fintype.card_prod,Fintype.card_pi,Fintype.prod_sigma,Fintype.card_fin,
        Finset.prod_const,Finset.card_univ,he] using hle
