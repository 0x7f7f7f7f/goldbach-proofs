import Mathlib

open Finset Module
noncomputable section
namespace Orbit118
variable {I T F : Type} [Fintype I] [DecidableEq I] [Field F]
     {E : T → Type} [∀ t, AddCommGroup (E t)] [∀ t, Module F (E t)]

def V (F : Type) [Field F] {E : T → Type} [∀ t, AddCommGroup (E t)] [∀ t, Module F (E t)]
    (b : ∀ t, I → E t) (t : T) (A : Finset I) :=
  Submodule.span F ((b t) '' (A : Set I))

variable (b : ∀ t, I → E t)
instance vf (t : T) (A : Finset I) : FiniteDimensional F (V F b t A) :=
  FiniteDimensional.span_of_finite F (A.finite_toSet.image _)

lemma join (t : T) (A B : Finset I) : V F b t (A ∪ B) = V F b t A ⊔ V F b t B := by
  simp [V, Set.image_union, Submodule.span_union]

lemma mono (t : T) {A B : Finset I} (h : A ⊆ B) : V F b t A ≤ V F b t B :=
  Submodule.span_mono (Set.image_mono h)


lemma modular (a : T → ℝ) (ha : ∀ t, 0 < a t)
    (s : Finset I → ℝ) (sm : ∀ A B, s (A ∪ B) + s (A ∩ B) = s A + s B)
    (hs : ∀ A, Summable (fun t => a t * (finrank F (V F b t A) : ℝ)))
    (p : Finset I → ℝ) (hp : ∀ A, p A = ∑' t, a t * (finrank F (V F b t A) : ℝ))
    (hl : ∀ A, s A ≤ p A) (A B : Finset I) (hA : p A = s A) (hB : p B = s B) :
    p (A ∪ B) = s (A ∪ B) ∧ p (A ∩ B) = s (A ∩ B) ∧
    ∀ t, V F b t (A ∩ B) = V F b t A ⊓ V F b t B ∧
      finrank F (V F b t (A ∪ B)) + finrank F (V F b t (A ∩ B)) =
      finrank F (V F b t A) + finrank F (V F b t B) := by
  let g (A : Finset I) (t : T) := a t * (finrank F (V F b t A) : ℝ)
  have l (t) : V F b t (A ∩ B) ≤ V F b t A ⊓ V F b t B :=
    le_inf (mono b t inter_subset_left) (mono b t inter_subset_right)
  have hdim (t) := Submodule.finrank_sup_add_finrank_inf_eq (V F b t A) (V F b t B)
  have lt (t) : g (A ∪ B) t + g (A ∩ B) t ≤ g A t + g B t := by
    simp only [g, ← mul_add, ← Nat.cast_add]
    rw [Orbit118.join b t]
    rw [← hdim]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (add_le_add le_rfl (Submodule.finrank_mono (l t)))) (ha t).le
  have hR (D L : Finset I) : ∑' t, (g D t + g L t) = p D + p L := by
    rw [hp,hp]; exact (hs D).tsum_add (hs L)
  have h := ((hs (A ∪ B)).add (hs (A ∩ B))).tsum_le_tsum lt ((hs A).add (hs B))
  change ∑' t, (g (A ∪ B) t + g (A ∩ B) t) ≤ ∑' t, (g A t + g B t) at h
  rw [hR, hR] at h
  have e1 := hl (A ∪ B)
  have e2 := hl (A ∩ B)
  have e3 := sm A B
  refine ⟨by linarith,by linarith,fun t => ?_⟩
  have e4 := lt t
  have e5 : g (A ∪ B) t + g (A ∩ B) t = g A t + g B t := by
    by_contra he
    have hh : ∑' i, (g (A ∪ B) i + g (A ∩ B) i) < ∑' i, (g A i + g B i) :=
      ((hs (A ∪ B)).add (hs (A ∩ B))).tsum_lt_tsum (fun i => lt i)
        (lt_of_le_of_ne e4 he) ((hs A).add (hs B))
    rw [hR,hR] at hh
    linarith
  simp only [g, ← mul_add, ← Nat.cast_add] at e5
  have hh := Nat.cast_injective (R := ℝ) (mul_left_cancel₀ (ha t).ne' e5)
  refine ⟨Submodule.eq_of_le_of_finrank_le (l t) ?_, hh⟩
  rw [join, ← hdim] at hh
  exact (Nat.add_left_cancel hh).symm.le

lemma bulk {P : Finset I → Prop} (he : P ∅) (hu : ∀ A B, P A → P B → P (A ∪ B))
    {α : Type} (S : Finset α) (f : α → Finset I) (hf : ∀ x ∈ S, P (f x)) :
    P (S.biUnion f) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert x S hx ih =>
    rw [biUnion_insert]
    exact hu _ _ (hf x (mem_insert_self ..)) (ih fun i hi => hf i (mem_insert_of_mem hi))


lemma least (P : Finset I → Prop) (h : P univ)
    (hi : ∀ A B, P A → P B → P (A ∩ B)) (i : I) :
    ∃ S : Finset I, i ∈ S ∧ P S ∧ ∀ A, P A → i ∈ A → S ⊆ A := by
  classical
  let U := univ.filter (fun A : Finset I => P A ∧ i ∈ A)
  obtain ⟨S,hS,hm⟩ := exists_min_image U Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,h,mem_univ i⟩⟩
  obtain ⟨hp,hs⟩ := (mem_filter.mp hS).2
  refine ⟨S,hs,hp,fun A hA ha => ?_⟩
  have hi' := hm (S ∩ A) (mem_filter.mpr ⟨mem_univ _,hi S A hp hA,mem_inter.mpr ⟨hs,ha⟩⟩)
  have eq := eq_of_subset_of_card_le inter_subset_left hi'
  exact inter_eq_left.mp eq

def cover (D : Finset I) (J : Finset (Finset I)) := D ∪ J.biUnion id

lemma comb {P : Finset I → Prop} (he : P ∅) (hu : ∀ A B, P A → P B → P (A ∪ B))
    (J : Finset (Finset I)) (D : Finset I) (hd : P D)
    (hj : ∀ A ∈ J, P A)
    (hs : ∀ A ∈ J, ∀ A' ∈ J, A ≠ A' → A ∩ A' ⊆ D) :
    (∀ S ⊆ J, P (cover D S)) ∧
    (∀ A ∈ J, ∀ S ⊆ J, A ∉ S → (D ∪ A) ∩ cover D S = D) := by
  refine ⟨fun S hS => hu _ _ hd (bulk he hu S id (fun i hi => hj _ (hS hi))),?_⟩
  intro A ha S hS hn
  ext i
  refine ⟨fun h => ?_, fun h => mem_inter.mpr ⟨mem_union_left _ h, mem_union_left _ h⟩⟩
  obtain ⟨h1,h2⟩ := mem_inter.mp h
  rcases mem_union.mp h1 with h|h
  · exact h
  rcases mem_union.mp h2 with h'|h'
  · exact h'
  obtain ⟨B,hb,hb'⟩ := mem_biUnion.mp h'
  exact hs A ha B (hS hb) (by rintro rfl; contradiction) (mem_inter.mpr ⟨h,hb'⟩)

lemma decomp {R : Type} [AddCommGroup R]
    (p : Finset I → R) (J : Finset (Finset I)) (D : Finset I)
    (hs : ∀ A ∈ J, ∀ S ⊆ J, A ∉ S →
      p ((D ∪ A) ∪ cover D S) + p D = p (D ∪ A) + p (cover D S)) :
    p (cover D J) - p D = ∑ A ∈ J, (p (D ∪ A) - p D) := by
  suffices ∀ S ⊆ J, p (cover D S) - p D = ∑ A ∈ S, (p (D ∪ A) - p D) from this J Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => simp [cover]
  | @insert A S hn ih =>
    intro h
    obtain ⟨ha,hS⟩ := insert_subset_iff.mp h
    have eq : cover D (insert A S) = (D ∪ A) ∪ cover D S := by
      simp only [cover,biUnion_insert,id_eq]; ext; simp;tauto
    rw [eq,sum_insert hn, ← ih hS]
    have ee := hs A ha S hS hn
    exact sub_eq_iff_eq_add.mpr (by rw [eq_sub_iff_add_eq.mpr ee]; abel)


lemma natdecomp (p : Finset I → ℕ) (J : Finset (Finset I)) (D : Finset I)
    (hm : ∀ A B, A ⊆ B → p A ≤ p B)
    (hs : ∀ A ∈ J, ∀ S ⊆ J, A ∉ S →
      p ((D ∪ A) ∪ cover D S) + p D = p (D ∪ A) + p (cover D S)) :
    p (cover D J) - p D = ∑ A ∈ J, (p (D ∪ A) - p D) := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sub (hm D (cover D J) subset_union_left), Nat.cast_sum]
  have sub (A : Finset I) := Nat.cast_sub (R := ℤ) (hm D (D ∪ A) subset_union_left)
  simp_rw [sub]
  apply decomp (fun A => (p A : ℤ)) J D
  intro A ha S hS hn
  exact_mod_cast hs A ha S hS hn

variable {G : Type} [Group G] [MulAction G I]

def mv (g : G) (A : Finset I) := A.image fun i => g • i

lemma minblocks (P : Finset I → Prop) (h : P univ)
    (hi : ∀ A B, P A → P B → P (A ∩ B))
    (hp : ∀ (g : G) A, P A → P (mv g A))
    (o : I) (O : Finset I) (ho : ∀ i, i ∈ O ↔ ∃ g : G, g • o = i) :
    ∃ B : I → Finset I,
    (∀ i, i ∈ B i ∧ P (B i) ∧ ∀ A, P A → i ∈ A → B i ⊆ A) ∧
    (∀ i (g : G), B (g • i) = mv g (B i)) ∧
    ∀ i ∈ O, ∀ j ∈ O, (B i).card = (B j).card ∧ (j ∈ B i → B j = B i) := by
  choose B hb using least P h hi
  have he (i : I) (g : G) : B (g • i) = mv g (B i) := by
    have le : B (g • i) ⊆ mv g (B i) := (hb _).2.2 _ (hp g _ (hb i).2.1)
      (mem_image_of_mem _ (hb i).1)
    have ge := (hb i).2.2 _ (hp g⁻¹ _ (hb (g • i)).2.1)
      (mem_image.mpr ⟨_,(hb (g • i)).1,inv_smul_smul g i⟩)
    refine Subset.antisymm le ?_
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    obtain ⟨l,hl,he⟩ := mem_image.mp (ge hk)
    rw [← he, smul_inv_smul]
    exact hl
  have cc (i : I) (hh : i ∈ O) : (B i).card = (B o).card := by
    obtain ⟨g,rfl⟩ := (ho _).mp hh
    rw [he]
    exact card_image_of_injective _ (MulAction.injective g)
  refine ⟨B,hb,he,?_⟩
  intro i h1 j h2
  have e := (cc i h1).trans (cc j h2).symm
  exact ⟨e,fun hji => eq_of_subset_of_card_le ((hb j).2.2 _ (hb i).2.1 hji) e.le⟩

def overlap (J : Finset (Finset I)) :=
  J.biUnion (fun A => (J.erase A).biUnion (fun A' => A ∩ A'))

lemma inters (J : Finset (Finset I)) {i : I} :
    i ∈ overlap J ↔ ∃ A ∈ J, ∃ B ∈ J, A ≠ B ∧ i ∈ A ∧ i ∈ B := by
  simp only [overlap,mem_biUnion,mem_erase,mem_inter]
  grind

lemma stab (J : Finset (Finset I)) (hst : ∀ g : G, ∀ A ∈ J, mv g A ∈ J)
    (g : G) : mv g (overlap J) = overlap J := by
  have step (g : G) (i : I) (h : i ∈ overlap J) : g • i ∈ overlap J := by
    obtain ⟨A,hA,B,hB,ne,hi,hj⟩ := (inters J).mp h
    have inj : Function.Injective (mv (I := I) g) := Finset.image_injective (MulAction.injective g)
    exact (inters J).mpr ⟨_,hst g _ hA,_,hst g _ hB,mt (@inj A B) ne,
      mem_image_of_mem _ hi, mem_image_of_mem _ hj⟩
  ext i
  refine ⟨fun h => ?_,fun h => mem_image.mpr ⟨_,step g⁻¹ i h,smul_inv_smul _ _⟩⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact step g i hi


end Orbit118
open Orbit118

set_option maxHeartbeats 1400000 in

theorem Conjectures.EdgePublic.HcTightSetsAndOrbitBlocks : (by
  classical
  exact (∀ (I G T F : Type) [Fintype I] [DecidableEq I] [Group G] [MulAction G I] [Field F]
      (E : T → Type) [∀ t, AddCommGroup (E t)] [∀ t, Module F (E t)]
      (b : ∀ t, I → E t) (a : T → ℝ) (v w : I → ℝ) (c : ℝ)
      (H : (I → ℝ) → ℝ),
    let V := fun t (A : Finset I) => Submodule.span F ((b t) '' (A : Set I))
    let ρ := fun t A => Module.finrank F (V t A)
    let r := fun A => ∑' t, a t * (ρ t A : ℝ)
    let L := fun x : I → ℝ => ∑ i, w i * x i
    let Tgt := fun A : Finset I => c * ∑ i ∈ A, w i * v i
    let tight := fun A => r A = Tgt A
    let move := fun (g : G) (A : Finset I) => A.image (fun i => g • i)
    0 < c → (∀ i, 0 < v i ∧ 0 < w i) → (∀ t, 0 < a t) →
    (∀ A, Summable (fun t => a t * (ρ t A : ℝ))) →
    (∀ g : G, ∀ i, w (g • i) * v (g • i) = w i * v i) →
    (∀ g t A, ρ t (move g A) = ρ t A) →
    (∀ x : I → ℝ, (∀ i, 0 ≤ x i) → c * L x ≤ H x) →
    H v = c * L v → (∀ d : ℝ, 0 < d → H (fun i => d*v i) = d * H v) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ A : Finset I, ∀ ε : ℝ, 0 < ε → ε < δ →
      H (fun i => if i ∈ A then (1+ε)*v i else v i) - H v = ε * r A) →
    (∀ A, Tgt A ≤ r A) ∧ tight ∅ ∧ tight Finset.univ ∧
    (∀ A B, tight A → tight B → tight (A ∪ B) ∧ tight (A ∩ B)) ∧
    (∀ o : I, ∀ O : Finset I, (∀ i, i ∈ O ↔ ∃ g : G, g • o = i) →
      ∃ B : I → Finset I,
      let J := O.image B
      let D := J.biUnion (fun A => (J.erase A).biUnion (fun A' => A ∩ A'))
      let U := D ∪ J.biUnion id
      (∀ i ∈ O, i ∈ B i ∧ tight (B i) ∧ (∀ A, tight A → i ∈ A → B i ⊆ A)) ∧
      (∀ i ∈ O, ∀ g : G, B (g • i) = move g (B i)) ∧
      (∀ i ∈ O, ∀ j ∈ O, (B i).card = (B j).card ∧ (j ∈ B i → B j = B i)) ∧
      tight D ∧ (∀ g, move g D = D) ∧ Disjoint D O ∧
      (∀ A ∈ J, tight (D ∪ A)) ∧
      (∀ A ∈ J, ∀ A' ∈ J, A ≠ A' → Disjoint (A \ D) (A' \ D)) ∧
      (r U - r D = ∑ A ∈ J, (r (D ∪ A) - r D)) ∧
      (∀ t, ρ t U - ρ t D = ∑ A ∈ J, (ρ t (D ∪ A) - ρ t D)) ∧
      (∀ t, ∀ x : Finset I → E t, (∀ A ∈ J, x A ∈ V t (D ∪ A)) →
        (∑ A ∈ J, x A) ∈ V t D → ∀ A ∈ J, x A ∈ V t D) ∧
      (0 < Tgt O ∧ Tgt O ≤ r (D ∪ O) - r D) ∧
      (∃ t, ∀ i ∈ O, b t i ∉ V t D)))) := by
  classical
  intro I G T F _ _ _ _ _ E _ _ b a v w c H V ρ r L Tgt tight move
  intro hc hv ha hs hwt hact hl heq hh hd
  obtain ⟨δ,hδ,hd⟩ := hd
  let ε := δ / 2
  have hp : 0 < ε := by dsimp [ε]; positivity
  have h0 (A) := hd A ε hp (by dsimp [ε]; linarith)
  have lower (A) : Tgt A ≤ r A := by
    let y := fun i => if i ∈ A then (1+ε)*v i else v i
    have hy (i) : 0 ≤ y i := by
      dsimp [y]
      have := (hv i).1
      split <;> positivity
    have val : L y - L v = ε * ∑ i ∈ A, w i * v i := by
      dsimp [L]
      rw [← sum_sub_distrib, Finset.mul_sum]
      rw [← show univ.filter (fun i => i ∈ A) = A by ext; simp, sum_filter]
      apply sum_congr rfl
      intro i _
      dsimp [y]
      split <;> ring
    have e : H y - H v = ε * r A := h0 A
    apply le_of_mul_le_mul_left _ hp
    change ε * (c * ∑ i ∈ A, w i * v i) ≤ _
    rw [mul_left_comm, ← val, ← e, heq, mul_sub]
    exact sub_le_sub (hl y hy) le_rfl
  have emptyT : tight ∅ := by
    have ee := h0 ∅
    simp only [notMem_empty,if_false,sub_self] at ee
    exact (mul_left_cancel₀ hp.ne' (show ε * r ∅ = ε * Tgt ∅ by simp [Tgt,←ee]))
  have full : tight univ := by
    have ee := h0 univ
    simp only [mem_univ, if_true, hh _ (by positivity : 0 < 1+ε), heq] at ee
    change r univ = c * L v
    apply mul_left_cancel₀ hp.ne'
    rw [← ee]
    ring
  have add (A B) : Tgt (A ∪ B) + Tgt (A ∩ B) = Tgt A + Tgt B := by
    dsimp [Tgt]
    rw [← mul_add, sum_union_inter, mul_add]
  have cl := Orbit118.modular (F := F) b a ha Tgt add hs r (fun _ => rfl) lower
  have cu (A B) (hA : tight A) (hB : tight B) : tight (A ∪ B) := (cl A B hA hB).1
  have ci (A B) (hA : tight A) (hB : tight B) : tight (A ∩ B) := (cl A B hA hB).2.1
  have cm (g : G) A (hA : tight A) : tight (mv g A) := by
    change r (move g A) = Tgt (move g A)
    have h1 : r (move g A) = r A := tsum_congr fun t => by rw [hact]
    rw [h1,show r A = Tgt A from hA]
    dsimp [Tgt, move]
    rw [sum_image (MulAction.injective g).injOn]
    simp only [hwt]
  refine ⟨lower,emptyT,full,fun A B hA hB => ⟨cu A B hA hB,ci A B hA hB⟩,?_⟩
  intro o O ho
  obtain ⟨B,hB,hg,card⟩ := minblocks tight full ci cm o O ho
  let J := O.image B
  let D := overlap J
  have jt (A) (h : A ∈ J) : tight A := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (hB i).2.1
  have dt : tight D := by
    refine bulk emptyT cu J _ (fun A hA => ?_)
    exact bulk emptyT cu (J.erase A) _ fun A' hA' => ci _ _ (jt A hA) (jt A' (mem_of_mem_erase hA'))
  have sd (g : G) : move g D = D := by
    apply stab J _ g
    intro u A hA
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
    rw [←hg]
    apply mem_image_of_mem
    obtain ⟨z,rfl⟩ := (ho i).mp hi
    exact (ho _).mpr ⟨u*z,mul_smul _ _ _⟩
  have dis : Disjoint D O := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨A,hA,B',hB',ne,h1,h2⟩ := (inters J).mp hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hA
    obtain ⟨l,hl',rfl⟩ := mem_image.mp hB'
    exact ne (((card j hj i hi').2 h1).symm.trans ((card l hl' i hi').2 h2))
  have ss (A) (hA : A ∈ J) (C) (hC : C ∈ J) (ne : A ≠ C) : A ∩ C ⊆ D := by
    intro i hi
    exact (inters J).mpr ⟨A,hA,C,hC,ne,mem_inter.mp hi⟩
  obtain ⟨ct,cd⟩ := comb emptyT cu J D dt jt ss
  have da (A) (hA : A ∈ J) : tight (D ∪ A) := cu _ _ dt (jt _ hA)
  haveI (t) (A) : FiniteDimensional F (V t A) := Orbit118.vf b t A
  refine ⟨B, fun i _ => hB i,fun i _ => hg i, card,dt,sd,dis,da,?_,?_,?_,?_,?_⟩
  · intro A hA C hC ne
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (ss A hA C hC ne (mem_inter.mpr
      ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1⟩))
  · apply decomp r J D
    intro A hA S hS hn
    have eq := add (D ∪ A) (cover D S)
    rw [cd A hA S hS hn] at eq
    rw [show r ((D ∪ A) ∪ cover D S) = _ from
      (show r ((D ∪ A) ∪ cover D S) = Tgt _ from cu _ _ (da A hA) (ct S hS)),
      show r D = Tgt D from dt,show r (D ∪ A) = _ from (show r (D ∪ A) = Tgt _ from da A hA),
      show r (cover D S) = Tgt _ from ct S hS]
    exact eq
  · intro t
    apply natdecomp (ρ t) J D (fun A C h => Submodule.finrank_mono (Orbit118.mono b t h))
    intro A hA S hS hn
    have eq := ((cl _ _ (da A hA) (ct S hS)).2.2 t).2
    rw [cd A hA S hS hn] at eq
    exact eq

  · intro t x hx hsum A hA
    let S := J.erase A
    have hS : S ⊆ J := erase_subset _ _
    have hn : A ∉ S := notMem_erase _ _
    have hi : V t D = V t (D ∪ A) ⊓ V t (cover D S) := by
      have eq := ((cl _ _ (da A hA) (ct S hS)).2.2 t).1
      rw [cd A hA S hS hn] at eq
      exact eq
    have he : ∑ C ∈ S, x C ∈ V t (cover D S) := by
      apply Submodule.sum_mem
      intro C hC
      refine Orbit118.mono b t (F := F) (show D ∪ C ⊆ cover D S from ?_) (hx C (hS hC))
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact mem_union_left _ hi
      · exact mem_union_right _ (mem_biUnion.mpr ⟨C,hC,hi⟩)
    have htot : ∑ C ∈ J, x C ∈ V t (cover D S) :=
      Orbit118.mono b t (F := F) (show D ⊆ cover D S from subset_union_left) hsum
    have e := (V t (cover D S)).sub_mem htot he
    rw [← sum_erase_add J x hA] at e
    change (∑ C ∈ S, x C) + x A - (∑ C ∈ S, x C) ∈ V t (cover D S) at e
    rw [add_sub_cancel_left] at e
    change x A ∈ V t D
    rw [hi]
    exact ⟨hx A hA,e⟩
  · have ho' : O.Nonempty := ⟨o,(ho o).mpr ⟨1,one_smul _ _⟩⟩
    have po : 0 < Tgt O := mul_pos hc (sum_pos (fun i _ => mul_pos (hv i).2 (hv i).1) ho')
    have eq : Tgt O ≤ r (D ∪ O) - r D := by
      have hl' := lower (D ∪ O)
      have ee : Tgt (D ∪ O) = Tgt D + Tgt O := by
        dsimp only [Tgt]
        rw [sum_union dis, mul_add]
      rw [ee, ← show r D = Tgt D from dt] at hl'
      exact le_sub_iff_add_le.mpr (by rwa [add_comm])
    refine ⟨⟨po,eq⟩,?_⟩
    by_contra h
    push Not at h
    have same (t : T) : ρ t (D ∪ O) = ρ t D := by
      obtain ⟨i,hi,hi'⟩ := h t
      have ins : V t (insert i D) = V t D := by
        apply le_antisymm _ (Orbit118.mono b t (subset_insert _ _))
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j,hj,rfl⟩
        rcases mem_insert.mp hj with rfl|hj
        · exact hi'
        · exact Submodule.subset_span ⟨j,hj,rfl⟩
      have all (j) (hj : j ∈ O) : b t j ∈ V t D := by
        obtain ⟨g,hg⟩ : ∃ g : G, g • i = j := by
          obtain ⟨g,he⟩ := (ho _).mp hi
          obtain ⟨k,hk⟩ := (ho _).mp hj
          exact ⟨k*g⁻¹,by rw [←he,mul_smul,inv_smul_smul,hk]⟩
        have he : move g (insert i D) = insert j D := by
          change (insert i D).image (fun k => g • k) = _
          rw [image_insert,hg, show D.image (fun k => g • k) = D from sd g]
        have he' : ρ t (insert j D) = ρ t D := by
          rw [←he,hact]
          change finrank F (V t (insert i D)) = _
          rw [ins]
        have hsub : V t D ≤ V t (insert j D) := Orbit118.mono b t (subset_insert _ _)
        rw [Submodule.eq_of_le_of_finrank_le hsub (le_of_eq he')]
        exact Submodule.subset_span ⟨j,mem_insert_self _ _,rfl⟩
      have ee : V t (D ∪ O) = V t D := by
        apply le_antisymm _ (Orbit118.mono b t subset_union_left)
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j,hj,rfl⟩
        rcases mem_union.mp hj with hj|hj
        · exact Submodule.subset_span ⟨j,hj,rfl⟩
        · exact all j hj
      change finrank F (V t (D ∪ O)) = _
      rw [ee]
    have er : r (D ∪ O) = r D := tsum_congr fun t => by rw [same]
    rw [er, sub_self] at eq
    exact po.not_ge eq

end
