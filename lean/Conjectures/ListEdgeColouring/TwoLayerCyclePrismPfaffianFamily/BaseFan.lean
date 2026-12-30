import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Defs

noncomputable section
open Finset StarterTwoLayer StarterResearch
open scoped Classical
namespace Prism

/- Sebastian Sonntag's two-layer prism. The counting argument uses the ordered
   pairs in CrossingSign and the diagonal edges of StarterFixedCrossSign by dts0,
   with the crossing convention of chan1h. -/
private def ordered (n : ℕ) := (univ : Finset (Fin n)).sigma Iio

private lemma ordered_card (n : ℕ) : (ordered n).card = n.choose 2 := by
  rw [ordered, card_sigma, Nat.choose_two_right]
  simp only [Fin.card_Iio]
  rw [← Finset.sum_range_id, Finset.sum_range]

private lemma ordered_sign {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (-1 : ℤ) ^ ((ordered n).filter fun t => σ t.2 < σ t.1).card =
      (-1 : ℤ) ^ n.choose 2 * (Equiv.Perm.sign σ : ℤ) := by
  rw [← ordered_card, ← prod_const, ← prod_const, Equiv.Perm.sign_eq_prod_prod_Iio]
  simp only [ordered, prod_sigma', Units.coe_prod, apply_ite, Units.val_one, Units.val_neg]
  rw [prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  split <;> norm_num

variable {p : ℕ} [Fact p.Prime]

private def rankP (v : Vert p) := v.1.toNat * p + v.2.val

private def slant (σ : Perm p) (i : Index p) : Edge p :=
  crossEdge (z i) (diff σ i + 0)

private lemma slant_eq (σ : Perm p) (i : Index p) :
    en p (slant σ i) = s((false,z i),(true,z (σ i))) := by
  simp [en, slant, crossEdge, diff]

private lemma slant_mem (σ : Perm p) (i : Index p) : slant σ i ∈ fan σ 0 :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩))


private lemma rank_ord (a : V2 p) : rankP (ord p a) = a.val := by
  have val (x : Fin p) : (ZMod.finEquiv p x).val = x.val := by
    cases p with
    | zero => exact Fin.elim0 x
    | succ => rfl
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective a
  cases x with
  | inl x => simp [rankP, ord, val]
  | inr x =>
    change rankP (finToLayers p (finSumFinEquiv (Sum.inr x))) = _
    rw [finSumFinEquiv_apply_right, finToLayers_right]
    simp [rankP, val, Nat.add_comm]

private lemma zvalP (i : Index p) : (z i).val = i.val + 2 := by
  rw [z, ZMod.val_natCast, Nat.mod_eq_of_lt]
  have := i.isLt
  omega

private lemma slant_inj (σ : Perm p) : Function.Injective (slant σ) := by
  intro i j h
  have e := congrArg (en p) h
  rw [slant_eq, slant_eq] at e
  rcases Sym2.eq_iff.mp e with h|h
  · have eq := congrArg (fun v : Vert p => v.2.val) h.1
    simp only [zvalP] at eq
    exact Fin.ext (Nat.add_right_cancel eq)
  · exact (Bool.false_ne_true (congrArg Prod.fst h.1)).elim

private lemma spanP (hp : 3 ≤ p) {σ : Perm p} {e : Edge p} (he : e ∈ fan σ 0)
    {a c : V2 p} (hac : a.val + 1 < c.val)
    (h : en p e = s(ord p a, ord p c)) :
    ∃ i : Index p, e = slant σ i ∧ a.val = i.val + 2 ∧ c.val = p + ((σ i).val + 2) := by
  have ends {u v : Vert p} (h' : en p e = s(u,v)) :
      (rankP u = a.val ∧ rankP v = c.val) ∨ (rankP u = c.val ∧ rankP v = a.val) := by
    have heq := Sym2.eq_iff.mp (h'.symm.trans h)
    rw [← rank_ord a, ← rank_ord c]
    exact heq.imp (fun h => ⟨congrArg rankP h.1,congrArg rankP h.2⟩)
      (fun h => ⟨congrArg rankP h.1,congrArg rankP h.2⟩)
  have no (b : Bool) (hr : e = rim b 0) : False := by
    have h' := ends (u := (b,0)) (v := (b,0+1)) (by rw [hr]; rfl)
    have h1 : (1:ZMod p).val = 1 := ZMod.val_one'' (by omega)
    simp only [rankP, zero_add, ZMod.val_zero, h1] at h'
    omega
  simp only [fan, mem_insert, mem_image, mem_univ, true_and] at he
  rcases he with h|h|⟨i,h⟩
  · exact (no false h).elim
  · exact (no true h).elim
  · change slant σ i = e at h
    have h' := ends ((congrArg (en p) h.symm).trans (slant_eq σ i))
    simp [rankP, zvalP] at h'
    have := i.isLt
    refine ⟨i,h.symm,?_⟩
    omega

private lemma crossingP (σ : Perm p) {i j : Index p} (hij : i < j) (hs : σ i < σ j) :
    LecCross.Cross (en p) (ord p) {slant σ i, slant σ j} := by
  let ix := (finToLayers p).symm
  have iv (v : Vert p) : (ix v).val = rankP v := by
    rw [← rank_ord]
    simp [ord, ix]
  change i.val < j.val at hij
  change (σ i).val < (σ j).val at hs
  have ed (t : Index p) : en p (slant σ t) =
      s(ord p (ix (false,z t)),ord p (ix (true,z (σ t)))) := by
    simp [ord, ix, slant_eq]
  refine ⟨ix (false,z i), ix (false,z j), ix (true,z (σ i)), ix (true,z (σ j)),
    ?_, ?_, ?_, slant σ i, by simp, slant σ j, by simp, ed i, ed j⟩
  all_goals
    rw [Fin.lt_def, iv, iv]
    simp only [rankP, zvalP, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul]
    have := j.isLt
    omega

private lemma pair_inj (σ : Perm p) {i j k l : Index p}
    (hij : i < j) (hkl : k < l)
    (h : ({slant σ i, slant σ j} : Finset _) = {slant σ k, slant σ l}) : i = k ∧ j = l := by
  have hi : slant σ i ∈ ({slant σ k, slant σ l} : Finset _) := h ▸ by simp
  have hj : slant σ j ∈ ({slant σ k, slant σ l} : Finset _) := h ▸ by simp
  simp only [mem_insert, mem_singleton, (slant_inj σ).eq_iff] at hi hj
  rcases hi with h|h <;> rcases hj with g|g
  · exact (hij.ne (h.trans g.symm)).elim
  · exact ⟨h,g⟩
  · subst i j
    exact (lt_asymm hij hkl).elim
  · exact (hij.ne (h.trans g.symm)).elim

private def crossesP {V E : Type} {n : ℕ} (g : E → Sym2 V) (o : Fin n ↪ V) (M : Finset E) :=
  (M.powersetCard 2).filter (LecCross.Cross g o)

private lemma msP {V E : Type} {n : ℕ} (g : E → Sym2 V) (o : Fin n ↪ V) (M : Finset E) :
    LecCross.MS g o M = (-1:ℤ) ^ (crossesP g o M).card := rfl

private lemma countP (hp : 3 ≤ p) (σ : Perm p) :
    ((ordered (p-2)).filter fun t => σ t.2 < σ t.1).card =
      (crossesP (en p) (ord p) (fan σ 0)).card := by
  unfold crossesP
  refine card_bij (fun t _ => {slant σ t.2, slant σ t.1}) ?_ ?_ ?_
  · rintro ⟨j,i⟩ ht
    obtain ⟨ht,hs⟩ := mem_filter.mp ht
    have hij : i < j := mem_Iio.mp (mem_sigma.mp ht).2
    simp only [mem_filter, mem_powersetCard]
    exact ⟨⟨by simp [insert_subset_iff, slant_mem], card_pair ((slant_inj σ).ne hij.ne)⟩,
      crossingP σ hij hs⟩
  · rintro ⟨j,i⟩ ht ⟨l,k⟩ hu he
    have hij : i < j := mem_Iio.mp (mem_sigma.mp (mem_filter.mp ht).1).2
    have hkl : k < l := mem_Iio.mp (mem_sigma.mp (mem_filter.mp hu).1).2
    obtain ⟨rfl,rfl⟩ := pair_inj σ hij hkl he
    rfl
  · intro P hP
    simp only [mem_filter, mem_powersetCard] at hP
    obtain ⟨⟨hsub,hcard⟩,a,b,c,d,hab,hbc,hcd,e,he,f,hf,hE,hF⟩ := hP
    obtain ⟨i,rfl,ha,hc⟩ := spanP hp (hsub he) (by omega) hE
    obtain ⟨j,rfl,hb,hd⟩ := spanP hp (hsub hf) (by omega) hF
    have hij : i < j := by change i.val < j.val; omega
    have hs : σ i < σ j := by change (σ i).val < (σ j).val; omega
    refine ⟨⟨j,i⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _, mem_Iio.mpr hij⟩,hs⟩, ?_⟩
    apply eq_of_subset_of_card_le
    · exact insert_subset he (singleton_subset_iff.mpr hf)
    · rw [hcard, card_pair ((slant_inj σ).ne hij.ne)]

theorem baseFan (ho : Odd p) (σ : Perm p) : LecCross.MS (en p) (ord p) (fan σ 0) = (-1:ℤ)^((p-2).choose 2) * (Equiv.Perm.sign σ : ℤ) := by
  have hp : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    obtain ⟨m,hm⟩ := ho
    omega
  rw [msP]
  exact (congrArg (fun n : ℕ => (-1 : ℤ)^n) (countP hp σ).symm).trans (ordered_sign σ)
