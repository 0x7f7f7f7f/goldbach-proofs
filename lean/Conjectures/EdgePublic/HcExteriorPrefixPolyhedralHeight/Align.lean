import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Defs

noncomputable section
namespace PrefixH
open Finset
variable {F : Type} [Field F] {N d : ℕ}

private lemma neIdx (j : Fin (N+1)) : (univ : Finset (Idx j)).Nonempty := by
  obtain ⟨s,_,h⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := j.val)
    (by simpa using Nat.le_of_lt_succ j.isLt)
  exact ⟨⟨s,h⟩,mem_univ _⟩

private lemma tops (y : Fin N → ℝ) (j : Fin (N+1)) (t : ℝ) :
    topSum y j ≤ t ↔ ∀ I : Idx j, ∑ i ∈ I.val, y i ≤ t := by
  have H := neIdx j
  let f := fun I : Idx j => ∑ i ∈ I.val, y i
  have h := Finset.coe_sup' H f
  change (univ.sup (WithBot.some ∘ f)).unbotD 0 ≤ t ↔ _
  rw [← h, WithBot.unbotD_coe, Finset.sup'_le_iff]
  simp [f]

private lemma pure (v : AddValuation F (WithTop ℝ)) (b : Fin N → ℝ)
    (j : Fin (N+1)) (I : Idx j) :
    normE v b j (Pi.single I 1) = ((∑ i ∈ I.val, b i : ℝ) : WithTop ℝ) := by
  unfold normE
  apply le_antisymm
  · exact (Finset.inf_le (mem_univ I)).trans (by simp)
  · refine Finset.le_inf fun J _ => ?_
    by_cases h : J=I
    · simp [h]
    · simp [Pi.single_eq_of_ne h]

private lemma top_char (v : AddValuation F (WithTop ℝ)) (b y : Fin N → ℝ)
    (j : Fin (N+1)) (t : ℝ) :
    topSum y j ≤ t ↔ ∀ z, normE v b j z ≤ normE v (fun i => b i - y i) j z + (t : WithTop ℝ) := by
  rw [tops]
  constructor
  · intro h z
    obtain ⟨I,hI,e⟩ := exists_mem_eq_inf _ (neIdx j)
      (fun I => v (z I) + ((∑ i ∈ I.val, (b i-y i) : ℝ) : WithTop ℝ))
    unfold normE
    rw [e,add_assoc]
    refine (Finset.inf_le hI).trans (add_le_add_right ?_ _)
    rw [← WithTop.coe_add, WithTop.coe_le_coe, Finset.sum_sub_distrib]
    linarith [h I]
  · intro h I
    have hc := h (Pi.single I 1)
    rw [pure,pure,← WithTop.coe_add,WithTop.coe_le_coe,Finset.sum_sub_distrib] at hc
    linarith

private lemma monomial (v : AddValuation F (WithTop ℝ)) (b a y : Fin N → ℝ)
    (t : Equiv.Perm (Fin N)) (e : Fin N → Fˣ)
    (he : ∀ i, (((a i - b (t i) - y i : ℝ) : WithTop ℝ)) = v (e i : F))
    (f : Fin N → F) :
    normV v b ((Matrix.of (fun i j => if i=t j then (e j:F) else 0)).mulVec f) =
      normV v (fun i => a i-y i) f := by
  classical
  let A : Mat F N := Matrix.of (fun i j => if i=t j then (e j:F) else 0)
  have eq (j : Fin N) :
      v (A.mulVec f (t j)) + (b (t j) : WithTop ℝ) =
        v (f j) + ((a j-y j : ℝ) : WithTop ℝ) := by
    have ha : A.mulVec f (t j) = (e j : F) * f j := by
      simp [A, Matrix.mulVec, dotProduct, ite_mul]
    rw [ha, v.map_mul, ← he, add_comm _ (v _), add_assoc, ← WithTop.coe_add]
    congr 2
    ring
  change normV v b (A.mulVec f) = _
  unfold normV
  apply le_antisymm
  · refine Finset.le_inf fun j _ => ?_
    rw [← eq j]
    exact Finset.inf_le (mem_univ _)
  · refine Finset.le_inf fun i _ => ?_
    obtain ⟨j,rfl⟩ := t.surjective i
    rw [eq j]
    exact Finset.inf_le (mem_univ _)

theorem align
    (ex : ∀ (F : Type) [Field F] (N : ℕ) (j : Fin (N+1)),
 (∀ A B : Mat F N, wedge (A*B) j = wedge A j * wedge B j) ∧
 wedge (1 : Mat F N) j = 1 ∧
 ∀ (v : AddValuation F (WithTop ℝ)) (A : (Mat F N)ˣ) (b d : Fin N → ℝ),
 (∀ f, normV v b ((A : Mat F N).mulVec f) = normV v d f) →
 ∀ z, normE v b j ((wedge (A : Mat F N) j).mulVec z) = normE v d j z)
    (v : AddValuation F (WithTop ℝ)) (a b y : Fin N → ℝ)
    (U V W : (Mat F N)ˣ) (t : Equiv.Perm (Fin N)) (e : Fin N → Fˣ)
    (hu : (U : Mat F N) = (V:Mat F N) *
      Matrix.of (fun i j => if i=t j then (e j:F) else 0) * (W:Mat F N))
    (hv : ∀ f, normV v b ((V:Mat F N).mulVec f) = normV v b f)
    (hw : ∀ f, normV v a ((W:Mat F N).mulVec f) = normV v a f)
    (he : ∀ i, ((a i - b (t i) - y i : ℝ) : WithTop ℝ) = v (e i : F))
    (j : Fin (N+1)) (r : ℝ)
    (hs : ∀ z, normE v a j ((wedge (↑U⁻¹ : Mat F N) j).mulVec z) ≤
        normE v b j z + (r : WithTop ℝ))
    (hmin : ∀ l : ℝ, (∀ z, normE v a j ((wedge (↑U⁻¹ : Mat F N) j).mulVec z) ≤
        normE v b j z + (l : WithTop ℝ)) → r ≤ l) :
    r = topSum y j := by
  obtain ⟨hm,hi,hx⟩ := ex F N j
  let A := U * W⁻¹
  have hA : ∀ f, normV v b ((A:Mat F N).mulVec f) =
      normV v (fun i => a i - y i) f := by
    intro f
    have eq : (A:Mat F N) = (V:Mat F N) *
        Matrix.of (fun i j => if i=t j then (e j:F) else 0) := by
      simp only [A, Units.val_mul, hu, mul_assoc, Units.mul_inv, mul_one]
    rw [eq, ← Matrix.mulVec_mulVec,hv]
    exact monomial v b a y t e he f
  let w := wedge (A:Mat F N) j
  have hsurj : Function.Surjective w.mulVec := by
    intro z
    refine ⟨(wedge (↑A⁻¹:Mat F N) j).mulVec z, ?_⟩
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ← hm, Units.mul_inv, hi, Matrix.one_mulVec]
  have hcrit (l : ℝ) : topSum y j ≤ l ↔ ∀ z,
      normE v a j ((wedge (↑U⁻¹ : Mat F N) j).mulVec z) ≤
        normE v b j z + (l : WithTop ℝ) := by
    rw [top_char v a]
    refine Iff.trans ?_ (hsurj.forall (p := fun z =>
      normE v a j ((wedge (↑U⁻¹ : Mat F N) j).mulVec z) ≤ normE v b j z + (l : WithTop ℝ))).symm
    apply forall_congr'
    intro z
    have hfirst : (wedge (↑U⁻¹:Mat F N) j).mulVec (w.mulVec z) =
        (wedge (↑W⁻¹:Mat F N) j).mulVec z := by
      dsimp only [w, A]
      rw [Matrix.mulVec_mulVec, ← hm, Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul]
    have hw' : ∀ f, normV v a ((↑W⁻¹:Mat F N).mulVec f) = normV v a f := by
      intro f
      rw [← hw ((↑W⁻¹:Mat F N).mulVec f),Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec]
    rw [hfirst, hx v W⁻¹ a a hw', show normE v b j (w.mulVec z) = _ from hx v A b _ hA z]
  exact le_antisymm (hmin _ ((hcrit _).mp le_rfl)) ((hcrit r).mpr hs)

end PrefixH
