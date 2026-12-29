import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.StdCells

noncomputable section
open scoped Classical
open EIC
namespace ACG
namespace HeadIndep

variable {K : Type} [Field K] [CharZero K] {ι : Type}

/-- Remove a head of minimum degree from the relation. The remaining
relation involves exactly the tails of the words beginning with that head. -/
private theorem extract (s : Finset ι) (c : ι → K) (l : ι → List Letter)
    (b : ι → Letter) (w : ι → List Letter) (A : Letter)
    (hdec : ∀ i ∈ s, l i = b i :: w i) (hmin : ∀ i ∈ s, degree A ≤ degree (b i))
    (hf : Test (family s c l)) (h : Van (family s c l) (top A)) :
    Van (family (s.filter (fun i => b i = A)) c w) (bot A) := by
  intro g hg
  obtain ⟨u, v, r, q, hoff, hcoord⟩ := head_curve hf h hg
  let y := curve (g (rv K (bot A))) u v
  let H (t : K) := ∑ i ∈ s, c i * ((if b i = A then 1 else 0) + t * q (b i)) * prodV K (w i) (y t)
  have hp : Poly H := by
    exact Poly.sum s (fun i t => c i * ((if b i = A then 1 else 0) + t * q (b i)) *
      prodV K (w i) (y t)) (fun i =>
        ((Poly.const (c i)).mul (Poly.affine _ (q (b i)))).mul (prod_poly (w i) _ _ _))
  have h0 : H 0 = 0 := by
    apply hp.at_zero
    intro t ht
    obtain ⟨hr, hv⟩ := hoff t ht
    have he : r t * H t = family s c l (y t) := by
      unfold family H
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      unfold y
      rw [hdec i hi, prod_cons, hcoord (b i) (hmin i hi)]
      ring
    exact (mul_eq_zero.mp (he.trans hv)).resolve_left hr
  refine Eq.trans ?_ h0
  simp only [family, Finset.sum_filter, H, y, curve_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases he : b i = A <;> simp [he]

private theorem no_relation (n : ℕ) (s : Finset ι) (c : ι → K) (l : ι → List Letter)
    (hs : s.Nonempty) (hc : ∀ i ∈ s, c i ≠ 0) (hinj : Set.InjOn l ↑s)
    (hlen : ∀ i ∈ s, (l i).length = n) (hst : ∀ i ∈ s, standard Std (l i))
    (hv : ∃ a, Van (family s c l) a)
    (hb : ∀ i ∈ s, ∀ A w, l i = A :: w → Van (family s c l) (top A)) : False := by
  induction n generalizing s l with
  | zero =>
    obtain ⟨i, hi⟩ := hs
    obtain ⟨a, ha⟩ := hv
    have h := ha 1 (lower_one K)
    have hem (j) (hj : j ∈ s) := List.length_eq_zero_iff.mp (hlen j hj)
    have he (j) (hj : j ∈ s) : j = i := hinj hj hi ((hem j hj).trans (hem i hi).symm)
    unfold family at h
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hne => (hne (he j hj)).elim), hem i hi] at h
    exact hc i hi (by simpa [prodV] using h)
  | succ n ih =>
    let b (i : ι) := (l i).headD (.inr 0)
    let w (i : ι) := (l i).tail
    have hdec (i) (hi : i ∈ s) : l i = b i :: w i := by
      have ht := hlen i hi
      unfold b w
      cases he : l i with
      | nil => simp [he] at ht
      | cons => rfl
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun i => degree (b i)) hs
    let t := s.filter (fun j => b j = b i)
    have hsub (j) (hj : j ∈ t) : j ∈ s ∧ b j = b i := Finset.mem_filter.mp hj
    have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    have hlen' (j) (hj : j ∈ t) : (w j).length = n := by
      unfold w
      rw [List.length_tail, hlen j (hsub j hj).1]
      rfl
    have hinj' : Set.InjOn w ↑t := by
      intro j hj k hk he
      obtain ⟨hj', hjb⟩ := hsub j hj
      obtain ⟨hk', hkb⟩ := hsub k hk
      apply hinj hj' hk'
      rw [hdec j hj', hdec k hk', hjb, hkb, he]
    have htail : Van (family t c w) (bot (b i)) :=
      extract s c l b w (b i) hdec hmin (test_family s c l hlen) (hb i hi _ _ (hdec i hi))
    refine ih t w ht (fun j hj => hc j (hsub j hj).1) hinj' hlen'
      (fun j hj => List.IsChain.tail (hst j (hsub j hj).1)) ⟨_, htail⟩ ?_
    intro j hj A m hm
    obtain ⟨hj', hjb⟩ := hsub j hj
    have hchain := hst j hj'
    rw [hdec j hj', hjb, hm] at hchain
    exact van_descend (test_family t c w hlen') (List.IsChain.rel hchain) htail

theorem independent_on_cone (n : ℕ) (s : Finset ι) (c : ι → K) (l : ι → List Letter)
    (hinj : Set.InjOn l ↑s) (hlen : ∀ i ∈ s, (l i).length = n)
    (hst : ∀ i ∈ s, standard Std (l i)) (hz : ∀ v ∈ Cone K, family s c l v = 0) :
    ∀ i ∈ s, c i = 0 := by
  intro i hi
  by_contra hc
  let t := s.filter (fun j => c j ≠ 0)
  have hsub (j) (hj : j ∈ t) : j ∈ s ∧ c j ≠ 0 := Finset.mem_filter.mp hj
  have hv {a : L} (ha : Rt a) : Van (family t c l) a := by
    intro g hg
    refine Eq.trans ?_ (hz _ (lower_rv_mem hg ha))
    exact Finset.sum_filter_of_ne (fun j _ hj h0 => hj (by rw [h0, zero_mul]))
  refine no_relation n t c l ⟨i, Finset.mem_filter.mpr ⟨hi, hc⟩⟩ (fun j hj => (hsub j hj).2)
    (hinj.mono (Finset.filter_subset _ _)) (fun j hj => hlen j (hsub j hj).1)
    (fun j hj => hst j (hsub j hj).1) ⟨_, hv (rt_e 0)⟩ ?_
  intro _ _ A _ _
  apply hv
  rcases A with a | j
  · exact a.property
  · exact rt_e j

end HeadIndep

theorem standard_indep (K : Type) [Field K] [CharZero K] (n : ℕ) :
    LinearIndependent K (fun w : {w : List Letter // w.length = n ∧ standard Std w} =>
      fun v : ↥(Cone K) => prodV K w.val v.val) := by
  rw [linearIndependent_iff']
  intro s c h
  refine HeadIndep.independent_on_cone n s c Subtype.val Subtype.val_injective.injOn
    (fun i _ => i.property.1) (fun i _ => i.property.2) ?_
  intro v hv
  have he := congrFun h ⟨v, hv⟩
  simpa only [HeadIndep.family, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using he

end ACG
