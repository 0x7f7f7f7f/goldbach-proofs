import Mathlib

private theorem packHits {W E : Type} [Nonempty E] (S : Finset W) (D : Finset E) (edges : W → Finset E)
    (hd : ∀ r ∈ S, ∀ t ∈ S, r ≠ t → Disjoint (edges r) (edges t))
    (hh : ∀ r ∈ S, ∃ e ∈ D, e ∈ edges r) : S.card ≤ D.card := by
  classical
  choose! f hf hf' using hh
  apply Finset.card_le_card_of_injOn f
  · exact fun r hr => hf r hr
  · intro r hr t ht he
    by_contra hne
    exact Finset.disjoint_left.mp (hd r hr t ht hne) (hf' r hr) (he.symm ▸ hf' t ht)

private theorem inClassicalFilter {α : Type} (s : Finset α) (p : α → Prop) (a : α)
    (ha : a ∈ s) (hp : p a) : a ∈ @Finset.filter _ p (fun _ => Classical.propDecidable _) s :=
  (@Finset.mem_filter α p (fun _ => Classical.propDecidable _) s a).mpr ⟨ha, hp⟩

theorem Conjectures.TriangleLogSaving.El02 : (open scoped Classical in
∀ n : ℕ, 4 ≤ n → Even n →
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
 (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
let pick := fun (H : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (f : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) =>
 @Finset.filter _ f (fun _ => Classical.propDecidable _) H
let walk12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 ∀ i : Fin 12, allowed (r i) ∧
  (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
  (if i.val % 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
  (if i.val % 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))
let ring12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => walk12 r ∧
 Function.Injective (fun j : Fin 6 => sr (r ⟨2*j.val, by omega⟩)) ∧
 Function.Injective (fun j : Fin 6 => sc (r ⟨2*j.val, by omega⟩))
let edges12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image r
let pack12 := fun R : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 (∀ r ∈ R, ring12 r) ∧ ∀ r ∈ R, ∀ t ∈ R, r ≠ t → Disjoint (edges12 r) (edges12 t)
let core := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => (edges12 r).filter fun e => c e.1.1 = 1 ∨ c e.1.2 = 1
let loose := fun P : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => (∀ r ∈ P, ring12 r) ∧
 ∀ r ∈ P, ∀ t ∈ P, r ≠ t → Disjoint (core r) (core t)
∀ H : (Finset ((ℕ × ℕ) × (ℕ × ℕ))), (∀ e ∈ H, allowed e) →
let nn := pick H fun e => neg e.1.1 ∧ neg e.1.2
let onH := fun R : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => pack12 R ∧ ∀ r ∈ R, edges12 r ⊆ H
let free := fun (D : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (P : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ)))) => loose P ∧ ∀ r ∈ P, edges12 r ⊆ H \ D
∃ R, onH R ∧ (∀ A, onH A → A.card ≤ R.card) ∧
 (∀ D, D ⊆ nn → ∃ P, free D P ∧ R.card ≤ D.card + P.card) ∧
 ∃ D, D ⊆ nn ∧ ∀ P, free D P → D.card + P.card ≤ 12*R.card) := by
  classical
  intro n hn heven L m J E c sig sr sc pos neg allowed pick walk12 ring12 edges12 pack12
    core loose H hH nn onH free
  let W := Fintype.piFinset (fun _ : Fin 12 => H)
  let fam := W.powerset.filter onH
  have mem (R) (hr : onH R) : R ∈ fam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hr⟩
    intro r h
    exact Fintype.mem_piFinset.mpr fun i => hr.2 r h
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have h0 : onH ∅ := by simp [onH, pack12]
  obtain ⟨R, hR, hm⟩ := Finset.exists_max_image fam Finset.card ⟨∅, mem _ h0⟩
  have hr := (Finset.mem_filter.mp hR).2
  have hmax : ∀ A, onH A → A.card ≤ R.card := fun A h => hm _ (mem A h)
  refine ⟨R, hr, hmax, ?_, ?_⟩
  · intro D _
    let hit := fun r => ∃ e ∈ D, e ∈ edges12 r
    let P := R.filter fun r => ¬ hit r
    have hp : P ⊆ R := Finset.filter_subset _ _
    refine ⟨P, ⟨⟨fun r h => hr.1.1 _ (hp h), ?_⟩, ?_⟩, ?_⟩
    · intro r h t k hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hr.1.2 r (hp h) t (hp k) hne)
    · intro r h e he
      exact Finset.mem_sdiff.mpr ⟨hr.2 r (hp h) he, fun hd => (Finset.mem_filter.mp h).2 ⟨e, hd, he⟩⟩
    · have hh : (R.filter hit).card ≤ D.card := by
        refine packHits _ _ edges12 ?_ (fun _ h => (Finset.mem_filter.mp h).2)
        intro r h t k hne
        exact hr.1.2 r (Finset.mem_filter.mp h).1 t (Finset.mem_filter.mp k).1 hne
      exact (Finset.card_filter_add_card_filter_not (s := R) hit).symm.le.trans
        (Nat.add_le_add_right hh _)
  · let U := R.biUnion edges12
    let D := U ∩ nn
    refine ⟨D, Finset.inter_subset_right, ?_⟩
    intro P hp
    have hblock (r) (h : r ∈ P) : ∃ e ∈ U, e ∈ edges12 r := by
      by_contra hnone
      have hnmem : r ∉ R := by
        intro hmem
        have he : r 0 ∈ edges12 r := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        exact hnone ⟨r 0, Finset.mem_biUnion.mpr ⟨r, hmem, he⟩, he⟩
      have hdis (t) (ht : t ∈ R) : Disjoint (edges12 r) (edges12 t) := by
        exact Finset.disjoint_left.mpr fun e he ht' =>
          hnone ⟨e, Finset.mem_biUnion.mpr ⟨t,ht,ht'⟩, he⟩
      have hi : onH (insert r R) := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact hp.1.1 _ h
          · exact hr.1.1 _ ht
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haR <;>
            rcases Finset.mem_insert.mp hb with rfl | hbR
          · exact (hab rfl).elim
          · exact hdis _ hbR
          · exact (hdis _ haR).symm
          · exact hr.1.2 _ haR _ hbR hab
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact (hp.2 _ h).trans Finset.sdiff_subset
          · exact hr.2 _ ht
      have hbad := hmax _ hi
      rw [Finset.card_insert_of_notMem hnmem] at hbad
      exact Nat.not_succ_le_self _ hbad
    have hP : P.card ≤ (U \ D).card := by
      refine packHits P _ core hp.1.2 ?_
      intro r h
      obtain ⟨e, he, her⟩ := hblock r h
      obtain ⟨heH, heD⟩ := Finset.mem_sdiff.mp (hp.2 _ h her)
      refine ⟨e, Finset.mem_sdiff.mpr ⟨he, heD⟩, Finset.mem_filter.mpr ⟨her, ?_⟩⟩
      obtain ⟨_, _, _, h1, h2⟩ := hH e heH
      rcases h1 with h1 | h1
      · exact Or.inl h1.1
      rcases h2 with h2 | h2
      · exact Or.inr h2.1
      have hnn : e ∈ nn := by
        exact inClassicalFilter H (fun e => neg e.1.1 ∧ neg e.1.2) e heH ⟨h1,h2⟩
      exact (heD (Finset.mem_inter.mpr ⟨he, hnn⟩)).elim
    have hU : U.card ≤ 12 * R.card := by
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _r ∈ R, 12 := Finset.sum_le_sum fun r _ => by
          exact Finset.card_image_le.trans (by simp)
        _ = _ := by simp [Nat.mul_comm]
    have htot : (U \ D).card + D.card = U.card :=
      Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
    omega
