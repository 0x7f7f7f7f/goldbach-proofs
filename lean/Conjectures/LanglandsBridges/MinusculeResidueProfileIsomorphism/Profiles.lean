import Conjectures.LanglandsBridges.MinusculeResidueProfileIsomorphism.EdgeRelations

/- Restriction, rigidity, filtered stages, and propagation across disjoint edges. -/

noncomputable section
open scoped Classical
namespace MinRes
variable {K : Type} [Field K] {r n j : ℕ} {X : Y K r} {d : I r → ℕ}

theorem cut_applies (d : I r → ℕ) (X : Y K r) (c : I r → W) (h : g ∘ c = d) :
    cut d X c = X c := ite_eq_left h

theorem cut_vanishes (d : I r → ℕ) (X : Y K r) (c : I r → W) (h : g ∘ c ≠ d) :
    cut d X c = 0 := ite_eq_right h

theorem cut_idempotent (d : I r → ℕ) (X : Y K r) : cut d (cut d X) = cut d X := by
  funext c
  by_cases h : g ∘ c = d <;> simp [cut, h]

theorem top_zero (K : Type) [Field K] (r n : ℕ) : top n (0 : Y K r) := by
  refine ⟨⟨fun _ => Submodule.zero_mem _, fun _ _ _ _ => rfl⟩, ?_, fun _ _ => rfl⟩
  intro p _ _ _
  exact raw_zero _

theorem profile_comp (c : I r → W) (σ : Equiv.Perm (I r)) (hσ : d ∘ σ = d) :
    g ∘ (c ∘ σ.symm) = d ↔ g ∘ c = d := by
  constructor
  · intro hc
    funext i
    have hi := congrFun hc (σ i)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      hi.trans (congrFun hσ i)
  · intro hc
    funext i
    have hi := congrFun hσ (σ.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi
    exact (congrFun hc (σ.symm i)).trans hi.symm

theorem cut_base (d : I r → ℕ) (hb : base j (fun _ => True) X) :
    base j (fun σ => d ∘ σ = d) (cut d X) := by
  constructor
  · intro c
    by_cases h : g ∘ c = d
    · rw [cut_applies _ _ _ h]
      exact hb.1 c
    · rw [cut_vanishes _ _ _ h]
      exact Submodule.zero_mem _
  · intro σ hσ c H
    by_cases h : g ∘ c = d
    · rw [cut_applies _ _ _ ((profile_comp c σ hσ).mpr h), cut_applies _ _ _ h]
      exact hb.2 σ trivial c H
    · rw [cut_vanishes _ _ _ (mt (profile_comp c σ hσ).mp h), cut_vanishes _ _ _ h]
      rfl

def away (d : I r → ℕ) (c : I r → W) (p : G r) : Prop :=
  ∀ a, a ≠ p.1 → a ≠ p.2 → g (c a) = d a

theorem away_iff (d : I r → ℕ) (c : I r → W) {p : G r} (hp : p.1 ≠ p.2)
    {i j : W} (hi : g i = d p.1) (hj : g j = d p.2) :
    g ∘ recolor c p i j = d ↔ away d c p := by
  constructor
  · intro h a ha hb
    simpa only [Function.comp_apply, recolor_else c p i j a ha hb] using congrFun h a
  · intro h
    funext a
    change g (recolor c p i j a) = d a
    by_cases ha : a = p.1
    · rw [ha, recolor_left c hp, hi]
    by_cases hb : a = p.2
    · rw [hb, recolor_right, hj]
    rw [recolor_else _ _ _ _ _ ha hb, h a ha hb]

theorem cut_test (d : I r → ℕ) (ht : test X full) :
    test (cut d X) (fun p => raw (fun i j => g i = d p.1 ∧ g j = d p.2)) := by
  intro p hp c H
  change raw (fun i j => g i = d p.1 ∧ g j = d p.2) (residue (cut d X) c p H)
  by_cases h : away d c p
  · apply raw_restrict (F := residue X c p H) (s := fun _ _ => True) (ht p hp c H)
      (fun _ _ _ => trivial)
    rintro i j ⟨hi,hj⟩
    unfold residue
    rw [cut_applies _ _ _ ((away_iff d c hp hi hj).mpr h)]
  · apply raw_restrict (raw_zero (K := K) (fun _ _ => True)) (fun _ _ _ => trivial)
    rintro i j ⟨hi,hj⟩
    unfold residue
    rw [cut_vanishes _ _ _ (mt (away_iff d c hp hi hj).mp h)]
    rfl

theorem cut_mixed (d : I r → ℕ) (ht : top n X) : mixed d (cut d X) :=
  ⟨cut_idempotent d X, cut_base d ht.1, cut_test d ht.2.1⟩

end MinRes
end

noncomputable section
open scoped Classical
namespace MinRes
variable {K : Type} [Field K] {r n j : ℕ} {X D : Y K r} {d e : I r → ℕ}

def central (d : I r → ℕ) : Prop := ∀ i, d i = 1 ∨ d i = 2

theorem central_sum_bounds (hd : central d) : r ≤ (∑ i, d i) ∧ (∑ i, d i) ≤ 2*r := by
  constructor
  · have h : (∑ _ : I r, 1) ≤ ∑ i, d i :=
      Finset.sum_le_sum fun i _ => by rcases hd i with h|h <;> omega
    simpa [I] using h
  · have h : (∑ i, d i) ≤ ∑ _ : I r, 2 :=
      Finset.sum_le_sum fun i _ => by rcases hd i with h|h <;> omega
    simpa [I, Nat.mul_comm] using h

theorem central_counts (hd : central d) :
    (∑ i, d i) + (∑ i, if d i = 1 then 1 else 0) = 2*r ∧
    (∑ i, d i) = r + (∑ i, if d i = 2 then 1 else 0) := by
  constructor
  · rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : I r, 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rcases hd i with h|h <;> simp [h]
      _ = _ := by simp [I, Nat.mul_comm]
  · calc
      _ = ∑ i, (1 + if d i = 2 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases hd i with h|h <;> simp [h]
      _ = _ := by simp [Finset.sum_add_distrib, I]

theorem central_perm (hd : central d) (he : central e) (hs : ∑ i, d i = ∑ i, e i) :
    ∃ σ : Equiv.Perm (I r), d ∘ σ.symm = e := by
  have hc : ∀ t, Fintype.card {i // d i = t} = Fintype.card {i // e i = t} := by
    intro t
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    have ⟨hd1, hd2⟩ := central_counts hd
    have ⟨he1, he2⟩ := central_counts he
    by_cases h1 : t = 1
    · subst t
      omega
    by_cases h2 : t = 2
    · subst t
      omega
    apply Finset.sum_congr rfl
    intro i _
    have hd' := hd i
    have he' := he i
    rw [ite_eq_right (by omega : d i ≠ t), ite_eq_right (by omega : e i ≠ t)]
  let φ (t : ℕ) : {i // d i = t} ≃ {i // e i = t} := Fintype.equivOfCardEq (hc t)
  let σ := Equiv.ofFiberEquiv (f := d) (g := e) φ
  refine ⟨σ, ?_⟩
  funext i
  have h : e (σ (σ.symm i)) = d (σ.symm i) := Equiv.ofFiberEquiv_map φ _
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

def cost (c : I r → W) : ℕ := ∑ i, if mid (c i) then 0 else 1

theorem cost_le (c : I r → W) : cost c ≤ r := by
  have h : cost c ≤ ∑ _ : I r, 1 := by
    apply Finset.sum_le_sum
    intro i _
    split <;> decide
  simpa [I] using h

theorem cost_zero_iff (c : I r → W) : cost c = 0 ↔ ∀ i, mid (c i) := by
  simp [cost, Finset.sum_eq_zero_iff]

theorem cost_perm (c : I r → W) (σ : Equiv.Perm (I r)) : cost (c ∘ σ) = cost c :=
  Equiv.sum_comp σ (fun i => if mid (c i) then 0 else 1)

theorem cost_recolor_le (c : I r → W) (p : G r) {a b : W} (ha : mid a) (hb : mid b) :
    cost (recolor c p a b) ≤ cost c := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = p.2
  · subst i; simp [hb]
  by_cases hj : i = p.1
  · subst i; simp [recolor, hi, ha]
  rw [recolor_else _ _ _ _ _ hj hi]

theorem cost_recolor_lt (c : I r → W) (p : G r) {a b : W} (ha : mid a) (hb : mid b)
    (hb₀ : ¬ (mid (c p.1) ∧ mid (c p.2))) :
    cost (recolor c p a b) < cost c := by
  have h1 : mid (recolor c p a b p.1) := by
    by_cases h : p.1 = p.2
    · rw [h, recolor_right]; exact hb
    rw [recolor_left c h]; exact ha
  have h2 : mid (recolor c p a b p.2) := by rw [recolor_right]; exact hb
  apply Finset.sum_lt_sum
  · intro i _
    by_cases h : i = p.1
    · subst i; simp [h1]
    by_cases h' : i = p.2
    · subst i; simp [hb]
    rw [recolor_else _ _ _ _ _ h h']
  · by_cases h : mid (c p.1)
    · have h' : ¬ mid (c p.2) := fun he => hb₀ ⟨h, he⟩
      exact ⟨p.2, Finset.mem_univ _, by rw [ite_eq_left h2, ite_eq_right h']; decide⟩
    · exact ⟨p.1, Finset.mem_univ _, by rw [ite_eq_left h1, ite_eq_right h]; decide⟩

theorem recolor_swap (c : I r → W) (u v : I r) (hu : u ≠ v) (i j : W) :
    recolor c (u,v) i j ∘ (Equiv.swap u v).symm = recolor c (u,v) j i := by
  funext a
  by_cases ha : a = u
  · subst a; simp [recolor, hu]
  by_cases hb : a = v
  · subst a; simp [recolor, hu]
  simp [recolor,Equiv.swap_apply_def,ha,hb]

theorem residue_symm (hb : base j (fun _ => True) X) (c : I r → W) {p : G r}
    (hp : p.1 ≠ p.2) (H : List (G r)) (a b : W) :
    residue X c p H a b = residue X c p H b a := by
  obtain ⟨u,v⟩ := p
  have e := hb.2 (Equiv.swap u v) trivial (recolor c (u,v) a b) ((u,v)::H)
  rw [recolor_swap c u v hp, List.map_cons] at e
  change X _ ((Equiv.swap u v u, Equiv.swap u v v) :: _) = _ at e
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
    edge_swap_first (hb.1 (recolor c (u,v) b a))] at e
  exact e.symm

theorem test_equiv
    (raw_cart : ∀ F : M K, (∀ i j, F i j = F j i) → (raw (fun _ _ => True) F ↔ cart F))
    (hb : base j (fun _ => True) X) : test X full ↔ test X (fun _ => cart) := by
  constructor
  · intro h p hp c H
    exact (raw_cart _ (residue_symm hb c hp H)).mp (h p hp c H)
  · intro h p hp c H
    exact (raw_cart _ (residue_symm hb c hp H)).mpr (h p hp c H)

end MinRes
end

/- Top-degree rigidity follows by induction on the number of noncentral labels.
   On an incident first edge the full matrix is recovered by its four central blocks. -/
noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} [Field K] {r n : ℕ} {X D : Y K r} {d : I r → ℕ}

def FirstTest (K : Type) [Field K] (r : ℕ) : Prop :=
  ∀ {f : List (G r) → K}, f ∈ edge (r-1) → ∀ i : I r,
    (∀ v, v ≠ i → ∀ H, f ((i,v) :: H) = 0) → f = 0

theorem top_profile_agree (hX : top n X) (hD : top n D)
    (hd : central d) (hn : ∑ i, d i = n) (eq : cut d X = cut d D)
    (c : I r → W) (hc : ∀ i, mid (c i)) : X c = D c := by
  by_cases hsum : ∑ i, g (c i) = n
  · obtain ⟨σ, hσ⟩ := central_perm (d := g ∘ c) hc hd (hsum.trans hn.symm)
    have h : g ∘ (c ∘ σ.symm) = d := hσ
    have ha := congrFun eq (c ∘ σ.symm)
    rw [cut_applies d X _ h, cut_applies d D _ h] at ha
    funext H
    rw [← hX.1.2 σ trivial c H, ← hD.1.2 σ trivial c H, ha]
  · rw [hX.2.2 c hsum, hD.2.2 c hsum]

variable [CharZero K]

theorem top_ext (detect : FirstTest K r)
    (hX : top n X) (hD : top n D) (h : ∀ c, (∀ i, mid (c i)) → X c = D c) :
    X = D := by
  funext c
  induction hcost : cost c using Nat.strong_induction_on generalizing c with
  | ind m ih =>
    by_cases hc : ∀ i, mid (c i)
    · exact h c hc
    push Not at hc
    obtain ⟨i,hi⟩ := hc
    apply sub_eq_zero.mp
    refine detect (Submodule.sub_mem _ (hX.1.1 c) (hD.1.1 c)) i ?_
    intro v hv H
    let p : G r := (i,v)
    have ex : raw (fun _ _ => True) (residue X c p H) := hX.2.1 p hv.symm c H
    have ed : raw (fun _ _ => True) (residue D c p H) := hD.2.1 p hv.symm c H
    have er : residue X c p H = residue D c p H := by
      refine raw_ext ex ed ?_
      intro a b ha hb
      have hlt := cost_recolor_lt c p ha hb (fun hm => hi hm.1)
      have eq := ih _ (hlt.trans_eq hcost) _ rfl
      exact congrFun eq (p :: H)
    have e := congrFun (congrFun er (c p.1)) (c p.2)
    simp only [residue, recolor_self] at e
    exact sub_eq_zero.mpr e

theorem top_outside (detect : FirstTest K r) (hs : n < r ∨ 2*r < n) (hX : top n X) :
    X = 0 := by
  apply top_ext detect hX (top_zero K r n)
  intro c hc
  apply hX.2.2 c
  have h : r ≤ (∑ i, g (c i)) ∧ (∑ i, g (c i)) ≤ 2*r :=
    central_sum_bounds (d := g ∘ c) hc
  omega

theorem top_unique (detect : FirstTest K r) (hX : top n X) (hD : top n D)
    (hd : central d) (hn : ∑ i, d i = n) (eq : cut d X = cut d D) : X = D :=
  top_ext detect hX hD (top_profile_agree hX hD hd hn eq)

end MinRes
end

noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} [Field K] {r : ℕ}

def Paired (X : Y K r) (c : I r → W) (p : G r) (H : List (G r)) : Prop :=
  raw (fun i j => (mid i ∧ mid j) ∨ (i = c p.1 ∧ j = c p.2)) (residue X c p H)

def GoodAt (X : Y K r) (c : I r → W) (u : I r) : Prop :=
  ∀ v : I r, v ≠ u → ∀ H : List (G r), Paired X c (v,u) H

structure Stage (m : ℕ) (X : Y K r) : Prop where
  mem : ∀ c, X c ∈ edge (r-1)
  perm : ∀ c, cost c ≤ m → ∀ (σ : Equiv.Perm (I r)) (H : List (G r)),
    X (c ∘ σ.symm) (H.map (Prod.map σ σ)) = X c H
  pairs : ∀ c, cost c ≤ m → ∀ p : G r, p.1 ≠ p.2 → ∀ H, Paired X c p H

structure Next (m : ℕ) (X : Y K r) : Prop where
  old : Stage m X
  stars : ∀ c, cost c = m+1 → ∃ u, ¬ mid (c u) ∧
    ∀ c', (∀ a, mid (c' a) ↔ mid (c a)) → GoodAt X c' u

variable {X : Y K r} {c : I r → W} {p : G r} {H : List (G r)}

theorem paired_iff : Paired X c p H ↔
    ∃ F : M K, raw (fun _ _ => True) F ∧
      (∀ i j, mid i → mid j → F i j = residue X c p H i j) ∧
      F (c p.1) (c p.2) = X c (p :: H) := by
  constructor
  · rintro ⟨v,l,A,δ,hA,hF⟩
    refine ⟨pack v l A, raw_iff_pack.mpr ⟨v,l,A,δ,hA,rfl⟩,
      fun i j hi hj => (hF i j (Or.inl ⟨hi,hj⟩)).symm, ?_⟩
    have eq := (hF (c p.1) (c p.2) (Or.inr ⟨rfl,rfl⟩)).symm
    simp only [residue, recolor_self] at eq
    exact eq
  · rintro ⟨F,hF,hM,hc⟩
    refine raw_restrict hF (fun _ _ _ => trivial) ?_
    rintro i j (⟨hi,hj⟩|⟨rfl,rfl⟩)
    · exact (hM _ _ hi hj).symm
    · rw [residue, recolor_self, hc]

theorem Paired.mid_raw (h : Paired X c p H) :
    raw (fun i j => mid i ∧ mid j) (residue X c p H) :=
  raw_restrict h (fun _ _ hij => Or.inl hij) (fun _ _ _ => rfl)

theorem Paired.determined [CharZero K] (h : Paired X c p H)
    {F : M K} (hF : raw (fun _ _ => True) F)
    (hM : ∀ i j, mid i → mid j → F i j = residue X c p H i j) :
    F (c p.1) (c p.2) = X c (p :: H) := by
  obtain ⟨D,hD,hE,hc⟩ := paired_iff.mp h
  rw [raw_ext hF hD (fun i j hi hj => (hM i j hi hj).trans (hE i j hi hj).symm), hc]

end MinRes
end

noncomputable section
open scoped Classical
namespace MinRes
variable {r : ℕ}

theorem weight_recolor (c : I r → W) {p : G r} (hp : p.1 ≠ p.2) (i j : W) :
    (∑ k, g (recolor c p i j k)) =
      (∑ k ∈ (Finset.univ.erase p.1).erase p.2, g (c k)) + g i + g j := by
  have h₂ : p.2 ∈ (Finset.univ.erase p.1 : Finset (I r)) :=
    Finset.mem_erase.mpr ⟨hp.symm,Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ (fun k => g (recolor c p i j k)) (Finset.mem_univ p.1),
    ← Finset.sum_erase_add _ (fun k => g (recolor c p i j k)) h₂,
    recolor_left c hp, recolor_right,add_right_comm]
  apply congrArg (· + g j)
  apply congrArg (· + g i)
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨h₂',h₁'⟩ := Finset.mem_erase.mp hk
  rw [recolor_else _ _ _ _ _ (Finset.mem_erase.mp h₁').1 h₂']

end MinRes
end

noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} {r n : ℕ} {X : Y K r} {d : I r → ℕ}

def weightCut [Zero K] (n : ℕ) (X : Y K r) (c : I r → W) : List (G r) → K :=
  if (∑ i, g (c i)) = n then X c else 0

variable [Field K]

theorem cut_weight (hn : ∑ i, d i = n) (X : Y K r) :
    cut d (weightCut n X) = cut d X := by
  funext c
  by_cases h : g ∘ c = d
  · have hc : ∑ i, g (c i) = n := by
      change ∑ i, (g ∘ c) i = n
      rw [h,hn]
    rw [cut_applies _ _ _ h,cut_applies _ _ _ h,weightCut,ite_eq_left hc]
  · rw [cut_vanishes _ _ _ h,cut_vanishes _ _ _ h]

/-- The six nonzero blocks split into three independent total degrees. -/
theorem weight_B (s n : ℕ) (v l : V K) (A : U → U → K) (i j : W) :
    B (if s+4 = n then v else 0) (if s+2 = n then l else 0)
      (if s+3 = n then A else 0) i j =
      if s + g i + g j = n then B v l A i j else 0 := by
  by_cases h02 : g i = 0 ∧ g j = 2
  · by_cases h : s+2 = n <;> simp [B,h02.1,h02.2,h]
  by_cases h03 : g i = 0 ∧ g j = 3
  · by_cases h : s+3 = n <;> simp [B,h03.1,h03.2,h]
  by_cases h11 : g i = 1 ∧ g j = 1
  · by_cases h : s+2 = n <;> simp [B,h11.1,h11.2,Nat.add_assoc,h,b]
  by_cases h12 : g i = 1 ∧ g j = 2
  · by_cases h : s+3 = n <;> simp [B,h12.1,h12.2,Nat.add_assoc,h]
  by_cases h13 : g i = 1 ∧ g j = 3
  · by_cases h : s+4 = n <;> simp [B,h13.1,h13.2,Nat.add_assoc,h]
  by_cases h22 : g i = 2 ∧ g j = 2
  · by_cases h : s+4 = n <;> simp [B,h22.1,h22.2,Nat.add_assoc,h,b]
  simp [B,h02,h03,h11,h12,h13,h22]

theorem raw_weight (s n : ℕ) {F : M K} (hf : raw (fun _ _ => True) F) :
    raw (fun _ _ => True) (fun i j => if s + g i + g j = n then F i j else 0) := by
  obtain ⟨v,l,A,δ,hA,hF⟩ := hf
  refine ⟨if s+4 = n then v else 0,if s+2 = n then l else 0,
    if s+3 = n then A else 0,if s+3 = n then δ else 0,?_,?_⟩
  · intro a b c
    by_cases h : s+3 = n
    · simpa only [ite_eq_left h] using hA a b c
    · simp [h]
  · intro i j _
    dsimp only
    rw [hF i j trivial,weight_B,weight_B]
    by_cases h : g i ≤ g j
    · simp [h]
    · simp [h,add_right_comm s (g j) (g i)]

theorem weight_top (n : ℕ) (hb : base (r-1) (fun _ => True) X) (ht : test X full) :
    top n (weightCut n X) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro c
    unfold weightCut
    split
    · exact hb.1 c
    · exact Submodule.zero_mem _
  · intro σ _ c H
    have hm : (∑ i, g ((c ∘ σ.symm) i)) = ∑ i, g (c i) :=
      Equiv.sum_comp σ.symm (fun i => g (c i))
    unfold weightCut
    rw [hm]
    split
    · exact hb.2 σ trivial c H
    · rfl
  · intro p hp c H
    let s := ∑ k ∈ (Finset.univ.erase p.1).erase p.2, g (c k)
    change raw (fun _ _ => True) (residue (weightCut n X) c p H)
    have he : residue (weightCut n X) c p H =
        (fun i j => if s + g i + g j = n then residue X c p H i j else 0) := by
      funext i j
      unfold residue weightCut
      rw [weight_recolor c hp]
      split <;> rfl
    rw [he]
    exact raw_weight s n (ht p hp c H)
  · intro c hc
    exact ite_eq_right hc

end MinRes
end

noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} [Field K] {r : ℕ} {s : W → W → Prop}

theorem pack_add (v w l t : V K) (A D : U → U → K) (i j : W) :
    pack (v+w) (l+t) (A+D) i j = pack v l A i j + pack w t D i j := by
  simp only [pack, B, b, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  split_ifs <;> ring

theorem pack_smul (a : K) (v l : V K) (A : U → U → K) (i j : W) :
    pack (a • v) (a • l) (a • A) i j = a * pack v l A i j := by
  have h (w : V K) (u z : U) : b (a • w) u z = a * b w u z := by
    simp only [b, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have ht : (∑ i, a * A i i) = a * ∑ i, A i i := by
    simp [Finset.mul_sum]
  simp only [pack, B, h, ht, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem pack_comm (v l : V K) (A : U → U → K) (a b' : W) :
    pack v l A a b' = pack v l A b' a := by
  by_cases he : g a = g b'
  · unfold pack
    rw [ite_eq_left (le_of_eq he), ite_eq_left (le_of_eq he.symm)]
    unfold B
    simp only [he, b_comm l (idx a) (idx b'), b_comm v (idx a) (idx b')]
    have hle := g_le b'
    interval_cases g b' <;> simp
  · rcases lt_or_gt_of_ne he with h | h
    · exact (ite_eq_left h.le).trans (ite_eq_right (not_le.mpr h)).symm
    · exact (ite_eq_right (not_le.mpr h)).trans (ite_eq_left h.le).symm

theorem raw_add {F D : M K} (hf : raw s F) (hd : raw s D) : raw s (F+D) := by
  obtain ⟨v,l,A,δ,hA,he⟩ := hf
  obtain ⟨w,t,E,ε,hE,hg⟩ := hd
  refine ⟨v+w,l+t,A+E,δ+ε,?_,?_⟩
  · intro i j k
    rw [add_mul, ← hA, ← hE, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Pi.add_apply]
    ring
  · intro i j h
    change F i j + D i j = pack _ _ _ i j
    rw [he _ _ h, hg _ _ h, pack_add]
    rfl

theorem raw_smul {F : M K} (a : K) (hf : raw s F) : raw s (a • F) := by
  obtain ⟨v,l,A,δ,hA,he⟩ := hf
  refine ⟨a • v,a • l,a • A,a*δ,?_,?_⟩
  · intro i j k
    rw [mul_assoc, ← hA, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro i j h
    change a * F i j = pack _ _ _ i j
    rw [he _ _ h, pack_smul]
    rfl

def rawSpace (K : Type) [Field K] (s : W → W → Prop) : Submodule K (M K) :=
  Submodule.ofLinearComb {F | raw s F} ⟨0, raw_zero s⟩ fun _ hx _ hy a b =>
    raw_add (raw_smul a hx) (raw_smul b hy)

theorem raw_neg {F : M K} (hf : raw s F) : raw s (-F) := (rawSpace K s).neg_mem hf

def pixel (i j : W) : M K := fun a b => if i = a then (if j = b then 1 else 0) else 0

theorem dual_expand (L : Module.Dual K (M K)) (F : M K) :
    L F = ∑ i, ∑ j, L (pixel i j) * F i j := by
  have h : F = ∑ i, ∑ j, F i j • (pixel i j : M K) := by
    funext a b
    simp [Finset.sum_apply,pixel,mul_ite]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem edge_dual {j : ℕ} (L : Module.Dual K (M K)) (T : List (G r) → M K)
    (hT : ∀ a b, (fun H => T H a b) ∈ edge j) : (fun H => L (T H)) ∈ edge j := by
  have e : (fun H => L (T H)) =
      ∑ a, ∑ b, L (pixel a b) • (fun H => T H a b) := by
    funext H
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact dual_expand L (T H)
  rw [e]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hT a b)

theorem raw_dual {t : W → W → Prop} (L : Module.Dual K (M K)) (T : W → W → M K)
    (hT : ∀ a b, raw t (T a b)) :
    raw t (fun x y => L (fun a b => T a b x y)) := by
  have e : (fun x y => L (fun a b => T a b x y)) =
      ∑ a, ∑ b, L (pixel a b) • T a b := by
    funext x y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact dual_expand L (fun a b => T a b x y)
  rw [e]
  exact Submodule.sum_mem (rawSpace K t) fun a _ =>
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hT a b)

end MinRes
end

/- A constraint with values in a linear subspace can be tested after a second
   contraction.  On disjoint edges the two linear constraints commute. -/
noncomputable section
open scoped Classical
namespace MinRes
variable {K : Type} [Field K] {r : ℕ} {s : W → W → Prop}

def window (x y : W) (i j : W) : Prop := (mid i ∧ mid j) ∨ (i=x ∧ j=y)

theorem second_test {X : Y K r} (mem : ∀ c, X c ∈ edge (r-1))
    (c : I r → W) (p : G r) (i : I r) (hp : p.1 ≠ p.2) (ha : p.1 ≠ i) (hb : p.2 ≠ i)
    (hs : ∀ v, v ≠ i → ∀ H, Paired X c p ((v,i)::H)) (H : List (G r)) :
    Paired X c p H := by
  let L := rawSpace K (window (c p.1) (c p.2))
  change residue X c p H ∈ L
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L _).mp
  intro φ hφ
  let T : List (G r) → M K := fun w a b => X (recolor c p a b) w
  have he : (fun w => φ (T w)) ∈ edge (r-1) :=
    edge_dual φ T (fun _ _ => mem _)
  refine edge_after_first_zero he p i hp ha hb ?_ H
  intro v hv w
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (hs v hv w)

theorem raw_at_zero [CharZero K] {F : M K} {x y : W} (h : raw (window x y) F)
    (hM : ∀ a b, mid a → mid b → F a b = 0) : F x y = 0 := by
  obtain ⟨v,l,A,d,hA,hF⟩ := h
  have hp : raw (fun _ _ => True) (pack v l A) :=
    raw_iff_pack.mpr ⟨v,l,A,d,hA,rfl⟩
  have hz : pack v l A = 0 := raw_ext hp (raw_zero _) (fun a b ha hb =>
    (hF a b (Or.inl ⟨ha,hb⟩)).symm.trans (hM a b ha hb))
  exact (hF x y (Or.inr ⟨rfl,rfl⟩)).trans (congrFun (congrFun hz x) y)

theorem raw_grid [CharZero K] (T : W → W → M K) (x y : W)
    (rows : ∀ a b, s a b → raw (window x y) (T a b))
    (cols : ∀ u v, mid u → mid v → raw s (fun a b => T a b u v)) :
    raw s (fun a b => T a b x y) := by
  let D : W → W → M K := fun a b => if s a b then T a b else 0
  have hD : ∀ a b, raw (window x y) (D a b) := by
    intro a b
    by_cases hab : s a b
    · rw [show D a b = T a b from ite_eq_left hab]
      exact rows a b hab
    · rw [show D a b = 0 from ite_eq_right hab]
      exact raw_zero _
  have hcol : ∀ u v, mid u → mid v → raw s (fun a b => D a b u v) := by
    intro u v hu hv
    exact raw_restrict (cols u v hu hv) (fun _ _ h => h)
      (fun a b hab => by simp only [D, ite_eq_left hab])
  have hxy : (fun a b => D a b x y) ∈ rawSpace K s := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    apply raw_at_zero (raw_dual φ D hD) (x := x) (y := y)
    intro a b ha hb
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (hcol a b ha hb)
  exact raw_restrict (F := fun a b => D a b x y) (s := s) hxy (fun _ _ h => h)
    (fun a b hab => by simp only [D, ite_eq_left hab])

theorem paired_flip {X : Y K r} (mem : ∀ c, X c ∈ edge (r-1)) (c : I r → W)
    (a b : I r) (hab : a ≠ b) (h : ∀ H, Paired X c (b,a) H) (H : List (G r)) :
    Paired X c (a,b) H := by
  obtain ⟨F,hF,hM,hc⟩ := paired_iff.mp (h (H.map (Prod.map (Equiv.swap a b) (Equiv.swap a b))))
  obtain ⟨v,l,A,d,hA,rfl⟩ := raw_iff_pack.mp hF
  refine paired_iff.mpr ⟨pack v l A, raw_iff_pack.mpr ⟨v,l,A,d,hA,rfl⟩,?_,?_⟩
  · intro i j hi hj
    rw [pack_comm, hM j i hj hi]
    unfold residue
    rw [edge_swap_first (mem _)]
    have he : recolor c (b,a) j i = recolor c (a,b) i j :=
      Function.update_comm (β := fun _ => W) hab.symm j i c
    rw [he]
  · simp only [edge_swap_first (mem _)] at hc
    exact (pack_comm _ _ _ _ _).trans hc

end MinRes
end

/- With four distinct vertices the two edge contractions anticommute.
   We can extend one pair of colours and test against linear forms on the other. -/
noncomputable section
open scoped Classical
namespace MinRes
variable {K : Type} [Field K] {r m : ℕ} {X : Y K r}

theorem recolor_disjoint (c : I r → W) {a b v u : I r}
    (hav : a ≠ v) (hau : a ≠ u) (hbv : b ≠ v) (hbu : b ≠ u) (i j k l : W) :
    recolor (recolor c (a,b) i j) (v,u) k l =
    recolor (recolor c (v,u) k l) (a,b) i j := by
  unfold recolor
  simp only
  rw [Function.update_comm (β := fun _ => W) hbv,
      Function.update_comm (β := fun _ => W) hav,
      Function.update_comm (β := fun _ => W) hbu,
      Function.update_comm (β := fun _ => W) hau]

theorem recolor_star (hx : Stage m X) (c : I r → W) (hc : cost c = m+1)
    (u : I r) (hs : ∀ c', (∀ a, mid (c' a) ↔ mid (c a)) → GoodAt X c' u)
    (p : G r) (hp : p.1 ≠ p.2) (i j : W) (hij : window (c p.1) (c p.2) i j) :
    GoodAt X (recolor c p i j) u := by
  rcases hij with ⟨hi,hj⟩|⟨rfl,rfl⟩
  · by_cases h : mid (c p.1) ∧ mid (c p.2)
    · apply hs
      intro t
      by_cases ht : t = p.1
      · subst t; rw [recolor_left c hp]; exact iff_of_true hi h.1
      by_cases ht' : t = p.2
      · subst t; rw [recolor_right]; exact iff_of_true hj h.2
      rw [recolor_else _ _ _ _ _ ht ht']
    · have hlt := cost_recolor_lt c p hi hj h
      exact fun v hv H => hx.pairs _ (by omega) (v,u) hv H
  · rw [recolor_self]
    exact hs _ fun _ => Iff.rfl

theorem next_sep [CharZero K] (hx : Next m X) (c : I r → W)
    (hc : cost c = m+1) (u : I r) (hu : ¬mid (c u))
    (hs : ∀ c', (∀ a, mid (c' a) ↔ mid (c a)) → GoodAt X c' u)
    {a b v : I r} (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (hvu : v ≠ u) (hav : a ≠ v) (hbv : b ≠ v) (H : List (G r)) :
    Paired X c (a,b) ((v,u)::H) := by
  let s := window (c a) (c b)
  let T : W → W → M K := fun i j k l =>
    X (recolor (recolor c (a,b) i j) (v,u) k l) ((v,u)::(a,b)::H)
  have rows : ∀ i j, s i j → raw (window (c v) (c u)) (T i j) := by
    intro i j hij
    have e := recolor_star hx.old c hc u hs (a,b) hab i j hij v hvu ((a,b)::H)
    change raw (window (recolor c (a,b) i j v) (recolor c (a,b) i j u)) (T i j) at e
    rw [recolor_else c (a,b) i j v hav.symm hbv.symm,
        recolor_else c (a,b) i j u hau.symm hbu.symm] at e
    exact e
  have cols : ∀ k l, mid k → mid l → raw s (fun i j => T i j k l) := by
    intro k l hk hl
    have hlt := cost_recolor_lt c (v,u) hk hl (fun h => hu h.2)
    have e := hx.old.pairs (recolor c (v,u) k l) (by omega) (a,b) hab ((v,u)::H)
    change raw (window (recolor c (v,u) k l a) (recolor c (v,u) k l b))
      (residue X (recolor c (v,u) k l) (a,b) ((v,u)::H)) at e
    rw [recolor_else c (v,u) k l a hav hau, recolor_else c (v,u) k l b hbv hbu] at e
    refine raw_restrict (raw_neg e) (fun _ _ h => h) ?_
    intro i j _
    simp only [T, Pi.neg_apply, residue, recolor_disjoint c hav hau hbv hbu i j k l]
    exact edge_sep (hx.old.mem _) hav.symm hbv.symm hau.symm hbu.symm H
  have e := raw_grid T (c v) (c u) rows cols
  refine raw_restrict (raw_neg e) (fun _ _ h => h) ?_
  intro i j _
  have self : recolor (recolor c (a,b) i j) (v,u) (c v) (c u) = recolor c (a,b) i j := by
    have h := recolor_self (recolor c (a,b) i j) (v,u)
    simpa only [recolor_else c (a,b) i j v hav.symm hbv.symm,
      recolor_else c (a,b) i j u hau.symm hbu.symm] using h
  simp only [T, Pi.neg_apply, residue, self]
  exact edge_sep (hx.old.mem _) hav hau hbv hbu H

end MinRes
end
