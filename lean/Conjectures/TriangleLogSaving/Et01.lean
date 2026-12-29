import Mathlib

set_option maxHeartbeats 1400000 in
private theorem splitRing : (open scoped Classical in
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
let isPP := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => c e.1.1 = 1 ∧ c e.1.2 = 1
let isNN := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => c e.1.1 = -1 ∧ c e.1.2 = -1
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
let inside := fun P : (Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ)))) => loose P ∧ ∀ r ∈ P, edges12 r ⊆ H
let valid := fun t : (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => (∀ i, t i ∈ H) ∧
 c (t 0).1.1 = 1 ∧ c (t 0).1.2 = -1 ∧ isPP (t 1) ∧
 c (t 2).1.1 = -1 ∧ c (t 2).1.2 = 1 ∧ sr (t 0) = sr (t 1) ∧ sc (t 1) = sc (t 2)
let used := fun t : (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image t
let fam := fun X : Finset (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => (∀ t ∈ X, valid t) ∧
 ∀ t ∈ X, ∀ u ∈ X, t ≠ u → Disjoint (used t) (used u)
let arrow := fun t u : (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => sr (t 1) ≠ sr (u 1) ∧ sc (t 1) ≠ sc (u 1) ∧
 sr (t 2) ≠ sr (u 2) ∧ sc (t 0) ≠ sc (u 0) ∧
 ∃ e ∈ H, isNN e ∧ sr e = sr (t 2) ∧ sc e = sc (u 0)
let blocks := fun X Y : Finset (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => ∀ t ∈ X, ∀ u ∈ X, ∀ v ∈ X,
 arrow t u → arrow u v → arrow v t → t ∈ Y ∨ u ∈ Y ∨ v ∈ Y
∀ r, ring12 r → edges12 r ⊆ H → ∃ T, fam T ∧ (∀ t ∈ T, used t ⊆ core r) ∧
 ∃ t ∈ T, ∃ u ∈ T, ∃ v ∈ T, arrow t u ∧ arrow u v ∧ arrow v t) := by
  classical
  intro n _ _ L m J E c sig sr sc pos neg allowed isPP isNN walk12 ring12 edges12 pack12
    core loose H _ inside valid used fam arrow blocks r hr hH
  obtain ⟨hw,hinj,hinc⟩ := hr
  let I := fun (i : Fin 3) (j : ℕ) => (⟨(4*i.val+11+j) % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12)
  let R := fun k : Fin 12 => (⟨((k+1).val/2) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6)
  let C := fun k : Fin 12 => (⟨(k.val/2) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6)
  let ev := fun i : Fin 6 => (⟨2*i.val, by omega⟩ : Fin 12)
  let t := fun (i j : Fin 3) => r (I i j.val)
  have hr (k : Fin 12) : sr (r k) = sr (r (ev (R k))) := by
    have h := (hw k).2.2.2
    by_cases hk : k.val % 2 = 0
    · have hk' : ev (R k) = k := by apply Fin.ext; simp only [ev,R,Fin.val_add,Fin.val_one]; omega
      rw [hk']
    · have hk' : ev (R k) = k + 1 := by apply Fin.ext; simp only [ev,R,Fin.val_add,Fin.val_one]; omega
      rw [ite_eq_right hk] at h
      rw [hk']
      exact h
  have hc (k : Fin 12) : sc (r k) = sc (r (ev (C k))) := by
    have h := (hw (ev (C k))).2.2.2
    have hk : (ev (C k)).val % 2 = 0 := by simp [ev]
    rw [ite_eq_left hk] at h
    by_cases hx : k.val % 2 = 0
    · have hx' : ev (C k) = k := by apply Fin.ext; simp only [ev,C]; omega
      rw [hx']
    · have hx' : ev (C k) + 1 = k := by apply Fin.ext; simp only [ev,C,Fin.val_add,Fin.val_one]; omega
      rw [hx'] at h
      exact h.symm
  have row (i j : Fin 12) : sr (r i) = sr (r j) ↔ R i = R j := by
    rw [hr i, hr j]
    exact hinj.eq_iff
  have col (i j : Fin 12) : sc (r i) = sc (r j) ↔ C i = C j := by
    rw [hc i, hc j]
    exact hinc.eq_iff
  have hmem (k : Fin 12) : r k ∈ edges12 r := Finset.mem_image_of_mem r (Finset.mem_univ k)
  have hl (i : Fin 3) : c (t i 0).1.1 = 1 ∧ c (t i 0).1.2 = -1 ∧ isPP (t i 1) ∧
      c (t i 2).1.1 = -1 ∧ c (t i 2).1.2 = 1 ∧ isNN (r (I i 3)) := by
    have h (j : ℕ) := (hw (I i j)).2
    have a := h 0
    have b := h 1
    have d := h 2
    have e := h 3
    have h0 : (I i 0).val % 4 = 3 := by simp only [I]; omega
    have h1 : (I i 1).val % 4 = 0 := by simp only [I]; omega
    have h2 : (I i 2).val % 4 = 1 := by simp only [I]; omega
    have h3 : (I i 3).val % 4 = 2 := by simp only [I]; omega
    simp only [h0,h1,h2,h3, Nat.reduceEqDiff, Nat.reduceLT, or_true, true_or,
      or_self, ite_true, ite_false] at a b d e
    exact ⟨a.1.1, a.2.1.1, ⟨b.1.1, b.2.1.1⟩, d.1.1, d.2.1.1, e.1.1, e.2.1.1⟩
  have hv (i : Fin 3) : valid (t i) := by
    obtain ⟨a,b,d,e,f,_⟩ := hl i
    refine ⟨fun j => hH (hmem _),a,b,d,e,f,(row _ _).mpr ?_,(col _ _).mpr ?_⟩
    all_goals fin_cases i <;> simp only [I,R,C,Fin.ext_iff,Fin.val_add,Fin.val_one] <;> decide
  have hrn : ∀ i l j k : Fin 3, i ≠ l → R (I i j.val) ≠ R (I l k.val) := by
    unfold I R
    decide
  have hcn : ∀ i l j k : Fin 3, i ≠ l → C (I i j.val) ≠ C (I l k.val) := by
    unfold I C
    decide
  have har (i : Fin 3) : arrow (t i) (t (i+1)) := by
    have hi : i ≠ i+1 := by fin_cases i <;> decide
    refine ⟨(row _ _).not.mpr (hrn i _ 1 1 hi), (col _ _).not.mpr (hcn i _ 1 1 hi),
      (row _ _).not.mpr (hrn i _ 2 2 hi), (col _ _).not.mpr (hcn i _ 0 0 hi),
      r (I i 3), hH (hmem _), (hl i).2.2.2.2.2, (row _ _).mpr ?_, (col _ _).mpr ?_⟩
    all_goals fin_cases i <;> simp only [I,R,C,Fin.ext_iff,Fin.val_add,Fin.val_one] <;> decide
  have ht (i : Fin 3) : t i ∈ Finset.univ.image t := Finset.mem_image_of_mem t (Finset.mem_univ i)
  refine ⟨Finset.univ.image t, ⟨?_,?_⟩, ?_, t 0, ht 0, t 1, ht 1, t 2, ht 2, har 0, har 1, har 2⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hv i
  · intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.disjoint_left.mpr
    intro z hz hw'
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp hw'
    exact hrn i l j k (fun h => hab (congrArg t h)) ((row _ _).mp (congrArg sr he.symm))
  · intro a ha z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a,_,d,_,f,_⟩ := hl i
    refine Finset.mem_filter.mpr ⟨hmem (I i j.val), ?_⟩
    fin_cases j
    · exact Or.inl a
    · exact Or.inl d.1
    · exact Or.inr f

set_option maxHeartbeats 1400000 in
private theorem sixInj {α : Type} (x : Fin 6 → α) (p : α → Prop)
    (a : x 0 ≠ x 2) (b : x 2 ≠ x 4) (c : x 4 ≠ x 0)
    (d : x 1 ≠ x 3) (e : x 3 ≠ x 5) (f : x 5 ≠ x 1)
    (g : ¬ p (x 0)) (h : ¬ p (x 2)) (i : ¬ p (x 4))
    (j : p (x 1)) (k : p (x 3)) (l : p (x 5)) : Function.Injective x := by
  intro u v he
  have hu : ∀ w : Fin 6, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 := by decide
  have hv := hu v
  specialize hu u
  grind

set_option maxHeartbeats 1400000 in
private theorem joinRing : (open scoped Classical in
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
let isPP := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => c e.1.1 = 1 ∧ c e.1.2 = 1
let isNN := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => c e.1.1 = -1 ∧ c e.1.2 = -1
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
let inside := fun P : (Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ)))) => loose P ∧ ∀ r ∈ P, edges12 r ⊆ H
let valid := fun t : (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => (∀ i, t i ∈ H) ∧
 c (t 0).1.1 = 1 ∧ c (t 0).1.2 = -1 ∧ isPP (t 1) ∧
 c (t 2).1.1 = -1 ∧ c (t 2).1.2 = 1 ∧ sr (t 0) = sr (t 1) ∧ sc (t 1) = sc (t 2)
let used := fun t : (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image t
let fam := fun X : Finset (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => (∀ t ∈ X, valid t) ∧
 ∀ t ∈ X, ∀ u ∈ X, t ≠ u → Disjoint (used t) (used u)
let arrow := fun t u : (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => sr (t 1) ≠ sr (u 1) ∧ sc (t 1) ≠ sc (u 1) ∧
 sr (t 2) ≠ sr (u 2) ∧ sc (t 0) ≠ sc (u 0) ∧
 ∃ e ∈ H, isNN e ∧ sr e = sr (t 2) ∧ sc e = sc (u 0)
let blocks := fun X Y : Finset (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => ∀ t ∈ X, ∀ u ∈ X, ∀ v ∈ X,
 arrow t u → arrow u v → arrow v t → t ∈ Y ∨ u ∈ Y ∨ v ∈ Y
∀ t u v, valid t → valid u → valid v → arrow t u → arrow u v → arrow v t →
 ∃ r, ring12 r ∧ edges12 r ⊆ H ∧ (core r).Nonempty ∧ core r ⊆ used t ∪ used u ∪ used v) := by
  classical
  intro n _ _ L m J E c sig sr sc pos neg allowed isPP isNN walk12 ring12 edges12 pack12
    core loose H hH inside valid used fam arrow blocks t u v ht hu hv htu huv hvt
  obtain ⟨a,b,d,e,X,hX,Xn,Xr,Xc⟩ := htu
  obtain ⟨a',b',d',e',Y,hY,Yn,Yr,Yc⟩ := huv
  obtain ⟨a'',b'',d'',e'',Z,hZ,Zn,Zr,Zc⟩ := hvt
  obtain ⟨tH,t0,t0',⟨t1,t1'⟩,t2,t2',tr,tc⟩ := ht
  obtain ⟨uH,u0,u0',⟨u1,u1'⟩,u2,u2',ur,uc⟩ := hu
  obtain ⟨vH,v0,v0',⟨v1,v1'⟩,v2,v2',vr,vc⟩ := hv
  let r := ![t 1,t 2,X,u 0,u 1,u 2,Y,v 0,v 1,v 2,Z,t 0]
  have aux (z) (h : pos z ∨ neg z) :
      (c z = 1 → pos z) ∧ (c z = -1 → neg z) := by
    have hne : (1:ℝ) ≠ -1 := by norm_num
    rcases h with h|h
    · exact ⟨fun _ => h, fun h' => (hne (h.1.symm.trans h')).elim⟩
    · exact ⟨fun h' => (hne (h'.symm.trans h.1)).elim, fun _ => h⟩
  have rows (w) (h : w ∈ H) := aux w.1.1 (hH w h).2.2.2.1
  have cols (w) (h : w ∈ H) := aux w.1.2 (hH w h).2.2.2.2
  have ns {z} (hp : pos z) : sig z ≠ {1} := by
    obtain ⟨_,i,j,hi,_,_,h⟩ := hp
    intro he
    have hm : i ∈ sig z := by rw [h]; simp
    exact hi.ne_one (Finset.mem_singleton.mp (he ▸ hm))
  refine ⟨r, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hH _ (tH 1), (rows _ (tH 1)).1 t1, (cols _ (tH 1)).1 t1', tc⟩
    · exact ⟨hH _ (tH 2), (rows _ (tH 2)).2 t2, (cols _ (tH 2)).1 t2', Xr.symm⟩
    · exact ⟨hH _ hX, (rows _ hX).2 Xn.1, (cols _ hX).2 Xn.2, Xc⟩
    · exact ⟨hH _ (uH 0), (rows _ (uH 0)).1 u0, (cols _ (uH 0)).2 u0', ur⟩
    · exact ⟨hH _ (uH 1), (rows _ (uH 1)).1 u1, (cols _ (uH 1)).1 u1', uc⟩
    · exact ⟨hH _ (uH 2), (rows _ (uH 2)).2 u2, (cols _ (uH 2)).1 u2', Yr.symm⟩
    · exact ⟨hH _ hY, (rows _ hY).2 Yn.1, (cols _ hY).2 Yn.2, Yc⟩
    · exact ⟨hH _ (vH 0), (rows _ (vH 0)).1 v0, (cols _ (vH 0)).2 v0', vr⟩
    · exact ⟨hH _ (vH 1), (rows _ (vH 1)).1 v1, (cols _ (vH 1)).1 v1', vc⟩
    · exact ⟨hH _ (vH 2), (rows _ (vH 2)).2 v2, (cols _ (vH 2)).1 v2', Zr.symm⟩
    · exact ⟨hH _ hZ, (rows _ hZ).2 Zn.1, (cols _ hZ).2 Zn.2, Zc⟩
    · exact ⟨hH _ (tH 0), (rows _ (tH 0)).1 t0, (cols _ (tH 0)).2 t0', tr⟩
  · refine sixInj _ (fun w => w.2 = {1}) a a' a'' ?_ ?_ ?_
      (ns ((rows _ (tH 1)).1 t1)) (ns ((rows _ (uH 1)).1 u1)) (ns ((rows _ (vH 1)).1 v1))
      ((rows _ hX).2 Xn.1).2 ((rows _ hY).2 Yn.1).2 ((rows _ hZ).2 Zn.1).2
    · change sr X ≠ sr Y
      rwa [Xr,Yr]
    · change sr Y ≠ sr Z
      rwa [Yr,Zr]
    · change sr Z ≠ sr X
      rwa [Zr,Xr]
  · refine sixInj _ (fun w => w.2 = {1}) b b' b'' ?_ ?_ ?_
      (ns ((cols _ (tH 1)).1 t1')) (ns ((cols _ (uH 1)).1 u1')) (ns ((cols _ (vH 1)).1 v1'))
      ((cols _ hX).2 Xn.2).2 ((cols _ hY).2 Yn.2).2 ((cols _ hZ).2 Zn.2).2
    · change sc X ≠ sc Y
      rwa [Xc,Yc]
    · change sc Y ≠ sc Z
      rwa [Yc,Zc]
    · change sc Z ≠ sc X
      rwa [Zc,Xc]
  · intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    fin_cases i
    · exact tH 1
    · exact tH 2
    · exact hX
    · exact uH 0
    · exact uH 1
    · exact uH 2
    · exact hY
    · exact vH 0
    · exact vH 1
    · exact vH 2
    · exact hZ
    · exact tH 0
  · exact ⟨t 1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨0, Finset.mem_univ _, rfl⟩, Or.inl t1⟩⟩
  · intro w hw
    obtain ⟨hw,hc⟩ := Finset.mem_filter.mp hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    have bad (z) (hz : isNN z) (h : c z.1.1 = 1 ∨ c z.1.2 = 1) : False := by
      rw [hz.1,hz.2] at h
      norm_num at h
    have ht (j) : t j ∈ used t ∪ used u ∪ used v := Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    have hu (j) : u j ∈ used t ∪ used u ∪ used v := Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    have hv (j) : v j ∈ used t ∪ used u ∪ used v := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    fin_cases i
    · exact ht 1
    · exact ht 2
    · exact (bad X Xn hc).elim
    · exact hu 0
    · exact hu 1
    · exact hu 2
    · exact (bad Y Yn hc).elim
    · exact hv 0
    · exact hv 1
    · exact hv 2
    · exact (bad Z Zn hc).elim
    · exact ht 0

set_option maxHeartbeats 1800000 in
theorem Conjectures.TriangleLogSaving.Et01 : (open scoped Classical in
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
let isPP := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => c e.1.1 = 1 ∧ c e.1.2 = 1
let isNN := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => c e.1.1 = -1 ∧ c e.1.2 = -1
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
let inside := fun P : (Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ)))) => loose P ∧ ∀ r ∈ P, edges12 r ⊆ H
let valid := fun t : (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => (∀ i, t i ∈ H) ∧
 c (t 0).1.1 = 1 ∧ c (t 0).1.2 = -1 ∧ isPP (t 1) ∧
 c (t 2).1.1 = -1 ∧ c (t 2).1.2 = 1 ∧ sr (t 0) = sr (t 1) ∧ sc (t 1) = sc (t 2)
let used := fun t : (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image t
let fam := fun X : Finset (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => (∀ t ∈ X, valid t) ∧
 ∀ t ∈ X, ∀ u ∈ X, t ≠ u → Disjoint (used t) (used u)
let arrow := fun t u : (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => sr (t 1) ≠ sr (u 1) ∧ sc (t 1) ≠ sc (u 1) ∧
 sr (t 2) ≠ sr (u 2) ∧ sc (t 0) ≠ sc (u 0) ∧
 ∃ e ∈ H, isNN e ∧ sr e = sr (t 2) ∧ sc e = sc (u 0)
let blocks := fun X Y : Finset (Fin 3 → ((ℕ × ℕ) × (ℕ × ℕ))) => ∀ t ∈ X, ∀ u ∈ X, ∀ v ∈ X,
 arrow t u → arrow u v → arrow v t → t ∈ Y ∨ u ∈ Y ∨ v ∈ Y
∀ P, inside P → (∀ Q, inside Q → Q.card ≤ P.card) →
 (∃ X, fam X ∧ ∀ Y, Y ⊆ X → blocks X Y → P.card ≤ Y.card) ∧
 ∀ X, fam X → ∃ Y, Y ⊆ X ∧ blocks X Y ∧ Y.card ≤ 3 * P.card) := by
  classical
  intro n hn he L m J E c sig sr sc pos neg allowed isPP isNN walk12 ring12 edges12 pack12 core loose H hH inside valid used fam arrow blocks
  have splitRing := splitRing n hn he H hH
  have joinRing := joinRing n hn he H hH
  intro P hp hm
  let E₁ := (ℕ × ℕ) × (ℕ × ℕ)
  let T := Fin 3 → E₁
  let W := Fin 12 → E₁
  have ne (t : T) : (used t).Nonempty := ⟨t 0,Finset.mem_image_of_mem t (Finset.mem_univ 0)⟩
  constructor
  · have hext (r : W) : ∃ S, r ∈ P → fam S ∧ (∀ t ∈ S, used t ⊆ core r) ∧
        ∃ t ∈ S, ∃ u ∈ S, ∃ v ∈ S, arrow t u ∧ arrow u v ∧ arrow v t := by
      by_cases h : r ∈ P
      · obtain ⟨S,hs⟩ := splitRing r (hp.1.1 r h) (hp.2 r h)
        exact ⟨S,fun _ => hs⟩
      exact ⟨∅,fun h' => (h h').elim⟩
    choose S hS using hext
    let X := P.biUnion S
    have sep (r) (hr : r ∈ P) (s) (hs : s ∈ P) (h : r ≠ s) (t) (ht : t ∈ S r)
        (u) (hu : u ∈ S s) : Disjoint (used t) (used u) :=
      (hp.1.2 r hr s hs h).mono ((hS r hr).2.1 t ht) ((hS s hs).2.1 u hu)
    refine ⟨X,⟨?_,?_⟩,?_⟩
    · intro t ht
      obtain ⟨r,hr,h⟩ := Finset.mem_biUnion.mp ht
      exact (hS r hr).1.1 t h
    · intro t ht u hu hne
      obtain ⟨r,hr,h⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨s,hs,k⟩ := Finset.mem_biUnion.mp hu
      by_cases e : r = s
      · subst s
        exact (hS r hr).1.2 t h u k hne
      exact sep r hr s hs e t h u k
    intro Y _ hy
    have pick (r : W) : ∃ t : T, r ∈ P → t ∈ S r ∧ t ∈ Y := by
      by_cases hr : r ∈ P
      · obtain ⟨t,ht,u,hu,v,hv,h₁,h₂,h₃⟩ := (hS r hr).2.2
        have sub : S r ⊆ X := Finset.subset_biUnion_of_mem S hr
        rcases hy t (sub ht) u (sub hu) v (sub hv) h₁ h₂ h₃ with a|a|a
        · exact ⟨t,fun _ => ⟨ht,a⟩⟩
        · exact ⟨u,fun _ => ⟨hu,a⟩⟩
        exact ⟨v,fun _ => ⟨hv,a⟩⟩
      exact ⟨default,fun h => (hr h).elim⟩
    choose g hg using pick
    refine Finset.card_le_card_of_injOn g (fun r hr => (hg r hr).2) ?_
    intro r hr s hs e
    by_contra h
    have d := sep r hr s hs h (g r) (hg r hr).1 (g s) (hg s hs).1
    rw [e] at d
    obtain ⟨a,ha⟩ := ne (g s)
    exact Finset.disjoint_left.mp d ha ha
  have greed (X : Finset T) (hx : fam X) :
      ∃ Y, Y ⊆ X ∧ blocks X Y ∧ ∃ Q, inside Q ∧ (∀ r ∈ Q, core r ⊆ X.biUnion used) ∧
        Y.card ≤ 3 * Q.card := by
    induction X using Finset.strongInductionOn with
    | _ X ih =>
      by_cases h : blocks X ∅
      · refine ⟨∅,Finset.empty_subset _,h,∅,?_⟩
        simp [inside,loose]
      unfold blocks at h
      push Not at h
      obtain ⟨t,ht,u,hu,v,hv,a,b,d,_⟩ := h
      obtain ⟨r,hr,hrH,hrn,hsub⟩ := joinRing t u v (hx.1 _ ht) (hx.1 _ hu) (hx.1 _ hv) a b d
      let B : Finset T := {t,u,v}
      have hb : B ⊆ X := by
        intro z hz
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl <;> assumption
      let Z := X \ B
      have hz : Z ⊆ X := Finset.sdiff_subset
      have hlt : Z ⊂ X := ⟨hz,fun k => (Finset.mem_sdiff.mp (k ht)).2 (by simp [B])⟩
      have hzf : fam Z := ⟨fun x h => hx.1 x (hz h),fun x h y k => hx.2 x (hz h) y (hz k)⟩
      obtain ⟨Y,hy,hblk,Q,hq,hcore,hsize⟩ := ih Z hlt hzf
      have dis (s) (hs : s ∈ Q) : Disjoint (core r) (core s) := by
        refine Finset.disjoint_left.mpr ?_
        intro e her hes
        obtain ⟨w,hw,hew⟩ := Finset.mem_biUnion.mp (hcore s hs hes)
        have no (z) (hzb : z ∈ B) (hez : e ∈ used z) : False :=
          Finset.disjoint_left.mp (hx.2 z (hb hzb) w (hz hw)
            (fun heq => (Finset.mem_sdiff.mp hw).2 (heq ▸ hzb))) hez hew
        rcases Finset.mem_union.mp (hsub her) with h|h
        · rcases Finset.mem_union.mp h with h|h
          · exact no t (by simp [B]) h
          exact no u (by simp [B]) h
        exact no v (by simp [B]) h
      have hrq : r ∉ Q := by
        intro h
        obtain ⟨e,he⟩ := hrn
        exact Finset.disjoint_left.mp (dis r h) he he
      refine ⟨B ∪ Y,Finset.union_subset hb (hy.trans hz),?_,insert r Q,⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
      · intro x h1 y h2 z h3 h4 h5 h6
        by_cases k1 : x ∈ B
        · exact .inl (Finset.mem_union_left _ k1)
        by_cases k2 : y ∈ B
        · exact .inr (.inl (Finset.mem_union_left _ k2))
        by_cases k3 : z ∈ B
        · exact .inr (.inr (Finset.mem_union_left _ k3))
        rcases hblk x (Finset.mem_sdiff.mpr ⟨h1,k1⟩) y (Finset.mem_sdiff.mpr ⟨h2,k2⟩)
          z (Finset.mem_sdiff.mpr ⟨h3,k3⟩) h4 h5 h6 with h|h|h
        · exact .inl (Finset.mem_union_right _ h)
        · exact .inr (.inl (Finset.mem_union_right _ h))
        exact .inr (.inr (Finset.mem_union_right _ h))
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl|k
        · exact hr
        exact hq.1.1 s k
      · intro s hs w hw hne
        rcases Finset.mem_insert.mp hs with h|h <;> rcases Finset.mem_insert.mp hw with k|k
        · exact (hne (h.trans k.symm)).elim
        · rw [h]; exact dis w k
        · rw [k]; exact (dis s h).symm
        exact hq.1.2 s h w k hne
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl|k
        · exact hrH
        exact hq.2 s k
      · intro s hs
        rcases Finset.mem_insert.mp hs with h|k
        · rw [h]
          exact hsub.trans (Finset.union_subset (Finset.union_subset
            (Finset.subset_biUnion_of_mem used ht) (Finset.subset_biUnion_of_mem used hu))
            (Finset.subset_biUnion_of_mem used hv))
        intro e he
        obtain ⟨w,hw,k⟩ := Finset.mem_biUnion.mp (hcore s k he)
        exact Finset.mem_biUnion.mpr ⟨w,hz hw,k⟩
      · rw [Finset.card_insert_of_notMem hrq]
        have hb3 : B.card ≤ 3 := by
          have h1 := Finset.card_insert_le t ({u,v} : Finset T)
          have h2 := Finset.card_insert_le u ({v} : Finset T)
          rw [Finset.card_singleton] at h2
          unfold B
          omega
        have := Finset.card_union_le B Y
        omega
  intro X hx
  obtain ⟨Y,hy,hb,Q,hq,_,h⟩ := greed X hx
  exact ⟨Y,hy,hb,h.trans (Nat.mul_le_mul_left 3 (hm Q hq))⟩
