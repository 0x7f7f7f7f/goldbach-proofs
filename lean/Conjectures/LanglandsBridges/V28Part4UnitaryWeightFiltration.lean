import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

set_option maxHeartbeats 4000000 in

theorem Conjectures.LanglandsBridges.V28Part4UnitaryWeightFiltration : (by
  classical
  exact
    ∀ (F K I : Type) [Field F] [CommRing K] [Algebra F K]
      [Fintype I] (bar : K ≃ₐ[F] K) (t eps : K)
      (p : I ≃ I) (e : I → K) (w : I → ℤ) (d : ℕ),
      (∀ x, bar (bar x) = x) →
      t + bar t = 1 →
      eps * eps = 1 →
      (∀ i, p (p i) = i ∧ e i * e i = 1 ∧ bar (e i) = e i ∧ e (p i) = eps * e i) →
      (∀ i j, w i + w (p i) = w j + w (p j)) →
      (∀ i j, w i - w j ≤ (d : ℤ)) →
      let M := Matrix I I K
      let adj := fun a : M =>
        Matrix.of fun i j => e i * e j * bar (a (p j) (p i))
      let D := fun r : ℕ => {a : M | ∀ i j, w i - w j < (r : ℤ) → a i j = 0}
      let N := fun r : ℕ => {g : M | g - 1 ∈ D r ∧ adj g * g = 1}
      let L := fun r : ℕ => {a : M |
        adj a + a = 0 ∧ ∀ i j, w i - w j ≠ (r : ℤ) → a i j = 0}
      let layer := fun (r : ℕ) (g : M) => Matrix.of fun i j =>
        if w i - w j = (r : ℤ) then g i j else 0
      let correct := fun g : M => g * (1 - t • (adj g * g - 1))
      let sectionAt := fun a : M => (correct^[d+1]) (1 + a)
      (∀ x y : M, adj (x*y) = adj y * adj x ∧ adj (adj x) = x) ∧
      (∀ a b : ℕ, ∀ x ∈ D a, ∀ y ∈ D b, x*y ∈ D (a+b)) ∧
      ∀ r : ℕ, 0 < r →
        (1 : M) ∈ N r ∧
        (∀ g ∈ N r, adj g ∈ N r ∧ g * adj g = 1 ∧ (g-1)^(d+1) = 0) ∧
        (∀ g ∈ N r, ∀ h ∈ N r, g*h ∈ N r) ∧
        (∀ s : ℕ, (r ≤ s → N s ⊆ N r ∧
          ∀ g ∈ N r, ∀ h ∈ N s, g*h*adj g ∈ N s)) ∧
        (∃ V : Submodule F M, (V : Set M) = L r) ∧
        (∀ g ∈ N r, layer r g ∈ L r ∧
          (layer r g = 0 ↔ g ∈ N (r+1)) ∧
          ∀ h ∈ N r, layer r (g*h) = layer r g + layer r h) ∧
        (∀ a ∈ L r, sectionAt a ∈ N r ∧ layer r (sectionAt a) = a) ∧
        (∀ g ∈ N r, ∃! z : ↥(L r) × ↥(N (r+1)),
          g = sectionAt z.1.val * z.2.val) ∧
        (d < r → N r = {(1 : M)})) := by
  classical
  intro F K I _ _ _ _ bar t eps p e w d hbar ht heps he hw hd M adj D N L layer correct sectionAt
  have ad_mul (x y : (Matrix I I K)) : adj (x*y) = adj y * adj x := by
    ext i j
    simp only [adj, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum]
    rw [← Equiv.sum_comp p (fun l => e i * e j * (bar (x (p j) l) * bar (y l (p i))))]
    apply Finset.sum_congr rfl
    intro l _
    calc
      _ = (e l * e l) * (e i * e j * (bar (x (p j) (p l)) * bar (y (p l) (p i)))) := by
        rw [(he l).2.1, one_mul]
      _ = _ := by ring
  have ad_inv (x : (Matrix I I K)) : adj (adj x) = x := by
    ext i j
    simp only [adj, Matrix.of_apply, map_mul, (he i).1, (he j).1, hbar]
    rw [(he (p i)).2.2.1, (he (p j)).2.2.1, (he i).2.2.2, (he j).2.2.2]
    calc
      _ = eps * eps * (e i * e i) * (e j * e j) * x i j := by ring
      _ = _ := by rw [heps, (he i).2.1, (he j).2.1, one_mul, one_mul, one_mul]
  have ad_one : adj (1 : Matrix I I K) = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [adj, (he i).2.1]
    · simp [adj, h, Ne.symm h]
  have ad_add (x y : (Matrix I I K)) : adj (x+y) = adj x + adj y := by
    ext
    simp [adj, mul_add]
  have ad_sub (x y : (Matrix I I K)) : adj (x-y) = adj x - adj y := by
    ext
    simp [adj, mul_sub]
  have ad_smul (c : K) (x : (Matrix I I K)) : adj (c • x) = bar c • adj x := by
    ext
    simp [adj, mul_left_comm]
  have dmono {a b : ℕ} (hab : a ≤ b) {x : (Matrix I I K)} (hx : x ∈ D b) : x ∈ D a :=
    fun i j hij => hx i j (by omega)
  have dz (a : ℕ) : (0 : (Matrix I I K)) ∈ D a := fun _ _ _ => rfl
  have do1 : (1 : (Matrix I I K)) ∈ D 0 := by
    intro i j hij
    exact Matrix.one_apply_ne (by rintro rfl; omega)
  have dadd {a : ℕ} {x y : (Matrix I I K)} (hx : x ∈ D a) (hy : y ∈ D a) : x+y ∈ D a := by
    intro i j hij
    rw [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  have dsub {a : ℕ} {x y : (Matrix I I K)} (hx : x ∈ D a) (hy : y ∈ D a) : x-y ∈ D a := by
    intro i j hij
    rw [Matrix.sub_apply, hx i j hij, hy i j hij, sub_self]
  have dscale {a : ℕ} (c : K) {x : (Matrix I I K)} (hx : x ∈ D a) : c • x ∈ D a := by
    intro i j hij
    rw [Matrix.smul_apply, hx i j hij, smul_zero]
  have dadj {a : ℕ} {x : (Matrix I I K)} (hx : x ∈ D a) : adj x ∈ D a := by
    intro i j hij
    have h := hw i j
    simp only [adj, Matrix.of_apply, hx (p j) (p i) (by omega), map_zero, mul_zero]
  have dmul (a b : ℕ) (x : (Matrix I I K)) (hx : x ∈ D a) (y : (Matrix I I K)) (hy : y ∈ D b) :
      x*y ∈ D (a+b) := by
    intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h : w i - w l < (a : ℤ)
    · rw [hx i l h, zero_mul]
    · rw [hy l j (by omega), mul_zero]
  have dvan {a : ℕ} (ha : d < a) {x : (Matrix I I K)} (hx : x ∈ D a) : x = 0 := by
    ext i j
    exact hx i j (lt_of_le_of_lt (hd i j) (by omega))
  have prod_sub (x y : (Matrix I I K)) : x * y - 1 = (x-1) + (y-1) + (x-1)*(y-1) := by
    noncomm_ring
  have unitary {g : (Matrix I I K)} (h : adj g * g = 1) : g * adj g = 1 :=
    mul_eq_one_comm.mp h
  refine ⟨fun x y => ⟨ad_mul x y, ad_inv x⟩, dmul, ?_⟩
  intro r hr
  have oneN : (1 : (Matrix I I K)) ∈ N r := ⟨by rw [sub_self]; exact dz _, by rw [ad_one, one_mul]⟩
  have adjN {g : (Matrix I I K)} (hg : g ∈ N r) : adj g ∈ N r := by
    have h := dadj hg.1
    rw [ad_sub, ad_one] at h
    exact ⟨h, by rw [ad_inv]; exact unitary hg.2⟩
  have nprod {g h : (Matrix I I K)} (hg : g ∈ N r) (hh : h ∈ N r) : g*h ∈ N r := by
    constructor
    · rw [prod_sub]
      exact dadd (dadd hg.1 hh.1) (dmono (Nat.le_add_right _ _) (dmul r r _ hg.1 _ hh.1))
    · rw [ad_mul, mul_assoc, ← mul_assoc (adj g), hg.2, one_mul, hh.2]
  have nil (g : (Matrix I I K)) (hg : g ∈ N r) : (g-1)^(d+1) = 0 := by
    have hp (m : ℕ) : (g-1)^m ∈ D m := by
      induction m with
      | zero => rw [pow_zero]; exact do1
      | succ m ih => rw [pow_succ]; exact dmul m 1 _ ih _ (dmono hr hg.1)
    exact dvan (Nat.lt_succ_self _) (hp _)
  have degree0 {g : (Matrix I I K)} (hg : g ∈ N r) : g ∈ D 0 := by
    simpa only [sub_add_cancel] using dadd (dmono (Nat.zero_le r) hg.1) do1
  have normal (s : ℕ) (rs : r ≤ s) : N s ⊆ N r ∧
      ∀ g ∈ N r, ∀ h ∈ N s, g*h*adj g ∈ N s := by
    have hsub : N s ⊆ N r := fun _ hg => ⟨dmono rs hg.1, hg.2⟩
    refine ⟨hsub, ?_⟩
    intro g hg h hh
    refine ⟨?_, (nprod (nprod hg (hsub hh)) (adjN hg)).2⟩
    have eq : g*h*adj g-1 = g*(h-1)*adj g := by rw [mul_sub, mul_one, sub_mul, unitary hg.2]
    rw [eq]
    simpa only [zero_add, add_zero] using
      dmul (0+s) 0 _ (dmul 0 s _ (degree0 hg) _ hh.1) _ (degree0 (adjN hg))
  have linear : ∃ V : Submodule F (Matrix I I K), (V : Set (Matrix I I K)) = L r := by
    refine ⟨{ carrier := L r, zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }, rfl⟩
    · intro x y hx hy
      constructor
      · rw [ad_add, add_add_add_comm, hx.1, hy.1, add_zero]
      · intro i j h
        rw [Matrix.add_apply, hx.2 i j h, hy.2 i j h, add_zero]
    · refine ⟨?_, fun _ _ _ => rfl⟩
      change adj (0 : Matrix I I K) + (0 : Matrix I I K) = 0
      ext
      simp [adj]
    · intro b x hx
      constructor
      · have ha : adj (b • x) = b • adj x := by
          rw [← IsScalarTower.algebraMap_smul K b x, ad_smul, AlgEquiv.commutes,
            IsScalarTower.algebraMap_smul]
        rw [ha, ← smul_add, hx.1, smul_zero]
      · intro i j h
        rw [Matrix.smul_apply, hx.2 i j h, smul_zero]
  have layer_add (x y : (Matrix I I K)) : layer r (x+y) = layer r x + layer r y := by
    ext i j
    by_cases h : w i - w j = (r : ℤ) <;> simp [layer, h]
  have layer_one : layer r (1 : Matrix I I K) = 0 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [layer, show (0 : ℤ) ≠ r by omega]
    · simp [layer, h]
  have layer_sub (x : (Matrix I I K)) : layer r (x-1) = layer r x := by
    simpa only [sub_add_cancel, layer_one, add_zero] using (layer_add (x-1) 1).symm
  have layer_next {x : (Matrix I I K)} (hx : x ∈ D (r+1)) : layer r x = 0 := by
    ext i j
    by_cases h : w i - w j = (r : ℤ)
    · simp [layer, h, hx i j (by omega)]
    · simp [layer, h]
  have layer_mul {x y : (Matrix I I K)} (hx : x-1 ∈ D r) (hy : y-1 ∈ D r) :
      layer r (x*y) = layer r x + layer r y := by
    rw [← layer_sub, prod_sub, layer_add, layer_add, layer_sub, layer_sub,
      layer_next (dmono (show r+1 ≤ r+r by omega) (dmul r r _ hx _ hy)), add_zero]
  have layer_ad (x : (Matrix I I K)) : adj (layer r x) = layer r (adj x) := by
    ext i j
    have heq : w (p j) - w (p i) = w i - w j := by have := hw i j; omega
    by_cases h : w i - w j = (r : ℤ) <;> simp [adj, layer, heq, h]
  have layer_ker {g : (Matrix I I K)} (hg : g ∈ N r) : layer r g = 0 ↔ g ∈ N (r+1) := by
    rw [← layer_sub]
    constructor
    · intro h
      refine ⟨?_, hg.2⟩
      intro i j hij
      by_cases heq : w i - w j = (r : ℤ)
      · simpa [layer, heq] using congrArg (fun x : (Matrix I I K) => x i j) h
      · exact hg.1 i j (by omega)
    · exact fun h => layer_next h.1
  have layer_mem {g : (Matrix I I K)} (hg : g ∈ N r) : layer r g ∈ L r := by
    constructor
    · rw [layer_ad, ← layer_mul (adjN hg).1 hg.1, hg.2, layer_one]
    · intro i j h
      simp [layer, h]
  -- Multiplying by the trace-one correction cancels the linear defect.
  have step {m : ℕ} (hm : r+1 ≤ m) {g : Matrix I I K} (hg : g-1 ∈ D r)
      (hdef : adj g * g - 1 ∈ D m) :
      correct g - 1 ∈ D r ∧ layer r (correct g) = layer r g ∧
      adj (correct g) * correct g - 1 ∈ D (m+1) := by
    let v := adj g * g - 1
    let u := (1 : Matrix I I K) - t • v
    have hu : u-1 ∈ D m := by
      have eu : u-1 = 0 - t • v := by unfold u; abel
      rw [eu]
      exact dsub (dz _) (dscale t hdef)
    have hur := dmono (show r ≤ m by omega) hu
    have ev : adj v = v := by
      unfold v
      rw [ad_sub, ad_mul, ad_inv, ad_one]
    have eu : adj u = 1 - bar t • v := by
      unfold u
      rw [ad_sub, ad_one, ad_smul, ev]
    change g*u - 1 ∈ D r ∧ layer r (g*u) = layer r g ∧ adj (g*u) * (g*u) - 1 ∈ D (m+1)
    refine ⟨?_, ?_, ?_⟩
    · rw [prod_sub]
      exact dadd (dadd hg hur) (dmono (Nat.le_add_right _ _) (dmul r r _ hg _ hur))
    · rw [layer_mul hg hur, ← layer_sub u, layer_next (dmono hm hu), add_zero]
    · have hv : v ∈ D m := hdef
      have eq : adj (g*u) * (g*u) - 1 =
          0 - (bar t • v) * v - ((t • v) - (bar t • v)*v) * (t • v) := by
        rw [ad_mul, eu, mul_assoc, ← mul_assoc (adj g), show adj g * g = 1 + v by
          unfold v; abel]
        have lin : t • v + bar t • v = v := by rw [← add_smul, ht, one_smul]
        have prod : ((1 : Matrix I I K) - bar t • v) * (1 + v) =
            1 + (t • v - (bar t • v) * v) := by
          rw [sub_mul, one_mul, mul_add, mul_one]
          exact (by rw [show t • v = v - bar t • v from eq_sub_of_add_eq lin]; abel)
        rw [← mul_assoc, prod]
        unfold u
        rw [mul_sub, mul_one, add_mul, one_mul]
        abel
      rw [eq]
      have hp := dmul m m _ (dscale (bar t) hv) _ hv
      exact dmono (show m+1 ≤ m+m by omega) (dsub (dsub (dz _) hp)
        (dmul m m _ (dsub (dscale t hv) (dmono (Nat.le_add_right _ _) hp)) _ (dscale t hv)))
  have lift (a : Matrix I I K) (ha : a ∈ L r) :
      sectionAt a ∈ N r ∧ layer r (sectionAt a) = a := by
    have da : a ∈ D r := fun i j hij => ha.2 i j (ne_of_lt hij)
    have la : layer r a = a := by
      ext i j
      by_cases hij : w i - w j = (r : ℤ)
      · exact ite_eq_left hij
      · exact (ite_eq_right hij).trans (ha.2 i j hij).symm
    have it (l : ℕ) :
        let g := (correct^[l]) (1 + a)
        g - 1 ∈ D r ∧ layer r g = a ∧ adj g * g - 1 ∈ D (r+1+l) := by
      induction l with
      | zero =>
        simp only [Function.iterate_zero_apply, Nat.add_zero]
        refine ⟨by rw [add_sub_cancel_left]; exact da, by rw [layer_add, layer_one, zero_add, la], ?_⟩
        rw [ad_add, ad_one, prod_sub, add_sub_cancel_left, add_sub_cancel_left, ha.1, zero_add]
        exact dmono (show r+1 ≤ r+r by omega) (dmul r r _ (dadj da) _ da)
      | succ l ih =>
        obtain ⟨a₁,a₂,a₃⟩ := step (Nat.le_add_right _ l) ih.1 ih.2.2
        rw [Function.iterate_succ_apply']
        exact ⟨a₁, a₂.trans ih.2.1, a₃⟩
    have v := it (d+1)
    exact ⟨⟨v.1, sub_eq_zero.mp (dvan (by omega : d < r+1+(d+1)) v.2.2)⟩, v.2.1⟩
  refine ⟨oneN, fun g hg => ⟨adjN hg, unitary hg.2, nil g hg⟩,
    fun _ hg _ hh => nprod hg hh, normal, linear,
    fun g hg => ⟨layer_mem hg, layer_ker hg, fun _ hh => layer_mul hg.1 hh.1⟩,
    lift, ?_, ?_⟩
  · intro g hg
    let a := layer r g
    have ha : a ∈ L r := layer_mem hg
    let u := sectionAt a
    obtain ⟨hu, lu⟩ := lift a ha
    have hnext : adj u * g ∈ N (r+1) := by
      apply (layer_ker (nprod (adjN hu) hg)).mp
      rw [layer_mul (adjN hu).1 hg.1, ← layer_ad]
      change adj (layer r (sectionAt a)) + a = 0
      rw [lu]
      exact ha.1
    refine ⟨(⟨a,ha⟩, ⟨adj u * g,hnext⟩), ?_, ?_⟩
    · change g = u * (adj u * g)
      rw [← mul_assoc, unitary hu.2, one_mul]
    · rintro ⟨⟨b,hb⟩,⟨v,hv⟩⟩ he
      change g = sectionAt b * v at he
      have hv' := (normal (r+1) (Nat.le_succ _)).1 hv
      have heq : a = b := by
        unfold a
        rw [he, layer_mul (lift b hb).1.1 hv'.1, (layer_ker hv').mpr hv, add_zero, (lift b hb).2]
      have ev : v = adj u * g := by
        rw [he, ← heq]
        change v = adj u * (u * v)
        rw [← mul_assoc, hu.2, one_mul]
      exact Prod.ext (Subtype.ext heq.symm) (Subtype.ext ev)
  · intro dr
    ext g
    exact ⟨fun hg => sub_eq_zero.mp (dvan dr hg.1), fun h => (show g = 1 from h).symm ▸ oneN⟩
