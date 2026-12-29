import Mathlib
import Conjectures.LanglandsBridges.TruncatedFrobeniusObstruction

namespace Hecke124

theorem component {I : Type} {X Y : I → Type} [∀ i, Zero (X i)] [∀ i, Zero (Y i)]
    (f : ∀ i, X i → Y i)
    (hf : Function.Bijective (fun x : ∀ i, X i => fun i => f i (x i)))
    (i : I) : Function.Bijective (f i) := by
  classical
  constructor
  · intro x y hxy
    have he : (Pi.single i x : ∀ i, X i) = Pi.single i y := by
      apply hf.1
      funext j
      by_cases hj : j = i
      · subst j
        simpa using hxy
      · simp [hj]
    simpa using congrFun he i
  · intro y
    obtain ⟨x,hx⟩ := hf.2 (Pi.single i y)
    exact ⟨x i, by simpa using congrFun hx i⟩

theorem slot {I : Type} {X Y : I → ℤ → Type}
    [∀ i j, Zero (X i j)] [∀ i j, Zero (Y i j)] (N : I → ℕ)
    (f : ∀ i j, X i j → Y i j)
    (hf : Function.Bijective (fun x : (i : I) → Fin (N i) → (j : ℤ) → X i j =>
      fun i a j => f i j (x i a j))) (i : I) (hi : 0 < N i) (j : ℤ) :
    Function.Bijective (f i j) := by
  have ha := component (X := fun l => Fin (N l) → (k : ℤ) → X l k)
    (Y := fun l => Fin (N l) → (k : ℤ) → Y l k)
    (fun l z a k => f l k (z a k)) hf i
  have hb := component (X := fun _ : Fin (N i) => (k : ℤ) → X i k)
    (Y := fun _ : Fin (N i) => (k : ℤ) → Y i k)
    (fun _ z k => f i k (z k)) ha ⟨0,hi⟩
  exact component (f i) hb j

theorem dimension {E : Type} [Field E] {n m : ℕ}
    {f : (Fin n → E) →ₗ[E] (Fin m → E)} (hf : Function.Bijective f) :
    n = m := by
  simpa using (LinearEquiv.ofBijective f hf).finrank_eq

theorem dimLe {E : Type} [Field E] [CharZero E] {n m d : ℕ}
    (b : (Fin n → E) →ₗ[E] (Fin m → E))
    (c : (Fin m → E) →ₗ[E] (Fin n → E))
    (hd : 0 < d) (h : ∀ y, c (b y) = (d : E) • y) : n ≤ m := by
  have hi : Function.Injective b := by
    intro x y hxy
    apply smul_right_injective (Fin n → E) (Nat.cast_ne_zero.mpr hd.ne' : (d:E) ≠ 0)
    change (d:E) • x = (d:E) • y
    rw [← h, ← h, hxy]
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem first : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (I P : Type)
      (A U X : I → Type) [∀ i, Fintype (A i)]
      (out : ∀ i, P → A i → P) (m : ∀ i, P → X i → ℕ)
      (gen : ∀ i, Set (U i)) (arrow : ∀ i, U i → U i → Prop)
      (r : ∀ i, A i → U i → ℤ → ℕ),
      let V := fun n : ℕ => Fin n → E
      let D := fun i a x j => V (r i a x j)
      let total := fun i p x u =>
        (a : A i) → Fin (m i (out i p a) x) → (j : ℤ) → D i a u j
      ∀ (f : ∀ i a u v j, D i a u j →ₗ[E] D i a v j),
        let lisse := fun i a =>
          (∀ u j, (j ≠ 0 → r i a u j = 0)) ∧
          (∀ u v, (arrow i u v → Function.Bijective (f i a u v 0)))
        let allL := ∀ i a, lisse i a
        let tensor := ∀ i (a : A i) (p : P),
          ∃ (p' : P) (d : ℕ), 0 < d ∧ ∀ x : X i,
            ∃ (b : V (m i p x) →ₗ[E] V (m i (out i p' a) x))
              (c : V (m i (out i p' a) x) →ₗ[E] V (m i p x)),
              ∀ y, c (b y) = (d : E) • y
        (∀ i u, ∃ v ∈ gen i, arrow i u v) →
        (∀ i a u, (u ∈ gen i → ∀ j, (j ≠ 0 → r i a u j = 0))) →
        (∀ i p x u v, (arrow i u v →
          Function.Bijective (fun z : total i p x u =>
            (fun a b j => f i a u v j (z a b j) : total i p x v)))) →
        (∀ i p a, ((∃ x, 0 < m i (out i p a) x) → lisse i a)) ∧
        (tensor → ∀ i, ((∃ p x, 0 < m i p x) → ∀ a, lisse i a)) ∧
        (tensor →
          ∀ (B : P → ℕ) (a b : P → ℤ → ℕ)
            (cmp : ∀ p j, V (a p j) →ₗ[E] V (b p j)),
            (∀ p, (0 < B p → ∀ i, ∃ x, 0 < m i p x)) →
            (∀ p, (B p = 0 → ∀ j, a p j = 0)) →
            (∃ p j, 0 < b p j) →
            (allL → ∀ p j, Function.Bijective (cmp p j)) →
            (((∃ p, 0 < B p) ↔ allL) ∧
             (allL ↔ (∀ p j, Function.Bijective (cmp p j))) ∧
             ((∃ p, 0 < B p) ↔ (∀ p j, Function.Bijective (cmp p j)))))) := by
  intro E _ _ I P A U X _ out m gen arrow r V D total f lisse allL tensor ha hg hf
  have detected (i : I) (p : P) (a : A i) (hex : ∃ x, 0 < m i (out i p a) x) :
      lisse i a := by
    obtain ⟨x,hx⟩ := hex
    have hb (u v : U i) (h : arrow i u v) (j : ℤ) :
        Function.Bijective (f i a u v j) :=
      slot (X := fun c => D i c u) (Y := fun c => D i c v)
        (fun c => m i (out i p c) x) (fun c z => f i c u v z)
        (hf i p x u v h) a hx j
    constructor
    · intro u j hj
      obtain ⟨v,hv,h⟩ := ha i u
      exact (dimension (f := f i a u v j) (hb u v h j)).trans (hg i a v hv j hj)
    · exact fun u v h => hb u v h 0
  have propagate (ht : tensor) (i : I) (hex : ∃ p x, 0 < m i p x) (a : A i) :
      lisse i a := by
    obtain ⟨p,x,hx⟩ := hex
    obtain ⟨p',d,hd,hs⟩ := ht i a p
    obtain ⟨b,c,hbc⟩ := hs x
    exact detected i p' a ⟨x, hx.trans_le (dimLe b c hd hbc)⟩
  refine ⟨detected, propagate, ?_⟩
  intro ht B a b cmp hB hzero hpos hcmp
  have h₁ : (∃ p, 0 < B p) → allL := by
    rintro ⟨p,hp⟩ i l
    exact propagate ht i ⟨p,hB p hp i⟩ l
  have h₂ : (∀ p j, Function.Bijective (cmp p j)) → ∃ p, 0 < B p := by
    intro h
    obtain ⟨p,j,hj⟩ := hpos
    refine ⟨p,Nat.pos_of_ne_zero ?_⟩
    intro hp
    have he := dimension (f := cmp p j) (h p j)
    exact hj.ne' (he.symm.trans (hzero p hp j))
  exact ⟨⟨h₁,h₂ ∘ hcmp⟩, ⟨hcmp,h₁ ∘ h₂⟩, ⟨hcmp ∘ h₁,h₂⟩⟩

end Hecke124

namespace Slope124

theorem bound (p e h c : ℕ) (f : ℕ → ℕ) (many : Prop) [Decidable many]
    (hp : 2 ≤ p) (he : 0 < e) (hf : ∀ z, z < h → p ≤ f z)
    (hd : e - 1 + ∑ z ∈ Finset.range h, (f z - 1) ≤ e*c)
    (hd' : many → e - 1 + ∑ z ∈ Finset.range h, (f z - 1) < e*c) :
    (1:ℚ) + (1 - 1 / (p:ℚ)) * ((∑ z ∈ Finset.range h, (f z:ℚ)) / (e:ℚ)) -
      (if many then 0 else 1/(e:ℚ)) ≤ (c:ℚ) := by
  let S := ∑ z ∈ Finset.range h, (f z - 1)
  let T := (1 - 1 / (p:ℚ)) * (∑ z ∈ Finset.range h, (f z:ℚ))
  have hep : 0 < (e:ℚ) := by exact_mod_cast he
  have hpp : 0 < (p:ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hsum : T ≤ (S:ℚ) := by
    dsimp only [S, T]
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro z hz
    have hzf := hf z (Finset.mem_range.mp hz)
    have hdiv : 1 ≤ (f z:ℚ) / p := (one_le_div hpp).mpr (by exact_mod_cast hzf)
    rw [Nat.cast_sub (by omega : 1 ≤ f z), Nat.cast_one, sub_mul, one_mul,
      one_div, inv_mul_eq_div]
    linarith
  have hrewrite (d : ℚ) : 1 + T/e - d/e = ((e:ℚ)+T-d)/e := by
    field_simp
  rw [← mul_div_assoc]
  change 1 + T/e - (if many then 0 else 1/(e:ℚ)) ≤ (c:ℚ)
  split
  · next hm =>
      have hn : e + S ≤ e*c := by
        have := hd' hm
        unfold S
        omega
      have hq : (e:ℚ) + S ≤ (e:ℚ)*c := by exact_mod_cast hn
      rw [← zero_div (e:ℚ), hrewrite, div_le_iff₀ hep]
      linarith
  · have hn : e + S ≤ e*c + 1 := by unfold S; omega
    have hq : (e:ℚ) + S ≤ (e:ℚ)*c + 1 := by exact_mod_cast hn
    rw [hrewrite, div_le_iff₀ hep]
    linarith

end Slope124

namespace Frob124

theorem divide {q n a d : ℕ} (hq : 3 ≤ q)
    (h : 2 + (q - 2) * n ≤ 2 * q * a * d) :
    1/(q:ℚ) + (1/2 - 1/(q:ℚ)) * (n:ℚ) ≤ (a:ℚ)*d := by
  have hq0 : 0 < (q:ℚ) := by exact_mod_cast (show 0 < q by omega)
  have h' := (Nat.cast_le (α := ℚ)).mpr h
  push_cast [Nat.cast_sub (show 2 ≤ q by omega)] at h'
  calc
    _ = (2 + ((q:ℚ)-2) * n) / (2*q) := by field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [h']

theorem bound : (by
  classical
  exact
          ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
            (I₀ : Type) [Fintype I₀] (i : I₀) (c : I₀ → ℕ),
            let M := (j : I₀) → Fin (c j) → k
            let F := fun x : M => fun j (b : Fin (c j)) =>
              ∑ h : Fin (c j), if p * h.val = b.val then (x j h) ^ p else 0
            ∀ L : Submodule k M,
              (∀ j, 2 ≤ c j) →
              2 * Module.finrank k ↥L = (∑ j, c j) →
              (fun (j : I₀) (b : Fin (c j)) => if b.val = 0 then (1 : k) else 0) ∈ L →
              (∀ x ∈ L, F x ∈ L) →
              let δ := Module.finrank k ↥(Submodule.span k {x : M | F x ∈ L}) -
                Module.finrank k ↥L
              0 < δ ∧ ∀ a : ℕ, 3 ≤ p^a →
                1/((p^a:ℕ):ℚ)+(1/2-1/((p^a:ℕ):ℚ))*(c i:ℚ) ≤ (a:ℚ)*δ) := by
  classical
  intro k _ _ p _ _ I₀ _ i c M F L hc hdim he hL δ
  have : Nonempty I₀ := ⟨i⟩
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hn (a : ℕ) (hq : 3 ≤ p^a) :
      2 + (p^a - 2) * c i ≤ 2 * p^a * a * δ := by
    exact (Conjectures.LanglandsBridges.TruncatedFrobeniusObstruction k
      (frobeniusEquiv k p) I₀ c p a L hp hq hc hdim he hL).2 i
  constructor
  · have h := hn 2 (by nlinarith)
    by_contra! h0
    rw [show δ = 0 by omega, mul_zero] at h
    omega
  · intro a hq
    exact divide hq (hn a hq)

end Frob124

namespace Mix124

theorem mix (many : Prop) [Decidable many] (q e : ℕ) (s : ℚ) (c : ℕ) (A : ℚ)
    (hq : 3 ≤ q) (h : 1 + s - (if many then 0 else 1/(e:ℚ)) ≤ (c:ℚ))
    (hz : 1/(q:ℚ) + (1/2 - 1/(q:ℚ))*c ≤ A) :
    let r : ℚ := 1/2 - 1/(q:ℚ)
    1/2 + r*s - (if many then 0 else r/(e:ℚ)) ≤ A := by
  intro r
  have hqr : (3:ℚ) ≤ q := by exact_mod_cast hq
  have hr : 0 ≤ r :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have hc := mul_le_mul_of_nonneg_left h hr
  have he : r * (if many then 0 else 1/(e:ℚ)) = (if many then 0 else r/(e:ℚ)) := by
    split <;> simp [div_eq_mul_inv]
  rw [mul_sub, he, mul_add, mul_one] at hc
  have eq : (1:ℚ)/2 = 1/(q:ℚ) + r := by unfold r; ring
  change 1/(q:ℚ) + r*c ≤ A at hz
  linarith only [hc, eq, hz]

end Mix124

theorem Conjectures.LanglandsBridges.HeckeLegExtensionAndWildBranchCriterion : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (I P : Type)
      (A U X : I → Type) [∀ i, Fintype (A i)]
      (out : ∀ i, P → A i → P) (m : ∀ i, P → X i → ℕ)
      (gen : ∀ i, Set (U i)) (arrow : ∀ i, U i → U i → Prop)
      (r : ∀ i, A i → U i → ℤ → ℕ),
      let V := fun n : ℕ => Fin n → E
      let D := fun i a x j => V (r i a x j)
      let total := fun i p x u =>
        (a : A i) → Fin (m i (out i p a) x) → (j : ℤ) → D i a u j
      ∀ (f : ∀ i a u v j, D i a u j →ₗ[E] D i a v j),
        let lisse := fun i a =>
          (∀ u j, (j ≠ 0 → r i a u j = 0)) ∧
          (∀ u v, (arrow i u v → Function.Bijective (f i a u v 0)))
        let allL := ∀ i a, lisse i a
        let tensor := ∀ i (a : A i) (p : P),
          ∃ (p' : P) (d : ℕ), 0 < d ∧ ∀ x : X i,
            ∃ (b : V (m i p x) →ₗ[E] V (m i (out i p' a) x))
              (c : V (m i (out i p' a) x) →ₗ[E] V (m i p x)),
              ∀ y, c (b y) = (d : E) • y
        (∀ i u, ∃ v ∈ gen i, arrow i u v) →
        (∀ i a u, (u ∈ gen i → ∀ j, (j ≠ 0 → r i a u j = 0))) →
        (∀ i p x u v, (arrow i u v →
          Function.Bijective (fun z : total i p x u =>
            (fun a b j => f i a u v j (z a b j) : total i p x v)))) →
        (∀ i p a, ((∃ x, 0 < m i (out i p a) x) → lisse i a)) ∧
        (tensor → ∀ i, ((∃ p x, 0 < m i p x) → ∀ a, lisse i a)) ∧
        (tensor →
          ∀ (B : P → ℕ) (a b : P → ℤ → ℕ)
            (cmp : ∀ p j, V (a p j) →ₗ[E] V (b p j)),
            (∀ p, (0 < B p → ∀ i, ∃ x, 0 < m i p x)) →
            (∀ p, (B p = 0 → ∀ j, a p j = 0)) →
            (∃ p j, 0 < b p j) →
            (allL → ∀ p j, Function.Bijective (cmp p j)) →
            (((∃ p, 0 < B p) ↔ allL) ∧
             (allL ↔ (∀ p j, Function.Bijective (cmp p j))) ∧
             ((∃ p, 0 < B p) ↔ (∀ p j, Function.Bijective (cmp p j))))) ∧
        (tensor → ∀ idx : I,
          ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
            (I₀ : Type) [Fintype I₀] (i : I₀) (c : I₀ → ℕ),
            let node := Fintype.card I₀ = 2 ∧ ∀ j, c j = 1
            let many := 2 ≤ Fintype.card I₀
            let M := (j : I₀) → Fin (c j) → k
            let F := fun x : M => fun j (b : Fin (c j)) =>
              ∑ h : Fin (c j), if p * h.val = b.val then (x j h) ^ p else 0
            ∀ L : Submodule k M,
              (node ∨ ∀ j, 2 ≤ c j) →
              2 * Module.finrank k ↥L = (∑ j, c j) →
              (fun (j : I₀) (b : Fin (c j)) => if b.val = 0 then (1 : k) else 0) ∈ L →
              (∀ x ∈ L, F x ∈ L) →
              let δ := Module.finrank k ↥(Submodule.span k {x : M | F x ∈ L}) -
                Module.finrank k ↥L
              ∀ (U₀ V₀ G W H Q : Type) [Group U₀] [TopologicalSpace U₀] [Group V₀] [Group G] [Group W] [Group H]
                (j : V₀ →* U₀) (b : G →* V₀) (w : W →* G) (ρ : V₀ →* H)
                (G₀ : Q → Type) [∀ q, Group (G₀ q)] [∀ q, Fintype (G₀ q)]
                (red : ∀ q, H →* G₀ q) (ht d : Q → ℕ) (r₀ : Q → ℕ → ℕ),
                let χ := fun q => (red q).comp (ρ.comp b)
                let e := fun q => Nat.card ↥((χ q).range)
                let wild := fun q => ∃ x : W, χ q (w x) ≠ 1
                let u := fun q => (∑ z ∈ Finset.range (ht q), (r₀ q z : ℚ)) / (e q : ℚ)
                let slope := (1 : ℚ) - 1 / (p : ℚ)
                (∀ x : H, ((∀ q, red q x = 1) → x = 1)) →
                ((∀ a, lisse idx a) → ∃ σ : U₀ →* H, σ.comp j = ρ ∧
                  ∀ q, IsOpen {x : U₀ | red q (σ x) = 1}) →
                (∀ q, (wild q ↔ 0 < ht q)) →
                (∀ q z, (z < ht q → p ≤ r₀ q z)) →
                (∀ q, d q = e q - 1 + ∑ z ∈ Finset.range (ht q), (r₀ q z - 1)) →
                (∀ q (σ : U₀ →* G₀ q), (IsOpen {x : U₀ | σ x = 1} → σ.comp (j.comp b) = χ q →
                  d q ≤ e q * c i ∧ (many → d q < e q * c i))) →
                let tame := ∀ x : W, ρ (b (w x)) = 1
                ((∃ a x, 0 < m idx a x) →
                  (∀ q, d q ≤ e q * c i ∧ (many → d q < e q * c i)) ∧
                  (node → tame) ∧
                  (∀ q, (wild q →
                    (many → 1 + slope * u q ≤ (c i : ℚ)) ∧
                    (∀ a : ℕ, (1 ≤ a → 3 ≤ p ^ a →
                      let h := (1 : ℚ) / 2 - 1 / ((p ^ a : ℕ) : ℚ)
                      (1 : ℚ) / 2 + h * slope * u q -
                        (if many then 0 else h / (e q : ℚ)) ≤ (a : ℚ) * δ)) ∧
                    0 < δ)) ∧
                  (¬ tame → 0 < δ)) ∧
                (node → ¬ tame → ∀ a x, m idx a x = 0))) := by
  classical
  intro E _ _ I P A U X _ out m gen arrow r V D total f lisse allL tensor hgen hr htot
  obtain ⟨h1,h2,h3⟩ := Hecke124.first E I P A U X out m gen arrow r f hgen hr htot
  refine ⟨h1,h2,h3,?_⟩
  intro htensor idx k _ _ p _ _ I₀ _ i c node many M F L hcase hdim hu hF δ
    U₀ V₀ G W H Q _ _ _ _ _ _ j b w ρ G₀ _ _ red ht d r₀ χ e wild u slope
    hsep hlift hw hmin hd hbd tame
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have liftBounds (hm : ∃ a x, 0 < m idx a x) (q : Q) :
      d q ≤ e q * c i ∧ (many → d q < e q * c i) := by
    obtain ⟨σ,hσ,hopen⟩ := hlift (h2 htensor idx hm)
    apply hbd q ((red q).comp σ) (hopen q)
    ext x
    change red q ((σ.comp j) (b x)) = red q (ρ (b x))
    rw [hσ]
  have atNode (hm : ∃ a x, 0 < m idx a x) (hnod : node) : tame := by
    intro x
    apply hsep
    intro q
    by_contra h
    have hh : 0 < ht q := (hw q).mp ⟨x,h⟩
    have hdq := (liftBounds hm q).2 (show many from hnod.1.ge)
    rw [hd q, hnod.2 i, mul_one] at hdq
    have hle := Finset.single_le_sum (f:=fun z=> r₀ q z - 1) (fun z _ => Nat.zero_le _)
      (Finset.mem_range.mpr hh : 0 ∈ Finset.range (ht q))
    have := hmin q 0 hh
    omega
  constructor
  · intro hm
    have hf (hnt : ¬ tame) := Frob124.bound k p I₀ i c L
      (hcase.resolve_left (fun n => hnt (atNode hm n))) hdim hu hF
    refine ⟨liftBounds hm, atNode hm, ?_, fun hnt => (hf hnt).1⟩
    intro q hqw
    have hnt : ¬tame := by
      intro htam
      obtain ⟨x,hx⟩ := hqw
      apply hx
      change red q (ρ (b (w x))) = 1
      rw [htam x,map_one]
    have he : 0 < e q := by unfold e; exact Nat.card_pos
    have hs : 1 + slope * u q - (if many then (0:ℚ) else 1/(e q:ℚ)) ≤ (c i:ℚ) :=
      Slope124.bound p (e q) (ht q) (c i) (r₀ q) many hp he (hmin q)
        (by rw [← hd q]; exact (liftBounds hm q).1)
        (by rw [← hd q]; exact (liftBounds hm q).2)
    refine ⟨fun hm' => by simpa [hm'] using hs,?_, (hf hnt).1⟩
    intro a _ ha h
    rw [mul_assoc h]
    exact Mix124.mix many (p^a) (e q) (slope * u q) (c i) ((a:ℚ)*δ) ha hs ((hf hnt).2 a ha)
  · intro hnode hnt a x
    by_contra h
    exact hnt (atNode ⟨a,x,Nat.pos_of_ne_zero h⟩ hnode)
