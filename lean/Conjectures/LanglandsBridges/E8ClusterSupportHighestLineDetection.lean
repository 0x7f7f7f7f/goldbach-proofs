import Mathlib

namespace ClusterDetection

variable {k : Type} [Field k] {ι : Type} [Fintype ι]

-- A matrix has order at least a if every entry does, including zero entries.
def above (a : ℤ) (A : Matrix ι ι (LaurentSeries k)) : Prop :=
  ∀ i j, (a : WithTop ℤ) ≤ (A i j).orderTop

theorem above_mul {a b : ℤ} {A B : Matrix ι ι (LaurentSeries k)}
    (ha : above a A) (hb : above b B) : above (a+b) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro n hn
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  rw [HahnSeries.orderTop_mul]
  rw [WithTop.coe_add] at hn
  exact hn.trans_le (add_le_add (ha i r) (hb r j))

theorem above_chain [DecidableEq ι] {h : ℕ} (a : ℤ)
    (P : Fin h → Matrix ι ι (LaurentSeries k)) (B : Matrix ι ι (LaurentSeries k))
    (hp : ∀ j, above a (P j)) (hb : above 0 B) :
    above (a * h) ((List.ofFn P).prod * B) := by
  induction h with
  | zero => simpa using hb
  | succ h ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, Nat.cast_succ, mul_add, mul_one, add_comm]
    exact above_mul (hp 0) (ih (fun i => P i.succ) (fun j => hp j.succ))

theorem mono_order {x : LaurentSeries k} (regular : ∀ i : ℤ, i < 0 → x.coeff i = 0)
    {n : ℤ} (hn : x.coeff n ≠ 0) : 0 ≤ n :=
  le_of_not_gt fun h => hn (regular _ h)

end ClusterDetection

namespace ClusterDetection

theorem ceiling_sum (s m : ℕ) (h : Fin s → ℕ) (hs : s = 1) (hm : ∑ j, h j = m) :
    3 * (2*m + 2 * ∑ j, (h j + 2) / 3) ≤ 8*m + 4 := by
  have hsum : 3 * (∑ j, (h j + 2) / 3) ≤ m + 2 := by
    calc
      _ = ∑ j, 3 * ((h j + 2) / 3) := Finset.mul_sum ..
      _ ≤ ∑ j, (h j + 2) := Finset.sum_le_sum fun j _ => by omega
      _ = _ := by simp [Finset.sum_add_distrib,hm,hs]
  omega

end ClusterDetection

theorem Conjectures.LanglandsBridges.E8ClusterSupportHighestLineDetection : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
      let F := LaurentSeries k
      let M := Matrix (Fin 248) (Fin 248) F
      let mono := fun z : ℤ => (HahnSeries.single z (1 : k) : F)
      let regular := fun y : F => ∀ i : ℤ, i < 0 → y.coeff i = 0
      let poles := fun (u : ℕ) (A : M) =>
        ∀ (i j : Fin 248) (l : ℤ), l < -(u : ℤ) → (A i j).coeff l = 0
      let pair := fun d : Fin 8 → ℤ =>
        ![2 * d 0 - d 1 - d 2 - d 4, 2 * d 1 - d 0, 2 * d 2 - d 0 - d 3,
          2 * d 3 - d 2, 2 * d 4 - d 0 - d 5, 2 * d 5 - d 4 - d 6]
      let test := fun (u h : ℕ) (d : Fin 8 → ℤ) (c : F) =>
        let a : Fin 6 → ℤ := pair d
        let b := 3 * a 0 + 2 * a 1 + 2 * a 2 + a 3 + 2 * a 4 + a 5
        regular c ∧ c.coeff 0 = 0 ∧ c.coeff 1 ≠ 0 ∧
        (∀ i, regular (mono (a i))) ∧ regular (c * mono (-b)) ∧
        ∃ (P : Fin h → M) (B U : M) (q : Fin 248 → ℤ),
          (∀ i, poles u (P i)) ∧ poles 0 B ∧
          (∀ i, U i i = 1) ∧ (∀ i j, j < i → U i j = 0) ∧
          q 0 = -d 7 ∧ q 1 = d 7 - d 6 ∧
          (List.ofFn P).prod * B = U * Matrix.diagonal (fun i => mono (q i))
      ∀ (E J T : Type) [Field E] [CharZero E] [Fintype J]
        [AddCommGroup T] [Module E T] (nu : Bool)
        (s : ℕ → ℕ) (h : ∀ m, Fin (s m) → ℕ)
        (Y : ℕ → Type) [∀ m, TopologicalSpace (Y m)]
        (Z : ∀ m, Set (Y m))
        (d : ∀ m, Y m → Fin (s m) → Fin 8 → ℤ) (a : ∀ m, Fin (s m) → F)
        (stalk : ∀ m, Y m → Type)
        (C R : ∀ m, Set (Y m) → Type)
        [∀ m U, AddCommGroup (C m U)] [∀ m U, Module E (C m U)]
        [∀ m U, AddCommGroup (R m U)] [∀ m U, Module E (R m U)],
        let P := fun m : ℕ => (Fin m → J) → T
        let D := fun m (y : Y m) => ∑ j, d m y j (if nu then 3 else 1)
        let B : ℕ → ℕ := fun m : ℕ => if nu then 2*m + 2*(∑ j, (h m j+2)/3) else 6*m
        let cut := fun m (t : ℝ) => {y : Y m | (D m y : ℝ) < t}
        let wgt : ℝ := if nu then 4 else 8
        let slope : ℝ := if nu then 4/3 else 2
        let col := fun (m : ℕ) (w : J → E) (x : T) (f : Fin m → J) =>
          (∏ i, w (f i)) • x
        ∀ (res : ∀ m U, P m →ₗ[E] C m U) (sup : ∀ m U, R m U →ₗ[E] P m),
          (∀ m : ℕ, 1 ≤ m →
            (∑ j, h m j) = m ∧ IsClosed (Z m) ∧
            (∀ y, y ∉ Z m → Subsingleton (stalk m y)) ∧
            (∀ y ∈ Z m, ∀ j,
              test (if nu then 2 else 3) (h m j) (d m y j) (a m j)) ∧
            (∀ t, IsOpen (cut m t)) ∧
            ∀ U : Set (Y m), IsOpen U →
              LinearMap.ker (res m U) = LinearMap.range (sup m U) ∧
              ((∀ y, y ∉ U → ∃ W : Set (Y m), IsOpen W ∧ y ∈ W ∧
                ∀ z ∈ W, Subsingleton (stalk m z)) → Subsingleton (R m U))) →
          (Nontrivial T → ∀ (m : ℕ) (w : J → E), 1 ≤ m → w ≠ 0 →
            Function.Injective (fun x : T =>
              res m (cut m ((B m : ℝ)+1)) (col m w x)) ∧
            ∃ x : T, res m (cut m ((B m : ℝ)+1)) (col m w x) ≠ 0) ∧
          (∀ (I : Set ℕ) (b : ℕ → ℝ) (w : ℕ → J → E),
            (∀ N : ℕ, ∃ m ∈ I, N ≤ m) →
            (∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ m ∈ I, N ≤ m →
              b m ≤ (slope-δ) * (m : ℝ)) →
            (∀ m ∈ I, (nu = true → s m = 1) ∧ w m ≠ 0 ∧
              ∀ x : T, res m (cut m ((m : ℝ)*wgt - b m)) (col m (w m) x) = 0) →
            Subsingleton T)) := by
  classical
  intro k _ _ _ F M mono regular poles pair test E J T _ _ _ _ _ nu s h Y _ Z d a stalk
    C R _ _ _ _ P D B cut wgt slope col res sup data
  have oneBlock (t : ℕ) (z : Fin 8 → ℤ) (c : F) (ht : test (if nu then 2 else 3) t z c) :
      z (if nu then 3 else 1) ≤
        if nu then 2 * (t : ℤ) + 2 * (((t+2)/3 : ℕ) : ℤ) else 6 * (t : ℤ) := by
    let u : ℕ := if nu then 2 else 3
    let α : Fin 6 → ℤ := pair z
    let β := 3 * α 0 + 2 * α 1 + 2 * α 2 + α 3 + 2 * α 4 + α 5
    obtain ⟨_,_,hc,ha,hc',A,B',U,q,hA,hB,hU,_,q₀,q₁,hprod⟩ := ht
    have nonneg (j : Fin 6) : 0 ≤ α j := by
      apply ClusterDetection.mono_order (ha j)
      change (HahnSeries.single (α j) (1 : k)).coeff (α j) ≠ 0
      rw [HahnSeries.coeff_single_same]
      exact one_ne_zero
    have small : 0 ≤ 1 + -β := by
      apply ClusterDetection.mono_order hc'
      change (c * HahnSeries.single (-β) (1 : k)).coeff (1 + -β) ≠ 0
      rwa [HahnSeries.coeff_mul_single_add,mul_one]
    have toOrd (p : ℕ) (X : M) (hx : poles p X) :
        ClusterDetection.above (-(p : ℤ)) X := by
      intro i j
      exact HahnSeries.le_orderTop_iff_forall.mpr fun n hn =>
        hx i j n (WithTop.coe_lt_coe.mp hn)
    have hb : ClusterDetection.above 0 B' := by simpa using toOrd 0 B' hB
    have bound := ClusterDetection.above_chain (-(u : ℤ)) A B'
      (fun j => toOrd u (A j) (hA j)) hb
    rw [hprod] at bound
    have diag (i : Fin 248) : -(u : ℤ) * t ≤ q i := by
      have e := bound i i
      rw [Matrix.mul_diagonal, hU, one_mul] at e
      unfold mono at e
      rwa [HahnSeries.orderTop_single one_ne_zero,WithTop.coe_le_coe] at e
    have e₀ := diag 0
    have e₁ := diag 1
    rw [q₀] at e₀
    rw [q₁] at e₁
    have h₀ := nonneg 0
    have h₁ := nonneg 1
    have h₂ := nonneg 2
    have h₃ := nonneg 3
    have h₄ := nonneg 4
    have h₅ := nonneg 5
    have e : α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 ∧ α 4 = 0 ∧ α 3 + α 5 ≤ 1 := by
      unfold β at small
      omega
    have rel : z 1 ≤ z 6 + 1 ∧ 3*z 3 = 2*(z 1+α 3) ∧ 0 ≤ α 3 ∧ α 3 ≤ 1 := by
      simp [α, pair] at e h₃ h₅ ⊢
      omega
    cases nu <;> norm_num [u] at e₀ e₁ ⊢ <;> omega
  have loss (m : ℕ) (hm : 1 ≤ m) (y : Y m) (hy : y ∈ Z m) : D m y ≤ (B m : ℤ) := by
    obtain ⟨hs, _, _, ht, _⟩ := data m hm
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      fun j _ => oneBlock (h m j) (d m y j) (a m j) (ht y hy j)
    have total : (∑ j, (h m j : ℤ)) = (m : ℤ) := by rw [← Nat.cast_sum,hs]
    cases nu <;>
      simpa only [D, B, Bool.false_eq_true, ite_true, ite_false, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_sum, Finset.sum_add_distrib, ← Finset.mul_sum, total] using hsum
  -- The complement of Z gives a whole vanishing neighbourhood at every omitted point.
  have detect (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (ht : (B m : ℝ) < t)
      (w : J → E) (hw : w ≠ 0) :
      Function.Injective (fun x : T => res m (cut m t) (col m w x)) := by
    obtain ⟨_, hclosed, hzero, _, hopen, hloc⟩ := data m hm
    have contains : Z m ⊆ cut m t := by
      intro y hy
      have le : (D m y : ℝ) ≤ (B m : ℝ) := by exact_mod_cast loss m hm y hy
      exact le.trans_lt ht
    obtain ⟨hker,hsupp⟩ := hloc _ (hopen t)
    have hR := hsupp (fun y hy => ⟨(Z m)ᶜ, hclosed.isOpen_compl,
      fun hyZ => hy (contains hyZ), fun z hz => hzero z hz⟩)
    have ri : Function.Injective (res m (cut m t)) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      have hx' := LinearMap.mem_ker.mpr hx
      rw [hker] at hx'
      obtain ⟨y,rfl⟩ := hx'
      rw [hR.elim y 0, map_zero]
    obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra! hz
      exact hw (funext hz)
    intro x y hxy
    have eq := congrFun (ri hxy) (fun _ => j)
    exact smul_right_injective T (Finset.prod_ne_zero_iff.mpr
      (show ∀ i ∈ (Finset.univ : Finset (Fin m)), w j ≠ 0 from fun _ _ => hj)) eq
  constructor
  · intro hT m w hm hw
    have hi := detect m hm ((B m : ℝ) + 1) (by linarith) w hw
    refine ⟨hi, ?_⟩
    obtain ⟨x,y,hxy⟩ := hT
    by_contra! hz
    exact hxy (hi ((hz x).trans (hz y).symm))
  intro I b w unbounded gap vanish
  obtain ⟨δ,hδ,N,hb⟩ := gap
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / δ)
  obtain ⟨m,hm,hlarge⟩ := unbounded (max 1 (max N n))
  obtain ⟨hs,hw,hzero⟩ := vanish m hm
  have hm1 : 1 ≤ m := by omega
  have hbm := hb m hm (by omega)
  have hgap : (2 : ℝ) < (m : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hn (by exact_mod_cast (show n ≤ m by omega)))
  have large : (B m : ℝ) < (m : ℝ) * wgt - b m := by
    by_cases hν : nu = true
    · have round : 3 * B m ≤ 8*m + 4 := by
        simpa only [B, hν, ite_true] using
          ClusterDetection.ceiling_sum (s m) m (h m) (hs hν) (data m hm1).1
      have hr : 3 * (B m : ℝ) ≤ 8 * (m : ℝ) + 4 := by exact_mod_cast round
      simp only [wgt, slope, hν, ite_true] at hbm ⊢
      linarith only [hgap,hr,hbm]
    · simp only [wgt,slope,B,ite_eq_right hν,Nat.cast_mul,Nat.cast_ofNat] at hbm ⊢
      linarith only [hgap,hbm]
  have hi := detect m hm1 _ large (w m) hw
  exact ⟨fun x y => hi ((hzero x).trans (hzero y).symm)⟩
