import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Normed
import Conjectures.LanglandsBridges.OrthogonalSpectralSurvival.Witness
import Conjectures.LanglandsBridges.OrthogonalSpectralSurvival.Alternating

/- 刘济豪，liuxiv:2612.0205v1，定理 24.14(2)，第 1118 至 1120 页。逐页控制出入微分，给出同时适用于所有 c < r 的增长下界。 -/

section
namespace OS
open Filter

-- Both the source and the target column of a nonzero differential have positive multiplicity.
theorem page_survival {n P : ℕ} (b : ℤ)
    (m : ℕ → Fin (n+1) → ℤ → ℕ)
    (dR : ℕ → Fin (n+1) → ℤ → Fin (n+1) → ℕ)
    (hoff : ∀ a : Fin (n+1), a ≠ 0 → ∀ j, 0 < m 0 a j → b + 2 ≤ j)
    (hdiag : ∀ p < P, ∀ a j, dR p a j a = 0)
    (hpage : ∀ p < P, ∀ a j,
      m (p+1) a j + (∑ z, dR p a j z) + (∑ z, dR p z (j-1) a) = m p a j) :
    m P 0 b = m 0 0 b := by
  have hm (p : ℕ) (hp : p ≤ P) (a : Fin (n+1)) (j : ℤ) : m p a j ≤ m 0 a j := by
    induction p with
    | zero => exact le_rfl
    | succ p ih =>
      have ht := hpage p hp a j
      exact le_trans (by omega : m (p+1) a j ≤ m p a j) (ih (by omega))
  have hz (p : ℕ) (hp : p < P) (a : Fin (n+1)) (ha : a ≠ 0) (j : ℤ)
      (hj : j < b + 2) : m p a j = 0 := by
    have h := hm p hp.le a j
    by_contra h'
    exact hj.not_ge (hoff a ha j (by omega))
  have hstep (p : ℕ) (hp : p < P) : m (p+1) 0 b = m p 0 b := by
    have hout (z : Fin (n+1)) : dR p 0 b z = 0 := by
      by_cases h : z = 0
      · subst z; exact hdiag p hp _ _
      have ht := hpage p hp z (b+1)
      rw [hz p hp z h _ (by omega), add_sub_cancel_right] at ht
      have hh := Finset.single_le_sum (f := fun a => dR p a b z)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (n+1)))
      omega
    have hin (z : Fin (n+1)) : dR p z (b-1) 0 = 0 := by
      by_cases h : z = 0
      · subst z; exact hdiag p hp _ _
      have ht := hpage p hp z (b-1)
      rw [hz p hp z h _ (by omega)] at ht
      have hh := Finset.single_le_sum (f := fun a => dR p z (b-1) a)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (n+1)))
      omega
    simpa only [hout, hin, Finset.sum_const_zero, add_zero] using hpage p hp 0 b
  have aux (p : ℕ) (hp : p ≤ P) : m p 0 b = m 0 0 b := by
    induction p with
    | zero => rfl
    | succ p ih => exact (hstep p hp).trans (ih (by omega))
  exact aux P le_rfl

-- One threshold works simultaneously for all positive c less than r.
theorem eventual_size (r C : ℕ) (hr : 2 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L : ℕ, r^n ≤ L * (n+1)^C → ∀ c : ℕ, c < r → c^n < L := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hs : ((r-1 : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : r-1 < r)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one C
    (div_nonneg (Nat.cast_nonneg (r-1)) hr'.le) ((div_lt_one hr').mpr hs)).const_mul ((2 : ℝ)^C)
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨N+1,fun n hn L hL c hc => ?_⟩
  have hh := hN n (by omega)
  change (2:ℝ)^C * ((n:ℝ)^C * (((r-1:ℕ):ℝ) / r)^n) < 1 at hh
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (pow_pos hr' _),
    ← mul_assoc, ← mul_pow] at hh
  have hnat : (2*n)^C * (r-1)^n < r^n := by exact_mod_cast hh
  by_contra! h
  exact hnat.not_ge <| hL.trans <| by
    rw [mul_comm L]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (h.trans (Nat.pow_le_pow_left (by omega) _))
end OS
end

theorem Conjectures.LanglandsBridges.OrthogonalSpectralSurvival : (by
  classical
  exact
    ∀ r : ℕ, 2 ≤ r → ∃ C : ℕ,
    ∀ (E G : Type) [Field E] [CharZero E] [IsAlgClosed E] [Group G],
      let I := Fin (2 * r)
      let W := fun n : ℕ => Fin n → I
      let S := fun n : ℕ => Equiv.Perm (Fin n)
      let Mat := fun n : ℕ => Matrix (Fin n) (Fin n) E
      let irr := fun (n L : ℕ) (A : S n →* Mat L) =>
        0 < L ∧ ∀ U : Submodule E (Fin L → E),
          (∀ g : S n, ∀ v ∈ U, (A g).mulVec v ∈ U) → U = ⊥ ∨ U = ⊤
      let mult := fun (n L d : ℕ) (A : S n →* Mat L) (B : S n → Mat d) =>
        Module.finrank E (Submodule.span E
          {F : Matrix (Fin d) (Fin L) E | ∀ g, B g * F = F * A g})
      ∀ (ρ : G →* Matrix I I E) (B : Matrix I I E),
        B.transpose = B → B.det ≠ 0 → (∀ g, (ρ g).transpose * B * ρ g = B) →
        (∀ A : Matrix I I E,
          (∀ f : MvPolynomial (I × I) E,
            (∀ g, MvPolynomial.eval (fun i : I × I => ρ g i.1 i.2) f = 0) →
            MvPolynomial.eval (fun i : I × I => A i.1 i.2) f = 0) →
          ∃ g, ρ g = A) →
        let stable := fun U : Submodule E (I → E) =>
          ∀ g : G, ∀ v ∈ U, (ρ g).mulVec v ∈ U
        (∀ U, stable U → ∃ V, stable V ∧ IsCompl U V) →
        let act := fun (n : ℕ) (g : G) =>
          Matrix.of fun i j : W n => ∏ b : Fin n, ρ g (i b) (j b)
        let equiv := fun (n m : ℕ) (f : Matrix (W n) (W m) E) =>
          ∀ g : G, act n g * f = f * act m g
        ∀ (d : ℕ → ℤ → ℕ)
          (T : ∀ (n m : ℕ) (j : ℤ),
            Matrix (W n) (W m) E →ₗ[E] Matrix (Fin (d n j)) (Fin (d m j)) E),
          (∀ n : ℕ, Set.Finite {j : ℤ | d n j ≠ 0}) →
          (∃ j : ℤ, d 0 j ≠ 0) →
          (∀ n j, T n n j 1 = 1) →
          (∀ (n m p : ℕ) (j : ℤ) (f : Matrix (W n) (W m) E)
            (h : Matrix (W m) (W p) E),
            equiv n m f → equiv m p h →
            T n p j (f * h) = T n m j f * T m p j h) →
          let U := fun (n : ℕ) (j : ℤ) (g : S n) =>
            T n n j (Matrix.of fun i k : W n => if (∀ b, i (g b) = k b) then 1 else 0)
          ∀ (Γ : ℕ → Type) [∀ n, Group (Γ n)] (q : ∀ n, Γ n →* S n)
            (D : ∀ n : ℕ, Fin (n + 1) → ℤ → ℕ)
            (A : ∀ n a j, S n →* Mat (D n a j)),
            (∀ n, Function.Surjective (q n)) →
            let X := fun (n : ℕ) (j : ℤ) => Sigma (fun a => Fin (D n a j))
            ∀ (J : ∀ n j, Γ n →* Matrix (X n j) (X n j) E)
              (ord : ∀ n : ℕ, ℤ → Equiv.Perm (Fin (n + 1))),
              (∀ n j g (i k : X n j), ord n j k.1 < ord n j i.1 → J n j g i k = 0) →
              (∀ n j g a (i k : Fin (D n a j)),
                J n j g ⟨a,i⟩ ⟨a,k⟩ = A n a j (q n g) i k) →
              (∀ n, ∃ P : ℕ, ∀ (L : ℕ) (Z : S n →* Mat L), irr n L Z →
                ∃ (m : ℕ → Fin (n + 1) → ℤ → ℕ)
                  (dR : ℕ → Fin (n + 1) → ℤ → Fin (n + 1) → ℕ),
                  (∀ a, Set.Finite {j : ℤ | m 0 a j ≠ 0}) ∧
                  (∀ j, m 0 0 j = mult n L (d n j) Z (U n j)) ∧
                  (∀ a : Fin (n + 1), a ≠ 0 → ∀ j, 0 < m 0 a j →
                    ∃ t : ℤ, t + 2 ≤ j ∧
                      ∃ F : Matrix (Fin (d (n - a.val) t)) (Fin L) E, F ≠ 0 ∧
                        ∀ (g : S n) (h : S (n - a.val)),
                          (∀ (i : Fin (n - a.val)) (k : Fin n), i.val = k.val →
                            (h i).val = (g k).val) →
                          (∀ k : Fin n, n - a.val ≤ k.val → g k = k) →
                          U (n - a.val) t h * F = F * Z g) ∧
                  (∀ p < P, ∀ a j, dR p a j a = 0) ∧
                  (∀ p < P, ∀ a j,
                    m (p + 1) a j + (∑ z, dR p a j z) + (∑ z, dR p z (j - 1) a) =
                      m p a j) ∧
                  (∀ a j, m P a j = mult n L (D n a j) Z (A n a j))) →
              ∀ bound : ℕ, ∃ (n L : ℕ) (j : ℤ) (Z : S n →* Mat L),
                bound ≤ n ∧ irr n L Z ∧ r ^ n ≤ L * (n + 1) ^ C ∧
                0 < mult n L (D n 0 j) Z (A n 0 j) ∧
                ∀ c : ℕ, 1 ≤ c → c < r →
                  let e := (c ^ n) ^ 2 + 1
                  let alt := fun (x y : Fin e → Γ n) (z : Γ n) =>
                    ∑ σ : Equiv.Perm (Fin e), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) •
                      ((List.ofFn (fun i : Fin e => J n j (y i) * J n j (x (σ i)))).prod * J n j z)
                  ∀ p : ℕ, ∃ (x y : Fin p → Fin e → Γ n) (z : Fin p → Γ n),
                    (List.ofFn (fun k : Fin p => alt (x k) (y k) (z k))).prod ≠ 0) := by
  classical
  intro r hr
  obtain ⟨C,hC⟩ := OW.count_bound r hr
  obtain ⟨N,hN⟩ := OS.eventual_size r C hr
  refine ⟨C,?_⟩
  intro E G _ _ _ _ I W S Mat irr mult ρ B hs hd hi _hclosed stable _hstable
    act equiv d T hf hz hid hmul U Γ _ q D A hq X J ord hup hdiag hseq bound
  let T' : OS.Grades (⇑ρ) d := ⟨T,hid,hmul⟩
  have he (n : ℕ) (j : ℤ) : U n j = ⇑(T'.action n j) := (T'.action_eq n j).symm
  obtain ⟨n,L,b,Z,hn,hir,hL,hm,hres⟩ :=
    OS.select_witness hr hC B hs hd hi T' hf hz (max bound N)
  obtain ⟨P,hP⟩ := hseq n
  obtain ⟨m,dR,_,hfirst,hoff,hcross,hstep,hlast⟩ := hP L Z hir
  have hdeg (a : Fin (n+1)) (ha : a ≠ 0) (j : ℤ) (hj : 0 < m 0 a j) : b + 2 ≤ j := by
    obtain ⟨t,ht,F,hF,hint⟩ := hoff a ha j hj
    have hbt : b ≤ t := by
      apply hres (n-a.val) (Nat.sub_le ..) t F hF
      intro g h hgh
      rw [← he]
      exact hint g h hgh.1 hgh.2
    omega
  have hpos : 0 < OS.Mult Z (A n 0 b) := by
    have hlim := OS.page_survival b m dR hdeg hcross hstep
    rw [hlast,hfirst,he] at hlim
    exact lt_of_lt_of_eq hm hlim.symm
  refine ⟨n,L,b,Z,(le_max_left _ _).trans hn,hir,hL,hpos,?_⟩
  intro c _hc hcr e alt p
  have hc := hN n ((le_max_right _ _).trans hn) L hL c hcr
  have hle : e ≤ L * L := by
    change (c^n)^2 + 1 ≤ L * L
    rw [sq]
    exact Nat.succ_le_of_lt (Nat.mul_self_lt_mul_self hc)
  let D' : Fin (n+1) → ℕ := fun a => D n a b
  have hu (g : Γ n) : OS.Filtered.Upper (D := D') (ord n b) (J n b g) :=
    fun i k h => hup n b g i k h
  have hd' (g : Γ n) : OS.Filtered.cut (D := D') (J n b g) = A n 0 b (q n g) :=
    Matrix.ext (hdiag n b g 0)
  exact OS.Filtered.abutment (D := D') (q n) (hq n) (J n b) (ord n b) (A n 0 b)
    hu hd' Z hir hpos (Nat.succ_pos _) hle p
