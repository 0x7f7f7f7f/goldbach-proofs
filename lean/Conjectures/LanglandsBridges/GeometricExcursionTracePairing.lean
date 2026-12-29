import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.GeometricExcursionTracePairing : (by
  classical
  exact
    ∀ (E H G U V : Type) [Field E] [CharZero E] [Group G]
      [AddCommGroup U] [Module E U] [AddCommGroup V] [Module E V]
      (Y : Bool → Type) [∀ a, Fintype (Y a)] (y : ∀ a, Y a)
      (n ord : ∀ a, Y a → ℕ)
      (sign : ∀ a z, Fin (n a z) → E)
      (st : ∀ a z, H → Matrix (Fin (n a z)) (Fin (n a z)) E)
      (close : ∀ a z, Matrix (Fin (n a z)) (Fin (n a z)) E)
      (one : H) (atY : H → E),
      let M := fun a => Y a → E
      let delta := fun a (z : Y a) => if z = y a then (1 : E) else 0
      let val := fun a (z : Y a) (h : H) =>
        (∑ i, sign a z i * ((close a z * st a z h) i i)) / (ord a z : E)
      let pair := fun a (f : M a) (h : H) => ∑ z, f z * val a z h
      let wt := fun a (f : M a) => pair a f one
      ∀ (B P : Bool → Type)
        [∀ a, AddCommGroup (B a)] [∀ a, Module E (B a)]
        [∀ a, AddCommGroup (P a)] [∀ a, Module E (P a)]
        (create : ∀ a, M a →ₗ[E] B a) (ann : ∀ a, B a →ₗ[E] M a)
        (sp : ∀ a, B a →ₗ[E] P a) (act : ∀ a, G →* Module.End E (P a))
        (graph : ∀ a, B a →ₗ[E] U) (gen : ∀ a, P a →ₗ[E] V)
        (cr : (H → E) →ₗ[E] U) (ev : U →ₗ[E] (H → E))
        (s : U ≃ₗ[E] V) (r : G →* Module.End E V),
        (∀ a z, 0 < ord a z ∧ st a z one = 1) →
        (∀ a, n a (y a) = 1 ∧ wt a (delta a) ≠ 0) →
        (∀ a h i, st a (y a) h i i = atY h) →
        (∀ a f, graph a (create a f) = cr (pair a f)) →
        (∀ a b, pair a (ann a b) = ev (graph a b)) →
        (∀ a b, gen a (sp a b) = s (graph a b)) →
        (∀ a h t, gen a (act a h t) = r h (gen a t)) →
        ∀ (γ : G) (lift : ∀ a, B a),
          ((∀ a, sp a (lift a) = act a γ (sp a (create a (delta a)))) →
            let ratio := fun a => wt a (ann a (lift a)) / wt a (delta a)
            (∀ a, ratio a = ev (s.symm (r γ (s (cr atY)))) one) ∧
              ratio false = ratio true)) := by
  classical
  intro E H G U V _ _ _ _ _ _ _ Y _ y n ord sign st close one atY M delta val pair wt B P _ _ _ _
    create ann sp act graph gen cr ev s r hone hwt hat hgraph hann hsp hact γ lift hl ratio
  have scalar (a : Bool) (h : H) :
      st a (y a) h = atY h • (1 : Matrix (Fin (n a (y a))) (Fin (n a (y a))) E) := by
    ext i j
    have he : i = j := by
      apply Fin.ext
      have := (hwt a).1
      omega
    subst j
    simp [hat]
  have delta_val (a : Bool) (h : H) : pair a (delta a) h = val a (y a) h := by
    simp [pair,delta]
  have peel (a : Bool) : pair a (delta a) = wt a (delta a) • atY := by
    funext h
    rw [Pi.smul_apply,smul_eq_mul,show wt a (delta a) = val a (y a) one from delta_val a one,delta_val]
    unfold val
    rw [(hone _ _).2,scalar a h,Matrix.mul_smul,mul_one]
    simp only [Matrix.smul_apply,smul_eq_mul]
    rw [div_mul_eq_mul_div,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have result (a : Bool) : ratio a = ev (s.symm (r γ (s (cr atY)))) one := by
    have h : graph a (lift a) = s.symm (r γ (s (cr (pair a (delta a))))) := by
      apply s.injective
      rw [s.apply_symm_apply,←hsp,hl,hact,hsp,hgraph]
    change pair a (ann a (lift a)) one / wt a (delta a) = _
    rw [hann,h,peel]
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_div_cancel_left₀ _ (hwt a).2
  exact ⟨result,(result false).trans (result true).symm⟩
