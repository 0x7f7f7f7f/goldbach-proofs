import Conjectures.LanglandsBridges.TenParameterContactChart.ChangeWeight

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Change

variable {R : Type} [CommRing R]

-- Integral degrees let us treat non-root coordinates without a height bound.
private def Gr (wt : I → ℕ) (p : A R) (k : ℤ) := Hom wt p (-k).toNat k.toNat

variable {wt : I → ℕ} {p q : A R} {m n k : ℤ}

private theorem Gr.ofHom {a b : ℕ} (h : Hom wt p a b) (he : (b : ℤ) - a = k) :
    Gr wt p k :=
  h.adjust (by omega)

private theorem Gr.eq (hp : Gr wt p m) (he : m = n) : Gr wt p n := he ▸ hp

private theorem Gr.mul (hp : Gr wt p m) (hq : Gr wt q n) : Gr wt (p * q) (m + n) := by
  unfold Gr at *
  exact (hp.mul hq).adjust (by omega)

private theorem Gr.add (hp : Gr wt p m) (hq : Gr wt q m) : Gr wt (p + q) m := Hom.add hp hq
private theorem Gr.sub (hp : Gr wt p m) (hq : Gr wt q m) : Gr wt (p - q) m := Hom.sub hp hq

private def GrAction (wt : I → ℕ) (p : (Fin 8 → A R) × (L → A R)) : Prop :=
  (∀ i, Gr wt (p.1 i) 29) ∧ ∀ b, Gr wt (p.2 b) (29 + EIC.ht b)

private theorem gr_step (γ : Fin 57 → L) (hγ : ∀ i, pos (γ i))
    (hv : ∀ i, wt (.inr i) = ht (γ i))
    (p : (Fin 8 → A R) × (L → A R)) (hp : GrAction wt p) (i : Fin 57) :
    GrAction wt (step γ p i) := by
  have hz : Gr wt (v (R := R) i) (EIC.ht (γ i)) := by
    apply Gr.ofHom (Hom.X wt (.inr i))
    rw [hv, ht_cast (hγ i), Nat.cast_zero, sub_zero]
  have hm := hp.2 (-(γ i))
  rw [EIC.ht_neg] at hm
  have hc (r : ℤ) : Gr wt (r : A R) 0 := Hom.intCast _ _ 0
  have hh : Gr wt (∑ j, ((B (γ i) (e j) + B (e j) (γ i) : ℤ) : A R) * p.1 j) 29 := by
    apply Hom.sum
    intro j _
    exact ((hc _).mul (hp.1 j)).eq (zero_add _)
  dsimp only [GrAction, step]
  constructor
  · intro j
    exact (hp.1 j).sub (((hz.mul hm).mul (hc _)).eq (by omega))
  · intro b
    split
    · apply Gr.add
      · apply (hp.2 b).add
        split
        · rename_i he
          subst b
          rw [sq]
          exact (((hz.mul hz).mul hm).eq (by omega)).sub ((hz.mul hh).eq (by omega))
        · exact Hom.zero _ _ _
      · split
        · have hs : Gr wt (if B (γ i) (b - γ i) % 2 = 0 then v (R := R) i else -v i)
              (EIC.ht (γ i)) := by
            split
            · exact hz
            · exact Hom.neg hz
          apply (hs.mul (hp.2 _)).eq
          rw [sub_eq_add_neg, EIC.ht_add, EIC.ht_neg]
          omega
        · exact Hom.zero _ _ _
    · exact Hom.zero _ _ _

private theorem gr_act (γ : Fin 57 → L) (hγ : ∀ i, pos (γ i))
    (hv : ∀ i, wt (.inr i) = ht (γ i)) :
    GrAction wt (act (R := R) γ) := by
  have fold (l : List (Fin 57)) (p : (Fin 8 → A R) × (L → A R)) (hp : GrAction wt p) :
      GrAction wt (l.foldl (step γ) p) := by
    induction l generalizing p with
    | nil => exact hp
    | cons i l ih => exact ih _ (gr_step γ hγ hv p hp i)
  unfold act
  apply fold
  constructor
  · exact fun _ => Hom.zero _ _ _
  · intro b
    dsimp only
    split
    · rename_i he
      subst b
      rw [EIC.ht_neg, ht_theta, add_neg_cancel]
      exact Hom.one _ 0
    · exact Hom.zero _ _ _

private theorem gr_field (β : Fin 120 → L) (γ : Fin 57 → L) (hβ : ∀ i, pos (β i))
    (y : (Fin 8 → A R) × (L → A R)) (hp : GrAction (wt₀ β γ) y) :
    Hom (wt₀ β γ) (field β y) 0 30 := by
  unfold field
  apply Hom.add
  · apply Hom.sum
    intro i _
    have hd : Gr (wt₀ β γ) (d (R := R) (Fin.castAdd 120 i)) 1 := by
      apply Gr.ofHom (Hom.X _ _)
      rw [wt₀_cartan]
      decide
    have hs := hp.2 (e i)
    rw [ht_simple] at hs
    have ht := (hd.mul (hp.1 i)).add (hs.eq (by omega))
    unfold Gr at ht
    exact ht
  · apply Hom.sum
    intro i _
    have hd : Gr (wt₀ β γ) (d (R := R) (Fin.natAdd 8 i)) (EIC.ht (β i) + 1) := by
      apply Gr.ofHom (Hom.X _ _)
      rw [wt₀_beta, Nat.cast_add, Nat.cast_one, ht_cast (hβ i), Nat.cast_zero, sub_zero]
    have hs := hp.2 (-(β i))
    rw [EIC.ht_neg] at hs
    exact (hd.mul hs).eq (n := 30) (by omega)

theorem potential_hom (β : Fin 120 → L) (γ : Fin 57 → L) (hβ : ∀ i, pos (β i))
    (hγ : ∀ i, pos (γ i)) : Hom (wt₀ β γ) (potential (R := R) β γ) 0 30 := by
  exact gr_field β γ hβ _ (gr_act γ hγ (wt₀_gamma β γ))

end TC.Change
