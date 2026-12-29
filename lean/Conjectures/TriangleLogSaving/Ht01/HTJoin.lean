import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTRegular
import Conjectures.TriangleLogSaving.Ht01.HTPowerEnd
import Conjectures.TriangleLogSaving.Ht01.HTAux
import Conjectures.TriangleLogSaving.Ht01.HTJoint

open Finset
open scoped Classical

/-! The simultaneous induction on total width. Complete layers precede
restricted layers, so the latter can call arbitrary complete low-digit problems. -/
namespace HT01.Lift
variable {δ A B : ℕ}

def Boundary (δ : ℕ) : Prop := δ = 4 → Paired 0 ∧ Seven

def Smaller (δ A B : ℕ) : Prop :=
  (∀ a b, PDomain δ a b → a+b < A+B → P δ a b) ∧
  (∀ a b, GDomain δ a b → a+b < A+B → G δ a b)

lemma subdomain {x y p : ℕ} (hp : 0 < p) (hx : 2*p ∣ x) (hy : 2*p ∣ y)
    (hs : x &&& y = 0) (hgap : y+2*p ≤ x)
    (hd : δ = 0 ∨ (δ = 4 ∧ 12 ≤ x)) : GDomain δ x y := by
  exact ⟨by unfold PDomain; omega, by omega, even_multiple hx, even_multiple hy, hs⟩

private theorem prove_main
    (bd : Boundary δ) (hd : PDomain δ A B) (ih : Smaller δ A B) : P δ A B := by
  rcases eq_or_ne B 0 with rfl|hb
  · exact P_zero hd
  have h := hd
  unfold PDomain at h
  by_cases he : A = B
  · subst B
    rw [show δ = 0 by omega]
    exact P_central (by omega)
  by_cases hl : δ = 4 ∧ A = 11
  · obtain ⟨rfl, rfl⟩ := hl
    exact P_eleven (bd rfl).1 (bd rfl).2 (by omega)
  rcases binary_step (A := A) (B := B) (by omega) (by omega) with hn|⟨k,x,y,hx,hy,h₂,h₃,hs⟩
  · refine P_normal hd (by omega) (by omega) hn ?_ ?_
    · exact ih.1 _ _ (by unfold PDomain; omega) (by omega)
    · by_cases ht : δ = 4 ∧ A-1 = B
      · rw [ht.1, ht.2]
        exact P_wall (by omega)
      exact ih.1 _ _ (by unfold PDomain; omega) (by omega)
  · subst A B
    have hp := Nat.two_pow_pos k
    have hg := multiple_gap h₂ h₃ (by omega)
    by_cases ht : δ = 4 ∧ x+2^k = 12 ∧ y+2^k = 4
    · rw [ht.1, ht.2.1, ht.2.2]
      exact (bd ht.1).2.2
    have hbase : δ = 0 ∨ δ = 4 ∧ 12 ≤ x := by
      by_cases hw : δ = 0
      · exact Or.inl hw
      have := small_tail (k := k) rfl h₂ h₃ hg (by omega)
      omega
    exact P_joint rfl h₂ h₃ hs hg hbase ih.1
      (ih.2 _ _ (subdomain hp h₂ h₃ hs hg hbase) (by omega))

private theorem prove_aux
    (bd : Boundary δ) (hd : GDomain δ A B) (ih : Smaller δ A B) : G δ A B := by
  by_cases he : B = 0
  · subst B
    exact G_zero hd
  by_cases hk : B = 2 ∨ ∃ k : ℕ, A = 2^k
  · exact G_power hd (by omega) hk ih.1 ih.2
  obtain ⟨d, lt, ea, eb, sep⟩ := hd
  obtain ⟨k,x,y,z,hx,hy,hz,h₂,h₃,hs⟩ := factor_low (by omega : 0 < A) sep
  subst A B
  have hp := Nat.two_pow_pos k
  have hp' : 0 < x := by
    by_contra! h
    exact hk (Or.inr ⟨k,by omega⟩)
  have hg := positive_gap h₂ h₃ hp' hs (by omega)
  obtain ⟨ep,ez,hz'⟩ := even_subblock h₂ h₃ ea eb hz
  unfold PDomain at d
  have hbase : δ = 0 ∨ δ = 4 ∧ 12 ≤ x := by
    by_cases hw : δ = 0
    · exact Or.inl hw
    have h₀ : y+z ≠ 2 := fun h => hk (.inl h)
    obtain ⟨v,hv⟩ := ea
    obtain ⟨w,hw'⟩ := eb
    have := small_tail (k := k) rfl h₂ h₃ hg (by omega)
    omega
  have dg : GDomain 0 (2^k) z :=
    ⟨Or.inl ⟨rfl, by omega⟩, hz, ep, ez, power_and_low (k := k) rfl hz⟩
  refine G_block rfl hz' h₂ h₃ hs hg hbase ih.1
    (ih.2 _ _ (subdomain hp h₂ h₃ hs hg hbase) (by omega)) ?_
  rcases hbase with rfl|⟨h,_⟩
  · exact ih.2 _ _ dg (by omega)
  · exact (bd h).1.2 _ _ dg

private theorem prove_both (bd : Boundary δ) : Paired δ := by
  have step (n : ℕ) : ∀ A B, A+B = n →
      (PDomain δ A B → P δ A B) ∧ (GDomain δ A B → G δ A B) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A B ht
      subst n
      have small : Smaller δ A B :=
        ⟨fun a b d h => (ih (a+b) h a b rfl).1 d,
         fun a b d h => (ih (a+b) h a b rfl).2 d⟩
      exact ⟨fun d => prove_main bd d small, fun d => prove_aux bd d small⟩
  exact ⟨fun A B => (step _ A B rfl).1, fun A B => (step _ A B rfl).2⟩

theorem complete_pairing : Paired 0 :=
  prove_both (by intro h; contradiction)

theorem restricted_pairing (bases : Seven) : Paired 4 :=
  prove_both (fun _ => ⟨complete_pairing,bases⟩)

end HT01.Lift
