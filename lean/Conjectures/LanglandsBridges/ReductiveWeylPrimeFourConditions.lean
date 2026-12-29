import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Instability
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Coroots
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Flags
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Lifting

/- 刘济豪，liuxiv:2612.0205v1，第 4.8 条。由矩阵群的闭性、连通性、约化性和环面条件导出四条性质。 -/

namespace LiuWeyl

noncomputable section
namespace WG
open WY WN WC Polynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w v : Fin n → ℤ}
    {u z : M k n} {f : P k n}

theorem four_conditions [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : GroupData G) (hi : irred G) (hc : closed G) (hred : Reductive G)
    (ht : torusParam G) (hm : maxT G) :
    ((¬ p ∣ Nat.card ↥(W G)) ↔ HasForm G) ∧
      (HasForm G ↔ HasForm G ∧ Restrict G ∧ ToralCenters G ∧ Positive G) := by
  -- 先用秩一子群建立分解与反射，以下两步均不要求特征避开群阶。
  have hr := rank_one_of_reductive h hi hc hred ht hm
  have hreg := regular_central h hi hc ht hm
  have hb := bruhat h hi hc ht hm hr
  have hd := fun hp => rank_nonzero (p:=p) h hi hc ht hm hr hp
  have hs := fun hp => rest p h hi hc ht hm (hd hp)
  -- 限制定理的证明只用根微分非零，因而可先于不变型的构造使用。
  have he := rank_iff_form h hi hc ht hm hr hreg hs
  refine ⟨he,fun hf => ?_,fun hf => hf.1⟩
  have hp := he.mpr hf
  -- 特征二时秩一反射与群阶假设矛盾，此时整个群都是对角群。
  have h2 : p = 2 → ∀ g ∈ G, diag g := by
    intro e
    subst p
    exact diag_of_lie h ht hm hreg hb
      (lie_diag_two h hi hc ht hm hp (rank_reflection h hi hc ht hm hr))
  refine ⟨hf,hs hp,fun x hx => cent_of_bruhat h hi hc ht hm hp hb hx.1 hx.2,?_⟩
  obtain ⟨b,hpair,hperf,_⟩ := hf
  exact positive_of_lift p h hc (hd hp) hb
    (fun a => lift_central p h hi hc ht hm (hd hp) hp h2 hpair hperf a)

end WG
end

end LiuWeyl

open LiuWeyl

set_option maxHeartbeats 1000000 in
theorem Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p n : ℕ) [CharP k p],
      let I := Fin n
      let M := Matrix I I k
      let P := MvPolynomial (I × I) k
      let val := fun (f : P) (x : M) => MvPolynomial.eval (fun j => x j.1 j.2) f
      ∀ G : Set M,
        let zero := fun (f : P) => ∀ x ∈ G, val f x = 0
        let lie := fun x : M =>
          ∀ f : P, (zero f →
            (MvPolynomial.eval₂ Polynomial.C (fun j : I × I =>
              Polynomial.C ((1 : M) j.1 j.2) + Polynomial.C (x j.1 j.2) * Polynomial.X) f).coeff 1 = 0)
        let diag := fun x : M => ∀ i j, (i ≠ j → x i j = 0)
        let T := fun x : M => x ∈ G ∧ diag x
        let tor := fun x : M => lie x ∧ diag x
        let co := fun w : I → ℤ => ∀ c : kˣ,
          Matrix.diagonal (fun i => ((c ^ w i : kˣ) : k)) ∈ G
        let block := fun (w : I → ℤ) (x : M) =>
          ∀ i j, (w i ≠ w j → x i j = 0)
        let L := fun w x => x ∈ G ∧ block w x
        let m := fun w x => lie x ∧ block w x
        let z := fun w x => m w x ∧ ∀ y, (m w y → Commute x y)
        let normal := fun x : M =>
          x ∈ G ∧ (∀ t, (T t → T (x * t * x⁻¹))) ∧ (∀ t, (T t → T (x⁻¹ * t * x)))
        let W := Set.range (fun x : {x : M // normal x} =>
          fun t : {t : M // T t} => x.val * t.val * x.val⁻¹)
        p.Prime → (1 : M) ∈ G →
        (∀ x ∈ G, IsUnit x ∧ x⁻¹ ∈ G ∧ ∀ y ∈ G, x * y ∈ G) →
        (∀ x : M, (IsUnit x → (∀ f, (zero f → val f x = 0)) → x ∈ G)) →
        (∀ f g : P, (zero (f * g) → zero f ∨ zero g)) →
        (∀ N : Submonoid M, ((∀ x ∈ N, x ∈ G ∧ x⁻¹ ∈ N ∧
          (x-1)^n = 0 ∧ ∀ y ∈ G, y*x*y⁻¹ ∈ N) → ∀ x ∈ N, x = 1)) →
        (∀ t, (T t → ∃ (r : ℕ) (a : Fin r → kˣ) (w : Fin r → I → ℤ),
          (∀ j, co (w j)) ∧ ∀ i, t i i = ∏ j, ((a j ^ w j i : kˣ) : k))) →
        (∀ g ∈ G, ((∀ t, (T t → Commute g t)) → T g)) →
        let form := ∃ b : (I × I) → (I × I) → k,
          let B := fun x y : M => ∑ i : I × I, ∑ j : I × I,
            b i j * x i.1 i.2 * y j.1 j.2
          let perfect := fun U : M → Prop =>
            ∀ x, (U x → (∀ y, (U y → B x y = 0)) → x = 0)
          (∀ x y, (lie x → lie y → B x y = B y x ∧
            ∀ g ∈ G, B (g*x*g⁻¹) (g*y*g⁻¹) = B x y)) ∧
          perfect lie ∧ ∀ w, (co w → perfect (z w))
        let inv := fun (S V : M → Prop) (f : P) =>
          ∀ g x, (S g → V x → val f (g*x*g⁻¹) = val f x)
        let rest := ∀ w, (co w →
          let N := fun g => L w g ∧ normal g
          (∀ f, (inv (L w) (m w) f → (∀ x, (tor x → val f x = 0)) →
            ∀ x, (m w x → val f x = 0))) ∧
          ∀ f, (inv N tor f → ∃ h, inv (L w) (m w) h ∧
            ∀ x, (tor x → val h x = val f x)))
        let cent := ∀ x, (tor x → ∃ w, co w ∧
          (∀ g ∈ G, (Commute g x ↔ block w g)) ∧
          ∀ y, (lie y → (Commute y x ↔ block w y)))
        let nil := ∀ (K E : Type) [Field K] [Field E] [IsAlgClosed E]
            [Algebra k K] [Algebra K E],
          let pts := fun {F : Type} [Field F] (a : k →+* F) (x : Matrix I I F) =>
            IsUnit x ∧ ∀ f : P, (zero f →
              MvPolynomial.eval₂ a (fun i : I × I => x i.1 i.2) f = 0)
          let B := Submodule.span K ((fun x : M => x.map (algebraMap k K)) '' {x | lie x})
          let u := fun (x : Matrix I I E) (f : MvPolynomial (I × I) E) =>
            MvPolynomial.eval (fun i => x i.1 i.2) f
          ∀ x ∈ B, ((∀ f, ((∀ g, (pts ((algebraMap K E).comp (algebraMap k K)) g →
            u (g * (x.map (algebraMap K E)) * g⁻¹) f = 0)) → u 0 f = 0)) →
            ∃ (w : I → ℤ) (g : Matrix I I K), co w ∧ pts (algebraMap k K) g ∧
              ∀ i j, (w i ≤ w j → (g*x*g⁻¹) i j = 0))
        ((¬ p ∣ Nat.card ↥W) ↔ form) ∧ (form ↔ form ∧ rest ∧ cent ∧ nil)) := by
  classical
  intro k _ _ p n _
  dsimp only
  intro G hprime hone hgroup hc hi hred ht hm
  let _ : Fact p.Prime := ⟨hprime⟩
  let h : WY.GroupData G := ⟨hone,hgroup⟩
  exact WG.four_conditions p h hi hc hred ht hm
