import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Descent
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Transfer
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Witt

/- 刘济豪《函数域上的整体朗兰兹函子性》，liuxiv:2612.0205v1，第 5.3 条。惰性处两种维特分解下的正交群下降。 -/

namespace LiuInert

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b d r : G} {hn : 2 ≤ n} {ψ : k → ℂ} {L : P k n →ₗ[k] k}
    {c : A k n} {ord : k → ℤ} {π : k} {α : J n → ℂ}
    {X : Submodule ℂ (G → ℂ)} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}
    {s : Scale k q ord π} {H : Subgroup G} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : G →* Module.End ℂ V} {J₀ : ↥X →ₗ[ℂ] V}

theorem build [LocallyCompactSpace k] (s : Scale k q ord π) (hreps : IFreq.Reps k q)
    (gi : Function.Injective g) (hg : model g) (v : V)
    (hir : ∀ W : Submodule ℂ V, (∀ a : G, ∀ w ∈ W, ρ a w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hv : v ≠ 0) (hvK : ∀ a, K g a → ρ a v = v)
    (p : Parameters hn α) (hecke : Hecke g ρ v ord (delta q α))
    (hψ : ∀ x y, ψ (x+y) = ψ x*ψ y) (h0 : ψ 0=1) (hne : ∃ x, ψ x ≠ 1)
    (heps : ∃ ε : ℝ, 0 < ε ∧ ∀ x : k, ‖x‖ < ε → ψ x = 1)
    (hc : ∀ i, c i ≠ 0) (hL : ∃ x, mid x=x ∧ L x ≠ 0)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0) :
    ∃ (r : G) (X : Submodule ℂ (G → ℂ)) (R : ℕ → (↥X →ₗ[ℂ] ↥X)) (J₀ : ↥X →ₗ[ℂ] V),
      Scene s g hn α ψ L c r X R ∧ Presents ρ J₀ := by
  have h := bk_of_hecke hecke
  obtain ⟨X,F,hx,hf,hact⟩ := spherical s hg h ρ v hir hv hvK p hecke
  have hsm (x : ↥X) := IT.smooth_orbit g s.ds.na (phi h ord (par q hn α))
    (phi_k s hg h _) x.val (by rw [← hx];exact x.property)
  obtain ⟨R,hR⟩ := IT.averages_for_stages hn g s hg ψ L c hψ h0 heps ρ F hact hsm
  obtain ⟨r,hr⟩ := IW.represent g hg (wStd hn) (signed_std hn)
  have ht : IT.TranslationStable X := by
    intro x a
    obtain ⟨y,hy,_⟩ := hact x a
    exact ⟨y,hy⟩
  exact ⟨r,X,R,F,⟨gi,hg,hr,h,p,hreps,hψ,h0,hne,heps,hc,hL,hZ,hx,
    covariant s hg h p hx,hsm,ht,hR⟩,hf,hact⟩

end Inert
end

end LiuInert

open LiuInert LiuInert.Inert

set_option maxHeartbeats 1000000 in
theorem Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases : (by
  classical
  exact
    ∀ (k G V : Type) [NontriviallyNormedField k] [LocallyCompactSpace k]
      [Group G] [AddCommGroup V] [Module ℂ V]
      (n q : ℕ) (hn : 2 ≤ n) (ord : k → ℤ) (π : k) (ψ : k → ℂ),
      2 ≤ q → (∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖) →
      ∀ hp : π ≠ 0, ord π = 1 →
      (∀ x : k, (x ≠ 0 → ‖x‖ = (q : ℝ)^(-ord x))) →
      (∃ r : Fin q → k, (∀ i, ‖r i‖ ≤ 1) ∧
        ∀ x : k, (‖x‖ ≤ 1 → ∃! i, ‖x-r i‖ < 1)) →
      (∀ x y, ψ (x+y) = ψ x * ψ y) → ψ 0 = 1 → (∃ x, ψ x ≠ 1) →
      (∃ ε : ℝ, 0 < ε ∧ ∀ x, (‖x‖ < ε → ψ x = 1)) →
      let J := Fin (2*n)
      let I := J ⊕ (J ⊕ Unit)
      let e := fun i : J => (Sum.inl i : I)
      let f := fun i : J => (Sum.inr (Sum.inl i) : I)
      let z : I := Sum.inr (Sum.inr ())
      let P := I → k
      let Q := fun x : P => (∑ i : J, x (e i) * x (f i)) + x z ^ 2
      let grade := fun t : ℕ => fun i : I =>
        Sum.elim (fun j : J => min j.val t)
          (Sum.elim (fun j : J => 2*t - min j.val t) (fun _ : Unit => t)) i
      let mid := fun (x : P) (i : I) => if grade n i = n then x i else 0
      ∀ (g : G →* Matrix I I k) (ρ : G →* Module.End ℂ V),
        Function.Injective g →
        (∀ a : Matrix I I k, (a ∈ Set.range g ↔
          a.det = 1 ∧ ∀ x : P, Q (a.mulVec x) = Q x)) →
        let K := fun a : G => ∀ i j, ‖g a i j‖ ≤ 1
        let B := fun a : G => ∀ i j,
          (grade (2*n) j < grade (2*n) i → g a i j = 0)
        let U := fun a : G => ∀ i j,
          (grade n j ≤ grade n i → g a i j = if i = j then 1 else 0)
        (∀ W : Submodule ℂ V, ((∀ a : G, ∀ v ∈ W, ρ a v ∈ W) →
          W = ⊥ ∨ W = ⊤)) →
        ∀ (α : J → ℂ) (v : V),
          (∀ i : Fin (n-1), α ⟨2*i.val, by omega⟩ *
            α ⟨2*i.val+1, by omega⟩ = 1) →
          α ⟨2*n-2, by omega⟩ = 1 → α ⟨2*n-1, by omega⟩ = -1 →
          v ≠ 0 → (∀ a, (K a → ρ a v = v)) →
          let χ := fun a : G => ∏ i : J,
            (α i / (q : ℂ)^(2*n - i.val)) ^ ord (g a (e i) (e i))
          (∀ a : G, ∃ (r : ℕ) (b : Fin r → G),
            (∀ i, B (b i)) ∧
            (∀ i j, (K ((b i)⁻¹ * b j) → i = j)) ∧
            (∀ x : G, ((∃ h l, K h ∧ K l ∧ x = h*a*l) ↔
              ∃ i, K ((b i)⁻¹ * x))) ∧
            (∑ i, ρ (b i) v) = (∑ i, χ (b i)) • v) →
          ∀ (L : P →ₗ[k] k) (c : Fin (n-1) → k),
            (∀ i, c i ≠ 0) →
            let ζ := fun a : G => ψ ((∑ i : Fin (n-1),
              c i * g a (e ⟨i.val, by omega⟩) (e ⟨i.val+1, by omega⟩)) +
              L (mid (fun j => g a j (f ⟨n-1, by omega⟩))))
            let Z := {x : P | mid x = x ∧ L x = 0}
            let pol := fun x y : P => Q (x+y) - Q x - Q y
            let T := Fin (n-1)
            let A := T → k
            let R := Submodule.span ℂ {x : V | ∃ a : G, U a ∧
              ∃ w : V, x = ρ a w - ζ a • w}
            let hyper := ∃ D : ((Fin n → k) × (Fin n → k)) →ₗ[k] P,
              Function.Injective D ∧ Set.range D = Z ∧
              ∀ x, Q (D x) = ∑ i, x.1 i * x.2 i
            (∃ x : P, mid x = x ∧ L x ≠ 0) →
            (∀ x ∈ Z, ((∀ y ∈ Z, pol x y = 0) → x = 0)) →
            ∀ H : Subgroup G, (∀ a, (a ∈ H ↔
              (∀ x ∈ Z, (g a).mulVec x ∈ Z) ∧
              (∀ x, ((∀ y ∈ Z, pol x y = 0) → (g a).mulVec x = x)) ∧
              ((2 : k) = 0 → Even (g a - 1).rank))) →
            (∀ h ∈ H, ∀ u, (U u → U (h*u*h⁻¹) ∧ ζ (h*u*h⁻¹) = ζ u)) ∧
            (hyper → R = ⊤) ∧
            ∀ (C : Type) [Group C] (p : C →* G) (ν : C →* kˣ)
              (β : kˣ →* ℂˣ) (N : Subgroup C),
              (∀ a : G, (U a ↔ ∃ b ∈ N, p b = a)) →
              (∀ b ∈ N, ν b = 1) →
              let twist := fun b : C => (β (ν b) : ℂ)
              let act := fun (b : C) (w : V) => twist b • ρ (p b) w
              Submodule.span ℂ {x : V | ∃ b ∈ N, ∃ w : V,
                x = act b w - ζ (p b) • w} = R ∧
              (¬hyper →
                ∃ (D : (A × A × (Fin 2 → k)) →ₗ[k] P) (pr : P →ₗ[k] A),
                  Function.Injective D ∧ Set.range D = Z ∧
                  (∀ x y u, Q (D (x,y,u)) =
                    (∑ i, x i * y i) + Q (D (0,0,u)) ∧ pr (D (x,y,u)) = x) ∧
                  (∀ u, (Q (D (0,0,u)) = 0 → u = 0)) ∧
                  let col := fun (h : G) (i : T) =>
                    (g h).mulVec (D (Pi.single i 1,0,0))
                  let bor := fun h : G => h ∈ H ∧ ∀ i : T,
                    ∃ u : A, col h i = D (u,0,0) ∧ ∀ j, (i < j → u j = 0)
                  let wt := fun h : G => ∏ i : Fin (n-1),
                    (α ⟨2*i.val, by omega⟩ / (q : ℂ)^(n-1-i.val)) ^
                      ord (pr (col h i) i)
                  (∀ b : C, (p b ∈ H → ∀ w ∈ R, act b w ∈ R)) ∧
                  (∃ (M : Submodule ℂ (↥H → ℂ)) (F : ↥M →ₗ[ℂ] V),
                    (∀ w : V, ∃ x, w - F x ∈ R) ∧
                    (∀ x : ↥M, ∀ a h : ↥H, (bor a → x.val (a*h) = wt a * x.val h)) ∧
                    (∀ x : ↥M, ∃ ε : ℝ, 0 < ε ∧ ∀ h : ↥H,
                      ((∀ i j, ‖(g h - 1) i j‖ < ε) → ∀ a, x.val (a*h) = x.val a)) ∧
                    ∀ (b : C) (h : ↥H), (p b = h →
                      ∀ x : ↥M, ∃ y : ↥M,
                        (∀ a, y.val a = twist b * x.val (a*h)) ∧ F y - act b (F x) ∈ R)) ∧
                  (let lo : J := ⟨2*n-2, by omega⟩
                   let hi : J := ⟨2*n-1, by omega⟩
                   let u : ℂ := β (Units.mk0 π hp)
                   let form := fun x : J → ℂ =>
                     (∑ i : Fin (n-1), x ⟨2*i.val, by omega⟩ *
                       x ⟨2*i.val+1, by omega⟩) + x lo * x hi
                   let S := Matrix.of fun i j : J =>
                     if i = lo then (if j = hi then u else 0)
                     else if i = hi then (if j = lo then u else 0)
                     else if i = j then u * α i else 0
                   (∀ x, form (S.mulVec x) = u^2 * form x) ∧
                     S.charpoly = ∏ i : J, (Polynomial.X - Polynomial.C (u * α i))) ∧
                  ∀ (J' : Subgroup C) (Y : Submodule ℂ V) (w : V),
                    (∀ j ∈ J', p j ∈ H ∧ twist j = 1) →
                    IsCompact ((fun j => g (p j)) '' (J' : Set C)) →
                    (∀ h ∈ H, ∃ a, bor a ∧ ∃ j ∈ J', h = a * p j) →
                    R ≤ Y → (∀ b, (p b ∈ H → ∀ x ∈ Y, act b x ∈ Y)) →
                    (∀ j ∈ J', act j w - w ∈ Y) →
                    ∀ (r : ℕ) (a : Fin r → C),
                      (∀ i, bor (p (a i))) →
                      (∀ j ∈ J', ∃ d : Equiv.Perm (Fin r), ∀ i,
                        (a (d i))⁻¹ * j * a i ∈ J') →
                      (∑ i, act (a i) w) -
                        (∑ i, twist (a i) * wt (p (a i))) • w ∈ Y)) := by
  classical
  intro k G V _ _ _ _ _ n q hn ord π ψ hq hu hp ho hnorm hreps hψ h0 hne heps
  dsimp only
  intro g ρ gi hg hir α v hpairs hlo hhi hv hvK hecke L c hc hL hZ H hh
  have s : Scale k q ord π := ⟨IFreq.balls q ord π hq hu hp ho hnorm hreps,hp,ho,hnorm⟩
  have ha : Parameters hn α := ⟨hpairs,hlo,hhi⟩
  have hspec : Hspec g L H := hh
  have hm : model g := hg
  obtain ⟨r,X,R,J₀,D,hJ⟩ := Inert.build (ρ:=ρ) (ψ:=ψ) (L:=L) (c:=c) s hreps
    gi hm v hir hv hvK ha hecke hψ h0 hne heps hc hL hZ
  have hconj := IW.conjugate hn g ψ L c H D.hZ hspec
  refine ⟨hconj,D.hyper_top hJ,?_⟩
  intro C _ p ν β N hN hν
  refine ⟨IT.pullback ρ (IT.unip g) (ζ hn g ψ L c) p ν β N hN hν,?_⟩
  intro hns
  obtain ⟨W,pr,hW,hw,hQ,han⟩ := IW.witt hn L D.hL D.hZ hns
  have hM := D.descent hJ hspec hW hw hQ p (IT.twist ν β)
  exact ⟨W,pr,hW,hw,hQ,han,
    IT.act_stable ρ (IT.unip g) H (ζ hn g ψ L c) hconj p (IT.twist ν β),
    hM,IT.spectrum hn α ha (β (Units.mk0 π hp)),
    IT.compact_hecke g ρ H _ p ν β (borelH g H W) (weightH g q ord α W pr)
      (fun _ h => h.1) hM⟩
