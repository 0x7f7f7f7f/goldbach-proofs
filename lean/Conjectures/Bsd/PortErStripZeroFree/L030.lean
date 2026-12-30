import Conjectures.Bsd.PortErStripZeroFree.L009

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- PlanarCrossing/PlaneGraphs.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed

variable {W L E T A : Type}

abbrev Port (W : Type) := W × Bool

def mate (d : Port W) : Port W := (d.1, !d.2)

@[simp] lemma mate_mate (d : Port W) : mate (mate d) = d := by simp [mate]
@[simp] lemma mate_fst (d : Port W) : (mate d).1 = d.1 := rfl
@[simp] lemma mate_snd (d : Port W) : (mate d).2 = !d.2 := rfl
@[simp] lemma mate_mk (e : W) (s : Bool) : mate (e, s) = (e, !s) := rfl
lemma mate_injective : Function.Injective (mate (W := W)) := Function.Involutive.injective mate_mate
lemma mate_ne (d : Port W) : mate d ≠ d := fun h => by simpa using congrArg Prod.snd h

abbrev Net (W : Type) := Multiset (List (Port W))

def allPorts (G : Net W) : Multiset (Port W) := G.bind fun v => (v : Multiset (Port W))

@[simp] lemma allPorts_zero : allPorts (0 : Net W) = 0 := rfl
@[simp] lemma allPorts_cons (v) (G : Net W) : allPorts (v ::ₘ G) = (v : Multiset (Port W)) + allPorts G :=
  Multiset.cons_bind ..
@[simp] lemma allPorts_add (G H : Net W) : allPorts (G + H) = allPorts G + allPorts H := Multiset.add_bind ..
lemma mem_allPorts {d} {G : Net W} : d ∈ allPorts G ↔ ∃ v ∈ G, d ∈ v := by simp [allPorts]

def Paired (G : Net W) : Prop := (allPorts G).map mate = allPorts G

def loose (G : Net W) : Multiset (Port W) := (allPorts G).filter fun d => mate d ∉ allPorts G

structure Linked (G : Net W) : Prop where
  ne : ∀ v ∈ G, v ≠ []
  spread : ∀ c : W → Prop, (∀ v ∈ G, ∀ d ∈ v, ∀ d' ∈ v, c d.1 → c d'.1) →
    ∀ d ∈ allPorts G, ∀ d' ∈ allPorts G, c d.1 → c d'.1

structure IsCycle (G : Net W) (f : W → ZMod 2) : Prop where
  even : ∀ v ∈ G, (v.map fun d => f d.1).sum = 0
  supp : ∀ d, d ∉ allPorts G → f d.1 = 0

def Turns (φ : Port W → ZMod 2) : ZMod 2 → List (Port W) → ZMod 2 → Prop
  | a, [], b => a = b
  | a, d :: v, b => φ d = a ∧ Turns φ (φ (mate d)) v b

def IsBoundary (G : Net W) (f : W → ZMod 2) : Prop :=
  ∃ φ : Port W → ZMod 2, (∀ d ∈ allPorts G, f d.1 = φ d + φ (mate d)) ∧ ∀ v ∈ G, ∃ a, Turns φ a v a

def Handles (γ : ℕ) (G : Net W) : Prop :=
  ∃ Λ : (W → ZMod 2) →ₗ[ZMod 2] Fin γ → ZMod 2, ∀ f, IsCycle G f → Λ f = 0 → IsBoundary G f

def outerVertex (ls : List L) : List (Port (L ⊕ E)) := ls.reverse.map fun l => (.inl l, false)

structure IsDisc (ls : List L) (G : Net (L ⊕ E)) : Prop where
  paired : Paired (outerVertex ls ::ₘ G)
  nodup : (allPorts G).Nodup
  legs : ∀ l, (.inl l, false) ∉ allPorts G
  linked : Linked G
  plane : ∀ f, IsCycle (outerVertex ls ::ₘ G) f → IsBoundary (outerVertex ls ::ₘ G) f

structure Box (L : Type) where
  Edge : Type
  Tile : Type
  [fintype : Fintype Tile]
  ports : Tile → List (Port (L ⊕ Edge))
  legs : ∀ t l, (.inl l, false) ∉ ports t

instance fgx359_1 : FoundationFieldType (@Box.fintype) := @Box.fintype

def Box.diagrams (S : Box L) (ls : List L) : Set (Multiset S.Tile) := {R | Paired (outerVertex ls ::ₘ R.map S.ports)}

def Box.Good (S : Box L) (ls : List L) (M : ℕ) : Prop :=
  ∀ R ∈ S.diagrams ls, R.card ≤ M ∧ IsDisc ls (R.map S.ports)

def Box.Tight (S : Box L) (number : L → ℕ) (b : ℕ) : Prop :=
  ∀ ls, ∀ R ∈ S.diagrams ls, (ls.map number).count 0 = 1 → (ls.map number).Perm (List.range b)

def Box.total [CommSemiring A] (S : Box L) (ls : List L) (wt : S.Tile → A) : A :=
  ∑ᶠ R ∈ S.diagrams ls, (R.map wt).prod

def addIndex (d : Port (ℕ ⊕ E)) (y : ℕ) : Port ((ℕ × ℕ) ⊕ (E × ℕ)) := (d.1.map (·, y) (·, y), d.2)

def Box.expand (S : Box ℕ) (m : ℕ) : Box (ℕ × ℕ) where
  Edge := S.Edge × ℕ
  Tile := Σ s : S.Tile, List.Vector (Fin m) (S.ports s).length
  ports t := List.zipWith addIndex (S.ports t.1) (t.2.1.map Fin.val)
  legs t l h := by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
    rw [List.getElem_zipWith] at e
    have := List.getElem_mem (List.lt_length_left_of_zipWith hi)
    generalize (S.ports t.1)[i]'(List.lt_length_left_of_zipWith hi) = d at this e
    obtain ⟨k | k, s⟩ := d <;> simp [addIndex] at e
    exact S.legs _ _ (e.2 ▸ this)

def legWords (b : ℕ) (x : ℕ → Bool) : List (ℕ × ℕ) := (List.range b).map fun k => (k, (x k).toNat)

def Box.contraction [CommSemiring A] (S : Box ℕ) (m : ℕ) (F : S.Tile → List ℕ → A) (b : ℕ) (x : ℕ → Bool) : A :=
  (S.expand m).total (legWords b x) fun t => F t.1 (t.2.1.map Fin.val)

abbrev Counter := ℕ → ℤ

def weight (c : Counter) : ℝ := if 0 ≤ c then (-1) ^ c 1 * 2 ^ (-c 0) else 0

abbrev Series := AddMonoidAlgebra ℕ Counter

def mono (c : Counter) : Series := AddMonoidAlgebra.single c 1

structure CountedTileSet extends Box (ℕ × ℕ) where
  count : Tile → Counter
  start : Counter

structure CountedTileSet.Fits (P : CountedTileSet) (b r n : ℕ) : Prop where
  good : ∀ x, P.Good (legWords b x) (2 ^ r)
  tight : P.Tight Prod.fst b
  deg : ∀ t, (P.ports t).length ≤ 3
  card : Fintype.card P.Tile ≤ 2 ^ n
  count_le : ∀ t j, |P.count t j| ≤ 2 ^ r
  start_le : ∀ j, |P.start j| ≤ 2 ^ r
  count_zero : ∀ t j, r ≤ j → P.count t j = 0
  start_zero : ∀ j, r ≤ j → P.start j = 0

def CountedTileSet.diagramCounter (P : CountedTileSet) (R : Multiset P.Tile) : Counter := P.start + (R.map P.count).sum

def neighbour {h : ℕ} (i : Fin (2 ^ h)) (r : ℕ) : Fin (2 ^ h) := ⟨(i + 2 ^ r) % 2 ^ h, Nat.mod_lt _ (by positivity)⟩

def input (h : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ := (i + 2 ^ h * x i) % 2 ^ h ^ 3

def numLegs (h w : ℕ) : ℕ := h ^ 3 + 2 * h * w

abbrev Setting (h w : ℕ) := Fin (2 ^ h) → Fin h → Fin w → Bool

def nodeBits {h w : ℕ} (x : ℕ → ℕ) (y : Setting h w) (i : Fin (2 ^ h)) (k : ℕ) : Bool :=
  if k < h ^ 3 then (input h x i).testBit k else
    let r := (k - h ^ 3) / (2 * w)
    let p := (k - h ^ 3) % (2 * w)
    if hr : r < h then
      if hp : p < w then y i ⟨r, hr⟩ ⟨p, hp⟩
      else if hq : 2 * w - 1 - p < w then y (neighbour i r) ⟨r, hr⟩ ⟨2 * w - 1 - p, hq⟩ else false
    else false

def CountedTileSet.fillings (P : CountedTileSet) (h w : ℕ) (x : ℕ → ℕ) : Set (Setting h w × (Fin (2 ^ h) → Multiset P.Tile)) :=
  {p | ∀ i, p.2 i ∈ P.diagrams (legWords (numLegs h w) (nodeBits x p.1 i))}

def CountedTileSet.value (P : CountedTileSet) (h w : ℕ) (x : ℕ → ℕ) : ℝ := ∑ᶠ p ∈ P.fillings h w x, weight (∑ i, P.diagramCounter (p.2 i))

def CountedTileSet.Size (P : CountedTileSet) (h w V : ℕ) : Prop :=
  ∀ x, ∀ p ∈ P.fillings h w x, 0 ≤ ∑ i, P.diagramCounter (p.2 i) → ∑ i, (p.2 i).card ≤ 2 ^ h * V

def Agree (ε a b : ℝ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

end GaussianFoundations.Seed
end
end

-- PlanarCrossing/CompressionStatements.lean
section
open Classical Filter

noncomputable section

namespace GaussianFoundations.Seed

variable {L E E' : Type}

def Below (m ℓ : ℕ) (ys : List ℕ) : Prop := ys.length = ℓ ∧ ∀ y ∈ ys, y < m

inductive Plane (m : ℕ) : ℕ → ℕ → (List ℕ → ℕ) → Prop
  | cap {k : ℕ} {F : List ℕ → ℕ} : (∀ a < m, F [a] ≤ 1) → Plane m (k + 1) 1 F
  | merge {k i j : ℕ} {F G : List ℕ → ℕ} (t : ℕ → ℕ → ℕ → Bool) : Plane m k (i + j + 1) G →
      (∀ u v, Below m i u → Below m j v → ∀ a < m, ∀ b < m,
        F (u ++ a :: b :: v) = ∑ c ∈ Finset.range m, if t a b c then G (u ++ c :: v) else 0) →
      Plane m (k + 1) (i + j + 2) F
  | split {k i j : ℕ} {F G : List ℕ → ℕ} (t : ℕ → ℕ → ℕ → Bool) : Plane m k (i + j + 2) G →
      (∀ u v, Below m i u → Below m j v → ∀ a < m, F (u ++ a :: v) =
        ∑ b ∈ Finset.range m, ∑ c ∈ Finset.range m, if t a b c then G (u ++ b :: c :: v) else 0) →
      Plane m (k + 1) (i + j + 1) F

def assign {ℓ q m : ℕ} (ys : List ℕ) (z : Fin q → Fin m) : Fin ℓ ⊕ Fin q → ℕ :=
  Sum.elim (fun i => ys.getD i 0) fun i => z i

def GridClaim : Prop :=
  ∀ (m ℓ q s a : ℕ) (test : Fin s → (Fin ℓ ⊕ Fin q → ℕ) → Prop), 1 ≤ m → 1 ≤ ℓ →
    (∀ c, ∃ S : Finset (Fin ℓ ⊕ Fin q), S.card ≤ a ∧ DependsOn (test c) S) →
    ∃ F, Plane (m ^ (a + 1)) (4 * (ℓ + q + 1) * (s + 1)) ℓ F ∧
      ∀ ys, Below m ℓ ys → F ys = Nat.card {z : Fin q → Fin m // ∀ c, test c (assign ys z)}

def IsPatch (m Q ℓ : ℕ) (F : List ℕ → ℕ) : Prop :=
  ∃ (q : ℕ) (nb : Fin ℓ ⊕ Fin q → Finset (Fin ℓ ⊕ Fin q)) (ok : Fin ℓ ⊕ Fin q → Fin ℓ ⊕ Fin q → ℕ → ℕ → Prop),
    ℓ + q ≤ Q ∧ (∀ p, (nb p).card ≤ 4) ∧ (∀ p p', p' ∈ nb p → p ∈ nb p') ∧ ∀ ys, Below m ℓ ys →
      F ys = Nat.card {z : Fin q → Fin m // ∀ p, ∀ p' ∈ nb p, ok p p' (assign ys z p) (assign ys z p')}

structure Term where
  j : ℕ
  ν : ℤ
  neg : Bool
  error : Bool
  k : ℕ
  N : List ℕ → ℕ

def Term.value (τ : Term) (ys : List ℕ) : ℝ := (-1) ^ τ.neg.toNat * 2 ^ τ.ν * τ.N ys

def TreesClaim : Prop :=
  CrossingBuilt → ∃ C : ℕ, 1 ≤ C ∧ ∀ Q : ℕ, ∃ K : ℕ, ∀ B : ℕ, ∃ K' : ℕ, ∀ᶠ n : ℕ in atTop, ∀ ℓ F, 1 ≤ ℓ → IsPatch (2 ^ n) Q ℓ F →
    ∃ (s : ℕ) (τ : Fin s → Term), s ≤ 2 ^ (C * n) ∧
      (∀ i, Plane (2 ^ (C * n)) (τ i).k ℓ (τ i).N ∧ (τ i).j ≤ K' * n ∧ -(K' * n : ℤ) ≤ (τ i).ν ∧
        if (τ i).error then (τ i).k ≤ K ∧ (τ i).ν ≤ -(B * n : ℤ) else (τ i).k ≤ C * ℓ ∧ (τ i).ν ≤ K * n) ∧
      ∀ ys, Below (2 ^ n) ℓ ys → (F ys : ℝ) = ∑ i, 2 ^ (τ i).j * (τ i).value ys ∧
        ∀ j, ∃ z : ℤ, ∑ i with (τ i).j = j, (τ i).value ys = z

def rename (f : E → E') (v : List (Port (L ⊕ E))) : List (Port (L ⊕ E')) := v.map fun d => (d.1.map id f, d.2)

def LabelledPlaneGraphStatement : Prop :=
  ∃ C : ℕ, ∀ b M : ℕ, 1 ≤ b → ∃ (Λ : Type) (N : Finset (List (Port (ℕ ⊕ Λ)))), N.card ≤ (M + b + 1) ^ C ∧
    (∀ v ∈ N, v.length ≤ 3 ∧ ∀ l, (.inl l, false) ∉ v) ∧
    (∀ G : Net (ℕ ⊕ Λ), (∀ v ∈ G, v ∈ N) → Paired (outerVertex (List.range b) ::ₘ G) →
      G.card ≤ C * M ∧ IsDisc (List.range b) G) ∧
    (∀ (ls : List ℕ) (G : Net (ℕ ⊕ Λ)), (∀ v ∈ G, v ∈ N) → Paired (outerVertex ls ::ₘ G) → ls.count 0 = 1 →
      ls.Perm (List.range b)) ∧
    ∀ (E : Type) (G : Net (ℕ ⊕ E)), IsDisc (List.range b) G → G.card ≤ M → (∀ v ∈ G, v.length ≤ 3) →
      ∃ f : E → Λ, (∀ v ∈ G, rename f v ∈ N) ∧
        ∀ f' : E → Λ, (∀ v ∈ G, rename f' v ∈ N) → ∀ v ∈ G, rename f' v = rename f v

def DivisionClaim : Prop :=
  ∀ g : ℕ, ∃ Q : ℕ, ∀ (E : Type) (N : Finset (List (Port (ℕ ⊕ E)))), (∀ v ∈ N, v.length ≤ 3) →
    ∃ (Λ : Type) (Ps : Finset (Net (ℕ ⊕ E × Λ))), Ps.card ≤ (N.card + 2) ^ Q ∧
      (∀ p ∈ Ps, p ≠ 0 ∧ p.card ≤ Q ∧ Linked p ∧ ∀ v ∈ p, rename Prod.fst v ∈ N) ∧
      ∀ (ls : List ℕ) (G : Net (ℕ ⊕ E)), IsDisc ls G → (∀ v ∈ G, v ∈ N) →
        ∃ H₀ : Multiset (Net (ℕ ⊕ E × Λ)), g * (H₀.map fun p => (loose p).card).sum ≤ G.card + g * ls.length ∧
          ∀ H, ((∀ p ∈ H, p ∈ Ps) ∧ H.join.map (rename Prod.fst) = G ∧ Paired (outerVertex ls ::ₘ H.join)) ↔ H = H₀

def ContractClaim : Prop :=
  ∀ (E : Type) (p : Net (ℕ ⊕ E)), ∃ v : List (Port (ℕ ⊕ E)), (v : Multiset _) = loose p ∧
    ∀ (ls : List ℕ) (G : Net (ℕ ⊕ E)), ls ≠ [] → p ≠ 0 → Linked p → IsDisc ls (p + G) → IsDisc ls (v ::ₘ G)

def CutClaim : Prop :=
  ∀ g : ℕ, ∃ Q : ℕ, ∀ (P : CountedTileSet) (b M m : ℕ) (Z : Finset Counter), 1 ≤ b → (∀ x, P.Good (legWords b x) M) →
    (∀ t, (P.ports t).length ≤ 3) → (∀ t, P.count t ∈ Z) → 3 * Fintype.card P.Tile + 2 ≤ m →
    ∃ (S : Box ℕ) (parts : S.Tile → Multiset Counter) (F : S.Tile → List ℕ → ℕ),
      S.Good (List.range b) (Q * M) ∧ S.Tight id b ∧ Fintype.card S.Tile ≤ (M + b + Z.card + 1) ^ Q ∧
      (∀ s, parts s ≠ 0 ∧ (parts s).card ≤ Q ∧ (∀ c ∈ parts s, c ∈ Z) ∧ 1 ≤ (S.ports s).length ∧
        IsPatch m Q (S.ports s).length (F s)) ∧
      (∀ G ∈ S.diagrams (List.range b),
        g * (G.map fun s => (S.ports s).length).sum ≤ (G.map fun s => (parts s).card).sum + g * b) ∧
      ∀ x, P.total (legWords b x) (fun t => mono (P.count t)) =
        S.contraction m (fun s ys => F s ys • mono (parts s).sum) b x

def DrawClaim : Prop :=
  ∀ (S : Box ℕ) (b M m m' K : ℕ) (Tag : Type) [Fintype Tag] (shape : Tag → S.Tile) (count : Tag → Counter)
    (k : Tag → ℕ) (N : Tag → List ℕ → ℕ), 1 ≤ b → 2 ≤ m → m ≤ m' → S.Good (List.range b) M → S.Tight id b →
    (∀ τ, k τ ≤ K ∧ Plane m' (k τ) (S.ports (shape τ)).length (N τ)) →
    ∃ (P : Box (ℕ × ℕ)) (c : P.Tile → Counter), (∀ x, P.Good (legWords b x) (K * M)) ∧ P.Tight Prod.fst b ∧
      Fintype.card P.Tile ≤ Fintype.card Tag * K * m' ^ 3 ∧
      (∀ t, (P.ports t).length ≤ 3 ∧ (c t = 0 ∨ ∃ τ, c t = count τ)) ∧
      (∀ x, ∀ R ∈ P.diagrams (legWords b x), ∃ G : Multiset Tag, G.map shape ∈ S.diagrams (List.range b) ∧
        (R.map c).sum = (G.map count).sum ∧ R.card ≤ (G.map k).sum) ∧
      ∀ x, P.total (legWords b x) (fun t => mono (c t)) =
        S.contraction m (fun s ys => ∑ τ, if shape τ = s then N τ ys • mono (count τ) else 0) b x

def RoundClaim : Prop :=
  ∃ C : ℕ, ∀ g : ℕ, ∃ K : ℕ, ∀ (h w r n V : ℕ) (P : CountedTileSet), 1 ≤ h → K ≤ r → r ^ 3 ≤ n → n ≤ 2 ^ r →
    C * numLegs h w ≤ V → K ≤ V → V ≤ 2 ^ r → P.Fits (numLegs h w) r n → P.Size h w (g * V) →
    ∃ P' : CountedTileSet, P'.Fits (numLegs h w) (r + K) (C * n) ∧ P'.Size h w V ∧
      ∀ x, Agree (2⁻¹ ^ n) (P'.value h w x) (P.value h w x)

end GaussianFoundations.Seed
end
end

-- PlanarCrossing/Machines.lean
section
open Classical Filter

noncomputable section

namespace GaussianFoundations.Seed

inductive Circuit {Ω : Type} (n : ℕ) (inputs : Set (Ω → Bool)) : List (Ω → Bool) → Prop
  | nil : Circuit n inputs []
  | input {f : Ω → Bool} {l : List (Ω → Bool)} : f ∈ inputs → Circuit n inputs l → Circuit n inputs (f :: l)
  | gate {f : Ω → Bool} {l : List (Ω → Bool)} (args : List (Ω → Bool)) : args ⊆ l → args.length ≤ n →
      (∀ ω ω', (∀ g ∈ args, g ω = g ω') → f ω = f ω') → Circuit n inputs l → Circuit n inputs (f :: l)

def Fast (h n K : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ L, h ≤ L → 2 ≤ L → (∀ v : Fin 3 → Fin (2 ^ L), f (v 0) (v 1) (v 2) < 2 ^ L ^ K) ∧
    ∀ j, ∃ l, Circuit n {g | ∃ i k, g = fun v : Fin 3 → Fin (2 ^ L) => (v i : ℕ).testBit k} l ∧ l.length ≤ L ^ K ∧
      (fun v : Fin 3 → Fin (2 ^ L) => (f (v 0) (v 1) (v 2)).testBit j) ∈ l

structure Guess where
  len : ℕ
  sign : ℕ → ℕ
  share : ℕ → ℕ

def Guess.wt (M : Guess) (a : ℕ) : ℝ := (-1) ^ M.sign a * 2⁻¹ ^ M.share a

structure Guess.Fits (M : Guess) (h n K : ℕ) : Prop where
  len_le : M.len ≤ h ^ K
  share_le : ∀ a, M.share a ≤ h ^ K
  sign : Fast h n K fun a _ _ => M.sign a
  share : Fast h n K fun a _ _ => M.share a

structure Machine extends Guess where
  ok : ℕ → ℕ → ℕ → Bool

def Machine.value (M : Machine) (h w : ℕ) (x : ℕ → ℕ) : ℝ :=
  ∑ a : Fin (2 ^ h) → Fin (2 ^ M.len),
    if ∀ i : Fin (2 ^ h), M.ok (input h x i) (a i) (∑ r ∈ Finset.range h, (a (neighbour i r) : ℕ) % 2 ^ w * 2 ^ (w * r))
    then ∏ i, M.wt (a i) else 0

structure Machine.Fits (M : Machine) (h n K : ℕ) : Prop where
  guess : M.toGuess.Fits h n K
  ok : Fast h n K fun u a z => (M.ok u a z).toNat

structure Post extends Guess where
  ok : ℕ → ℕ → Bool
  send : ℕ → ℕ → ℕ → ℕ
  recv : ℕ → ℕ → ℕ → ℕ

def Post.value (M : Post) (h V : ℕ) (x : ℕ → ℕ) : ℝ :=
  ∑ a : Fin (2 ^ h) → Fin (2 ^ M.len),
    if (∀ i : Fin (2 ^ h), M.ok (input h x i) (a i)) ∧
      ∑ i : Fin (2 ^ h), ∑ j ∈ Finset.range V, ({M.send (input h x i) (a i) j} : Multiset ℕ) =
      ∑ i : Fin (2 ^ h), ∑ j ∈ Finset.range V, {M.recv (input h x i) (a i) j}
    then ∏ i, M.wt (a i) else 0

structure Post.Fits (M : Post) (h n K : ℕ) : Prop where
  guess : M.toGuess.Fits h n K
  ok : Fast h n K fun u a _ => (M.ok u a).toNat
  send : Fast h n K M.send
  recv : Fast h n K M.recv
  send_lt : ∀ u a j, M.send u a j < 2 ^ h ^ 6
  recv_lt : ∀ u a j, M.recv u a j < 2 ^ h ^ 6

structure Report where
  deg : ℕ → ℕ
  word : ℕ → ℕ → ℕ
  side : ℕ → ℕ → Bool
  plus : ℕ → ℕ → ℕ
  minus : ℕ → ℕ → ℕ

def Report.ports (R : Report) (a : ℕ) : List (Port ℕ) := (List.range (R.deg a)).map fun j => (R.word a j, R.side a j)

def Report.count (R : Report) (h a : ℕ) : Counter := fun j => if j < h then R.plus a j - R.minus a j else 0

structure Report.Fits (R : Report) (h n K V : ℕ) (dom : ℕ → Prop) : Prop where
  deg : Fast h n K fun a _ _ => R.deg a
  word : Fast h n K fun a j _ => R.word a j
  side : Fast h n K fun a j _ => (R.side a j).toNat
  plus : Fast h n K fun a j _ => R.plus a j
  minus : Fast h n K fun a j _ => R.minus a j
  deg_le : ∀ a, dom a → R.deg a ≤ V
  word_lt : ∀ a, dom a → ∀ j < R.deg a, R.word a j < 2 ^ h ^ 4
  count_lt : ∀ a, dom a → ∀ j < h, R.plus a j < 2 ^ h ^ 2 ∧ R.minus a j < 2 ^ h ^ 2

structure GaloisData where
  valid : ℕ → Bool
  key : ℕ → ℕ
  item : Report
  node : Report

structure GaloisData.Fits (S : GaloisData) (h n K V : ℕ) : Prop where
  valid : Fast h n K fun a _ _ => (S.valid a).toNat
  key : Fast h n K fun a _ _ => S.key a
  item : S.item.Fits h n K V fun a => S.valid a
  node : S.node.Fits h n K V fun u => u < 2 ^ h ^ 3
  valid_lt : ∀ a, S.valid a → a < 2 ^ h ^ K ∧ S.key a < 2 ^ h ^ 4

def GaloisData.systemCounterSum (S : GaloisData) (h : ℕ) (x : ℕ → ℕ) (R : Finset ℕ) : Counter :=
  ∑ i ∈ Finset.range (2 ^ h), S.node.count h (input h x i) + ∑ a ∈ R, S.item.count h a

def GaloisData.runs (S : GaloisData) (h : ℕ) (x : ℕ → ℕ) : Set (Finset ℕ) :=
  {R | (∀ a ∈ R, S.valid a) ∧ 0 ≤ S.systemCounterSum h x R ∧
    Paired (((Multiset.range (2 ^ h)).map fun i => S.node.ports (input h x i)) + R.val.map S.item.ports)}

def GaloisData.value (S : GaloisData) (h : ℕ) (x : ℕ → ℕ) : ℝ := ∑ᶠ R ∈ S.runs h x, weight (S.systemCounterSum h x R)

def GaloisData.Small (S : GaloisData) (h V : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ R ∈ S.runs h x, Set.InjOn S.key R ∧ ∑ a ∈ R, (S.item.deg a + 1) ≤ 2 ^ h * V

def MachineClaim : Prop :=
  ∀ K : ℕ, ∃ K' : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n w w' : ℕ) (M : Machine) (half : Bool), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h →
    w < w' → w' ≤ h ^ K → M.Fits h n K →
    ∃ P : CountedTileSet, P.Fits (numLegs h w') (K' * t) (K' * n) ∧ ∀ x, P.value h w' x = M.value h w x + half.toNat / 2

def SortClaim : Prop :=
  ∀ K : ℕ, ∃ K' : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n B : ℕ) (M : Post), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h → B ≤ K →
    M.Fits h n K → ∃ M' : Machine, M'.Fits h n K' ∧ ∀ x, M'.value h (h ^ (B + 10)) x = M.value h (h ^ B) x

def PackClaim : Prop :=
  ∀ K : ℕ, ∃ K' : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n B : ℕ) (S : GaloisData), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h → B ≤ K →
    S.Fits h n K (h ^ B) → ∃ M : Post, M.Fits h n K' ∧
      ∀ x, S.Small h (h ^ B) x → Agree (1 / 10) (M.value h (h ^ (B + 1)) x) (S.value h x)

def globalPorts {E : Type} (h w i : ℕ) (v : List (Port ((ℕ × ℕ) ⊕ E))) :
    List (Port ((ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ ℕ × E))) :=
  v.map fun d => match d.1 with
    | .inr e => (.inr (.inr (i, e)), d.2)
    | .inl (k, y) =>
      if k < h ^ 3 then (.inl (i, k, y), true) else
        let r := (k - h ^ 3) / (2 * w)
        let p := (k - h ^ 3) % (2 * w)
        if p < w then (.inr (.inl (i, k, y)), true)
        else (.inr (.inl ((i + 2 ^ r) % 2 ^ h, h ^ 3 + 2 * w * r + (2 * w - 1 - p), y)), false)

def CountedTileSet.Placed (P : CountedTileSet) (h w : ℕ) : Type :=
  Fin (2 ^ h) × {t : P.Tile // ∀ k y s, (.inl (k, y), s) ∈ P.ports t → k < numLegs h w ∧ y < 2}

instance (P : CountedTileSet) (h w : ℕ) : Fintype (P.Placed h w) := inferInstanceAs (Fintype (_ × _))

def CountedTileSet.Placed.ports {P : CountedTileSet} {h w : ℕ} (t : P.Placed h w) := globalPorts h w t.1 (P.ports t.2.1)

def inputLegs (h : ℕ) (x : ℕ → ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (2 ^ h)).flatMap fun i => (List.range (h ^ 3)).map fun k => (i, k, ((input h x i).testBit k).toNat)

def CountedTileSet.surfaces (P : CountedTileSet) (h w : ℕ) (x : ℕ → ℕ) : Set (Multiset (P.Placed h w)) :=
  {R | Paired (outerVertex (inputLegs h x) ::ₘ R.map CountedTileSet.Placed.ports)}

def CountedTileSet.frameTotalCount (P : CountedTileSet) {h w : ℕ} (R : Multiset (P.Placed h w)) : Counter :=
  2 ^ h • P.start + (R.map fun t => P.count t.2.1).sum

def SurfaceClaim : Prop :=
  ∀ (P : CountedTileSet) (h w M : ℕ) (x : ℕ → ℕ), 1 ≤ h → (∀ y, P.Good (legWords (numLegs h w) y) M) →
    P.Tight Prod.fst (numLegs h w) → P.value h w x = ∑ᶠ R ∈ P.surfaces h w x, weight (P.frameTotalCount R) ∧
    ∀ R ∈ P.surfaces h w x, (allPorts (R.map CountedTileSet.Placed.ports)).Nodup ∧
      Handles (2 ^ h * h) (R.map CountedTileSet.Placed.ports) ∧ (∀ R' ≤ R, Paired (R'.map CountedTileSet.Placed.ports) → R' = 0) ∧
      ∀ V, P.Size h w V → 0 ≤ P.frameTotalCount R → R.card ≤ 2 ^ h * V

def UniversalClaim : Prop :=
  ∃ C : ℕ, ∀ B : ℕ, ∃ K : ℕ, ∀ᶠ t : ℕ in atTop, ∀ h w : ℕ, h = 16 ^ t → w ≤ h ^ B →
    ∃ S : GaloisData, S.Fits h (2 ^ t) K (h ^ (B + C)) ∧ ∀ P : CountedTileSet, P.Fits (numLegs h w) h h → P.Size h w (h ^ B) →
      ∃ x, S.Small h (h ^ (B + C)) x ∧ S.value h x = P.value h w x

def NarrowClaim : Prop :=
  ∀ C : ℕ, ∃ B K : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n w : ℕ) (P : CountedTileSet), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h → w ≤ h ^ (B + C) →
    P.Fits (numLegs h w) h n → P.Size h w (h ^ (B + C)) →
    ∃ S : GaloisData, S.Fits h n K (h ^ B) ∧ ∀ x, S.Small h (h ^ B) x ∧ S.value h x = P.value h w x

end GaussianFoundations.Seed
end
end

-- PlanarCrossing/Division/Defs.lean
section
open Finset

namespace GaussianFoundations.Seed.Division

def fld (w y i : ℕ) : ℕ := y / 2 ^ (w * i) % 2 ^ w

section Stage

variable (g N : ℕ) (Y : Finset ℕ) (own : ℕ → ℕ → ℕ) (nb : ℕ → ℕ → ℕ → ℕ) (t : ℕ)

def mass (A : ℕ) : ℕ :=
  ∑ y ∈ Y, if own y t % N = A then 1 + g * ∑ j ∈ range 3, (if nb y j t % N = A then 0 else 1) else 0

def pull (A B : ℕ) : ℕ :=
  ∑ y ∈ Y, if own y t % N = A then ∑ j ∈ range 3, (if nb y j t = B ∧ nb y j (t + 1) % N = B % N then 1 else 0) else 0

def Choice (x B : ℕ) : Prop :=
  B = own x t ∨ mass g N Y own nb t (own x t % N) ≤ 12 * g * pull N Y own nb t (own x t % N) B

def Step (x : ℕ) : Prop :=
  own x t / N = mass g N Y own nb t (own x t % N) ∧
    ∃ B, Choice g N Y own nb t x B ∧ own x (t + 1) % N = B % N ∧ ∀ B', Choice g N Y own nb t x B' → B' ≤ B

end Stage

structure Par where
  k : ℕ
  a : ℕ

namespace Par

variable {L E : Type} (p : Par) (ports : ℕ → List (Port (L ⊕ E)))

def s : ℕ := 17 * (p.k + 2)

def Q : ℕ := 2 ^ (69 * (p.k + 2))

def d : ℕ := p.a + 69 * (p.k + 2) + 1

def hb : ℕ := p.d * (p.s + 1)

def vert (y : ℕ) : ℕ := fld p.hb y 4

def nb (y j t : ℕ) : ℕ := fld p.d (fld p.hb y j) t

def own (y t : ℕ) : ℕ := p.nb y 3 t

def labelledPorts (y : ℕ) : List (Port (L ⊕ E × ℕ × ℕ)) :=
  (ports (p.vert y)).mapIdx fun j d =>
    (d.1.map id (·, if d.2 then (fld p.hb y 3, fld p.hb y j) else (fld p.hb y j, fld p.hb y 3)), d.2)

structure Passes (X : Finset ℕ) : Prop where
  nonempty : X.Nonempty
  lt : ∀ y ∈ X, y < 2 ^ (p.hb * 5)
  idle : ∀ y ∈ X, ∀ j < 3, (∀ e b, (ports (p.vert y))[j]? ≠ some (.inr e, b)) → fld p.hb y j = fld p.hb y 3
  first : ∀ y ∈ X, p.own y 0 % 2 ^ p.a = p.vert y
  step : ∀ y ∈ X, ∀ t < p.s, Step (2 ^ p.k) (2 ^ p.a) X p.own p.nb t y
  inside : ∀ y ∈ X, ∀ t ≤ p.s, ∃ y' ∈ X, p.vert y' = p.own y t % 2 ^ p.a
  last : ∀ y ∈ X, p.own y p.s < 2 ^ p.a
  one : ∀ y ∈ X, ∀ y' ∈ X, p.own y' p.s = p.own y p.s

end Par

structure OnSurface {L E : Type} (ports : ℕ → List (Port (L ⊕ E))) (G : Finset ℕ) (ls : List L) (γ : ℕ) : Prop where
  deg : ∀ v ∈ G, (ports v).length ≤ 3
  legs : ∀ v ∈ G, ∀ l, (.inl l, false) ∉ ports v
  nodup : (allPorts (G.val.map ports)).Nodup
  paired : Paired (outerVertex ls ::ₘ G.val.map ports)
  handles : Handles γ (G.val.map ports)

def PiecesClaim : Prop :=
  ∀ (L E : Type) (p : Par) (ports : ℕ → List (Port (L ⊕ E))) (G : Finset ℕ) (ls : List L) (γ : ℕ),
    OnSurface ports G ls γ → (∀ v ∈ G, v < 2 ^ p.a) → ∃ H₀ : Finset (Finset ℕ),
      (∀ H : Multiset (Finset ℕ), ((∀ X ∈ H, p.Passes ports X) ∧ (H.bind Finset.val).map p.vert = G.val ∧
        Paired (outerVertex ls ::ₘ (H.bind Finset.val).map (p.labelledPorts ports))) ↔ H = H₀.val) ∧
      (∀ X ∈ H₀, X.card ≤ p.Q ∧ ((∀ v ∈ G, ports v ≠ []) → Linked (X.val.map (p.labelledPorts ports)))) ∧
      2 ^ p.k * ∑ X ∈ H₀, (loose (X.val.map (p.labelledPorts ports))).card ≤ 2 * G.card + γ * p.Q + 2 ^ p.k * ls.length

end GaussianFoundations.Seed.Division
end

-- PlanarCrossing/Circuit/PropertyCircuits.lean
section
open Classical

namespace GaussianFoundations.Seed.Circ

variable {Ω Ω' α β : Type}

def Has (n : ℕ) (inp : Set (Ω → Bool)) (D : Set Ω) (s : ℕ) (A : Set (Ω → Prop)) : Prop :=
  ∃ l, Circuit n inp l ∧ l.length ≤ s ∧ ∀ P ∈ A, ∃ g ∈ l, ∀ ω ∈ D, (g ω = true ↔ P ω)

section Has

variable {n n' s s' : ℕ} {inp : Set (Ω → Bool)} {D : Set Ω} {A B : Set (Ω → Prop)} {P : Ω → Prop}

lemma Has.empty : Has n inp D 0 ∅ := ⟨[], .nil, le_rfl, by simp⟩

lemma Has.mono (h : Has n inp D s A) (hs : s ≤ s') (hA : ∀ P ∈ B, ∃ Q ∈ A, ∀ ω ∈ D, (Q ω ↔ P ω)) :
    Has n inp D s' B := by
  obtain ⟨l, hl, hl', h⟩ := h
  refine ⟨l, hl, hl'.trans hs, fun P hP => ?_⟩
  obtain ⟨Q, hQ, e⟩ := hA P hP
  obtain ⟨g, hg, e'⟩ := h Q hQ
  exact ⟨g, hg, fun ω hω => (e' ω hω).trans (e ω hω)⟩

lemma Has.subset (h : Has n inp D s A) (hs : s ≤ s') (hA : B ⊆ A) : Has n inp D s' B :=
  h.mono hs fun P hP => ⟨P, hA hP, by simp⟩

lemma Has.input (h : Has n inp D s A) {g} (hg : g ∈ inp) : Has n inp D (s + 1) (insert (g · = true) A) := by
  obtain ⟨l, hl, hl', h⟩ := h
  refine ⟨g :: l, .input hg hl, by simpa, ?_⟩
  rintro P (rfl | hP)
  · exact ⟨g, by simp, by simp⟩
  · exact (h P hP).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

lemma Has.gate (h : Has n inp D s A) (args : List (Ω → Prop)) (ha : ∀ Q ∈ args, Q ∈ A) (hn : args.length ≤ n)
    (hP : ∀ ω ∈ D, ∀ ω' ∈ D, (∀ Q ∈ args, (Q ω ↔ Q ω')) → P ω → P ω') : Has n inp D (s + 1) (insert P A) := by
  obtain ⟨l, hl, hl', h⟩ := h
  choose! G hG e using h
  refine ⟨(fun ω => decide (∃ ω' ∈ D, (∀ Q ∈ args, G Q ω' = G Q ω) ∧ P ω')) :: l,
    .gate (args.map G) ?_ (by simpa) ?_ hl, by simpa, ?_⟩
  · intro g hg
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hg
    exact hG Q (ha Q hQ)
  · intro ω ω' h
    rw [List.forall_mem_map] at h
    rw [decide_eq_decide]
    simp +contextual only [h]
  · rintro Q (rfl | hQ)
    · refine ⟨_, List.mem_cons_self, fun ω hω => ?_⟩
      rw [decide_eq_true_eq]
      refine ⟨fun ⟨ω', hω', h, h'⟩ => hP ω' hω' ω hω (fun R hR => ?_) h', fun h => ⟨ω, hω, by simp, h⟩⟩
      rw [← e R (ha R hR) ω hω, ← e R (ha R hR) ω' hω', h R hR]
    · exact ⟨G Q, List.mem_cons_of_mem _ (hG Q hQ), e Q hQ⟩

lemma Has.subst {inp' : Set (Ω' → Bool)} {D' : Set Ω'} {B : Set (Ω' → Prop)} (h : Has n inp D s A)
    (h' : Has n' inp' D' s' B) (hn : n' ≤ n) (φ : Ω → Ω') (hφ : ∀ ω ∈ D, φ ω ∈ D')
    (hi : ∀ g ∈ inp', g ∘ φ ∈ inp ∨ (fun ω => g (φ ω) = true) ∈ A) :
    Has n inp D (s + s') (A ∪ (· ∘ φ) '' B) := by
  obtain ⟨l, hl, hl', h'⟩ := h'
  have key : Has n inp D (s + l.length) (A ∪ {P | ∃ g ∈ l, P = fun ω => g (φ ω) = true}) := by
    clear hl' h'
    have sub (f) (l : List (Ω' → Bool)) : A ∪ {P | ∃ g ∈ f :: l, P = fun ω => g (φ ω) = true} ⊆
        insert (fun ω => f (φ ω) = true) (A ∪ {P | ∃ g ∈ l, P = fun ω => g (φ ω) = true}) := by
      intro P; simp; tauto
    induction hl with
    | nil => simpa using h
    | @input f l hf _ ih =>
      rcases hi f hf with hf | hf
      · exact (ih.input hf).subset le_rfl (sub f l)
      · exact ih.subset (by simp) ((sub f l).trans (Set.insert_subset (.inl hf) subset_rfl))
    | @gate f l args ha hn' hf _ ih =>
      refine (ih.gate (args.map fun g ω => g (φ ω) = true) ?_ (by simpa using hn'.trans hn) ?_).subset le_rfl (sub f l)
      · rw [List.forall_mem_map]; exact fun g hg => .inr ⟨g, ha hg, rfl⟩
      · intro ω _ ω' _ e
        rw [List.forall_mem_map] at e
        rw [hf (φ ω) (φ ω') fun g hg => Bool.eq_iff_iff.2 (e g hg)]; exact id
  refine key.mono (by omega) ?_
  rintro P (hP | ⟨P, hP, rfl⟩)
  · exact ⟨P, .inl hP, by simp⟩
  · obtain ⟨g, hg, e⟩ := h' P hP
    exact ⟨_, .inr ⟨g, hg, rfl⟩, fun ω hω => e _ (hφ ω hω)⟩

lemma Has.union (h : Has n inp D s A) (h' : Has n inp D s' B) : Has n inp D (s + s') (A ∪ B) := by
  simpa using h.subst h' le_rfl id (fun _ => id) fun _ => .inl

end Has

class Ctx (Ω : Type) where
  same : Ω → Ω → Prop
  fan : Ω → ℕ
  size : Ω → ℕ
  inp : Set (Ω → Bool)
  two_le_fan : ∀ ω, 2 ≤ fan ω
  two_le_size : ∀ ω, 2 ≤ size ω

open Ctx

variable [Ctx Ω] [Ctx Ω']

instance : Ctx (Ω × ℕ) where
  same x y := same x.1 y.1 ∧ y.2 = x.2
  fan x := fan x.1
  size x := max (size x.1) x.2
  inp := (· ∘ Prod.fst) '' inp
  two_le_fan x := two_le_fan x.1
  two_le_size x := le_max_of_le_left (two_le_size x.1)

structure With (Ω : Type) where
  old : Ω
  val : ℕ

instance : Ctx (With Ω) where
  same x y := same x.old y.old
  fan x := fan x.old
  size x := max (size x.old) x.val.size
  inp := (· ∘ With.old) '' inp ∪ Set.range fun k x => x.val.testBit k
  two_le_fan x := two_le_fan x.old
  two_le_size x := le_max_of_le_left (two_le_size x.old)

def dom (ω₀ : Ω) (L : ℕ) : Set Ω := {ω | same ω₀ ω ∧ size ω ≤ L}

def Joint (A : Set (Ω → Prop)) : Prop := ∃ K, ∀ (ω₀ : Ω) L, size ω₀ ≤ L → Has (fan ω₀) inp (dom ω₀ L) (L ^ K) A

def Test (P : Ω → Prop) : Prop := Joint {P}

def Tame (q : Ω → ℕ) : Prop := ∃ K, ∀ ω, q ω ≤ size ω ^ K

def bits (f : Ω → ℕ) : Set (Ω → Prop) := Set.range fun j ω => (f ω).testBit j = true

structure Easy (f : Ω → ℕ) : Prop where
  tame : Tame fun ω => (f ω).size
  joint : Joint (bits f)

structure Short (q : Ω → ℕ) : Prop where
  tame : Tame q
  easy : Easy q

structure Fixed (f : Ω → α) : Prop where
  eq : ∀ ω₀ ω, same ω₀ ω → f ω = f ω₀

structure Proj (π : Ω → Ω') : Prop where
  same : ∀ ω₀ ω, same ω₀ ω → same (π ω₀) (π ω)
  fan : ∀ ω, fan (π ω) ≤ fan ω
  size : ∀ ω, size (π ω) ≤ size ω
  inp : ∀ g ∈ inp, g ∘ π ∈ inp

lemma Proj.id : Proj fun ω : Ω => ω := ⟨fun _ _ h => h, fun _ => le_rfl, fun _ => le_rfl, fun _ h => h⟩

lemma Proj.fst {π : Ω → Ω' × ℕ} (h : Proj π) : Proj fun ω => (π ω).1 :=
  ⟨fun _ _ e => (h.same _ _ e).1, h.fan, fun ω => le_of_max_le_left (h.size ω), fun g hg => h.inp _ ⟨g, hg, rfl⟩⟩

lemma Proj.old {π : Ω → With Ω'} (h : Proj π) : Proj fun ω => (π ω).old :=
  ⟨h.same, h.fan, fun ω => le_of_max_le_left (h.size ω), fun g hg => h.inp _ (.inl ⟨g, hg, rfl⟩)⟩

lemma Proj.pair {Ω'' : Type} [Ctx Ω''] {π : Ω → Ω'} {σ : Ω → Ω'' × ℕ} (h : Proj π) (h' : Proj σ) :
    Proj fun ω => (π ω, (σ ω).2) :=
  ⟨fun _ _ e => ⟨h.same _ _ e, (h'.same _ _ e).2⟩, h.fan, fun ω => max_le (h.size ω) (le_of_max_le_right (h'.size ω)),
    by rintro _ ⟨g, hg, rfl⟩; exact h.inp g hg⟩

lemma Fixed.const (c : α) : Fixed fun _ : Ω => c := ⟨fun _ _ _ => rfl⟩

lemma Fixed.app {f : Ω → α → β} {a : Ω → α} (hf : Fixed f) (ha : Fixed a) : Fixed fun ω => f ω (a ω) :=
  ⟨fun _ _ e => by rw [hf.eq _ _ e, ha.eq _ _ e]⟩

lemma Fixed.comp (f : α → β) {a : Ω → α} (ha : Fixed a) : Fixed fun ω => f (a ω) := (Fixed.const f).app ha

lemma Fixed.snd {π : Ω → Ω' × ℕ} (h : Proj π) : Fixed fun ω => (π ω).2 := ⟨fun _ _ e => (h.same _ _ e).2⟩

variable {π : Ω → Ω'} {P Q : Ω → Prop} {q r : Ω → ℕ}

lemma Fixed.weaken {f : Ω' → α} (hf : Fixed f) (h : Proj π) : Fixed fun ω => f (π ω) :=
  ⟨fun _ _ e => hf.eq _ _ (h.same _ _ e)⟩

lemma Tame.weaken {f : Ω' → ℕ} (hf : Tame f) (h : Proj π) : Tame fun ω => f (π ω) :=
  hf.imp fun _ hK ω => (hK _).trans (Nat.pow_le_pow_left (h.size ω) _)

lemma Joint.weaken {A : Set (Ω' → Prop)} (hA : Joint A) (h : Proj π) : Joint ((· ∘ π) '' A) :=
  hA.imp fun K hK ω₀ L hL => by
    simpa using (Has.empty (inp := inp) (D := dom ω₀ L)).subst (hK (π ω₀) L ((h.size _).trans hL)) (h.fan ω₀) π
      (fun ω hω => ⟨h.same _ _ hω.1, (h.size _).trans hω.2⟩) fun g hg => .inl (h.inp g hg)

lemma Test.weaken {P : Ω' → Prop} (hP : Test P) (h : Proj π) : Test fun ω => P (π ω) := by
  have := Joint.weaken hP h
  rwa [Set.image_singleton] at this

lemma Easy.weaken {f : Ω' → ℕ} (hf : Easy f) (h : Proj π) : Easy fun ω => f (π ω) :=
  ⟨hf.tame.weaken h, by have := hf.joint.weaken h; rwa [bits, ← Set.range_comp] at this⟩

lemma Short.weaken {f : Ω' → ℕ} (hf : Short f) (h : Proj π) : Short fun ω => f (π ω) :=
  ⟨hf.tame.weaken h, hf.easy.weaken h⟩

lemma pow_add_pow_le {L : ℕ} (hL : 2 ≤ L) (a b : ℕ) : L ^ a + L ^ b ≤ L ^ (a + b + 1) := by
  have h1 : L ^ a ≤ L ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : L ^ b ≤ L ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (L ^ (a + b)) hL]

lemma Tame.of_le (h : Tame q) (hr : ∀ ω, r ω ≤ q ω) : Tame r := h.imp fun _ h ω => (hr ω).trans (h ω)

lemma Tame.const (c : ℕ) : Tame fun _ : Ω => c :=
  ⟨c, fun ω => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (two_le_size ω) _)⟩

lemma Tame.add : Tame q → Tame r → Tame fun ω => q ω + r ω :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b + 1, fun ω => (add_le_add (ha ω) (hb ω)).trans (pow_add_pow_le (two_le_size ω) _ _)⟩

lemma Tame.mul : Tame q → Tame r → Tame fun ω => q ω * r ω :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun ω => by rw [pow_add]; exact Nat.mul_le_mul (ha ω) (hb ω)⟩

lemma Tame.snd {π : Ω → Ω' × ℕ} (h : Proj π) : Tame fun ω => (π ω).2 :=
  ⟨1, fun ω => by rw [pow_one]; exact le_of_max_le_right (h.size ω)⟩

lemma Joint.subset {A B : Set (Ω → Prop)} (h : Joint A) (hB : B ⊆ A) : Joint B :=
  h.imp fun _ h ω₀ L hL => (h ω₀ L hL).subset le_rfl hB

lemma Test.congr (h : Test P) (e : ∀ ω, P ω ↔ Q ω) : Test Q := funext (fun ω => propext (e ω)) ▸ h

lemma Easy.congr (h : Easy q) (e : ∀ ω, q ω = r ω) : Easy r := funext e ▸ h

lemma Short.congr (h : Short q) (e : ∀ ω, q ω = r ω) : Short r := funext e ▸ h

lemma Test.fixed (h : Fixed P) : Test P :=
  ⟨0, fun ω₀ L _ => (Has.empty.gate (P := P) [] (by simp) (by simp) fun ω hω ω' hω' _ => by
    rw [h.eq _ _ hω.1, h.eq _ _ hω'.1]; exact fun h => h).subset (by simp) (by simp)⟩

lemma Test.const (c : Prop) : Test fun _ : Ω => c := .fixed (.const c)

lemma Test.binary (op : Prop → Prop → Prop) : Test P → Test Q → Test fun ω => op (P ω) (Q ω) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + b + 1 + 0 + 1, fun ω₀ L hL => ?_⟩
  have h2 := (two_le_size ω₀).trans hL
  refine (((ha ω₀ L hL).union (hb ω₀ L hL)).gate (P := fun ω => op (P ω) (Q ω)) [P, Q] (by simp) (two_le_fan ω₀)
    fun ω _ ω' _ e => ?_).subset ?_ (by simp)
  · rw [e P (by simp), e Q (by simp)]; exact fun h => h
  · exact (Nat.add_le_add_right (pow_add_pow_le h2 a b) 1).trans (pow_add_pow_le h2 _ 0)

lemma Joint.range {P : Ω → ℕ → Prop} (hP : Test fun x : Ω × ℕ => P x.1 x.2) (hq : Tame q)
    (h : ∀ ω j, P ω j → j < q ω) : Joint (insert (fun ω => ∃ j, P ω j) (Set.range fun j ω => P ω j)) := by
  obtain ⟨K, hK⟩ := hP
  obtain ⟨k, hk⟩ := hq
  refine ⟨(k + 1) * (2 + (K + 1) + 1), fun ω₀ L hL => ?_⟩
  have h2 := (two_le_size ω₀).trans hL
  have hN : L ≤ L ^ (k + 1) := Nat.le_self_pow (by omega) _
  have hb (ω) (hω : ω ∈ dom ω₀ L) (j) (hj : P ω j) : j < L ^ (k + 1) :=
    (h ω j hj).trans_le ((hk ω).trans (pow_le_pow hω.2 (by omega) (by omega)))
  rw [pow_mul]
  generalize L ^ (k + 1) = N at *
  have key (m) (hm : m ≤ N + 1) : Has (fan ω₀) inp (dom ω₀ L) (m * (N ^ K + 1) + 1)
      (insert (fun ω => ∃ j < m, P ω j) ((fun j ω => P ω j) '' Set.Iio m)) := by
    induction m with
    | zero => simpa using Has.empty.gate (P := fun _ => False) [] (by simp) (by simp) (by simp)
    | succ m ih =>
      have := (ih (by omega)).subst (hK (ω₀, m) N (max_le (hL.trans hN) (by simpa using hm))) le_rfl (·, m)
        (fun ω hω => ⟨⟨hω.1, rfl⟩, max_le (hω.2.trans hN) (by simpa using hm)⟩) (by rintro _ ⟨g, hg, rfl⟩; exact .inl hg)
      rw [Set.image_singleton] at this
      refine (this.gate (P := fun ω => ∃ j < m + 1, P ω j) [fun ω => ∃ j < m, P ω j, fun ω => P ω m]
        (by simp [Function.comp_def]) (two_le_fan ω₀) fun ω _ ω' _ e => ?_).subset (by ring_nf; rfl)
        (Set.insert_subset_insert ?_)
      · simp only [List.forall_mem_cons] at e
        simp only [Nat.exists_lt_succ_right, e.1, e.2.1, imp_self]
      · rintro _ ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact .inl (.inr ⟨j, hj, rfl⟩)
        · exact .inr rfl
  refine (key _ le_rfl).mono ?_ ?_
  · have h2 : 2 ≤ N := by omega
    refine le_trans (Nat.add_le_add_right ?_ 1) (pow_add_pow_le h2 (2 + (K + 1)) 0)
    rw [pow_add N 2]
    exact Nat.mul_le_mul (by nlinarith) (pow_add_pow_le h2 K 0)
  · rintro _ (rfl | ⟨j, rfl⟩)
    · exact ⟨_, .inl rfl, fun ω hω => exists_congr fun j => and_iff_right_of_imp fun hj => (hb ω hω j hj).trans (by simp)⟩
    · refine ⟨_, .inr ⟨min j N, by simp, rfl⟩, fun ω hω => ?_⟩
      rcases le_total j N with hj | hj
      · simp [hj]
      · simp only [min_eq_right hj]
        exact iff_of_false (fun h => (hb ω hω _ h).false) fun h => (hb ω hω _ h).not_ge hj

end GaussianFoundations.Seed.Circ
end

-- PlanarCrossing/Circuit/Logic.lean
section
namespace GaussianFoundations.Seed.Circ

variable {Ω Ω' : Type} [Ctx Ω] [Ctx Ω'] {P Q R : Ω → Prop} {a b q : Ω → ℕ} {u v : Ω → Bool}

lemma Test.not (h : Test P) : Test fun ω => ¬ P ω := h.binary (fun p _ => ¬ p) h
lemma Test.and (h : Test P) (h' : Test Q) : Test fun ω => P ω ∧ Q ω := h.binary And h'
lemma Test.or (h : Test P) (h' : Test Q) : Test fun ω => P ω ∨ Q ω := h.binary Or h'
lemma Test.imp (h : Test P) (h' : Test Q) : Test fun ω => P ω → Q ω := h.binary (· → ·) h'
lemma Test.iff (h : Test P) (h' : Test Q) : Test fun ω => P ω ↔ Q ω := h.binary Iff h'

lemma Test.ite {d : ∀ ω, Decidable (P ω)} (h : Test P) (hQ : Test Q) (hR : Test R) :
    Test fun ω => @ite _ (P ω) (d ω) (Q ω) (R ω) :=
  ((h.and hQ).or (h.not.and hR)).congr fun ω => by split <;> simp [*]

lemma Test.decide {d : ∀ ω, Decidable (P ω)} (h : Test P) : Test fun ω => @decide (P ω) (d ω) = true :=
  h.congr (by simp)

lemma Test.test_bool_not (h : Test fun ω => u ω = true) : Test fun ω => (!u ω) = true := h.not.congr (by simp)

lemma Test.band (h : Test fun ω => u ω = true) (h' : Test fun ω => v ω = true) : Test fun ω => (u ω && v ω) = true :=
  (h.and h').congr (by simp)

lemma Test.borel₂ (h : Test fun ω => u ω = true) (h' : Test fun ω => v ω = true) : Test fun ω => (u ω || v ω) = true :=
  (h.or h').congr (by simp)

lemma Test.bool_eq (h : Test fun ω => u ω = true) (h' : Test fun ω => v ω = true) : Test fun ω => u ω = v ω :=
  (h.iff h').congr (by simp)

lemma Test.bxor (h : Test fun ω => u ω = true) (h' : Test fun ω => v ω = true) : Test fun ω => (u ω ^^ v ω) = true :=
  (h.bool_eq h').not.congr (by simp)

lemma Test.beq {α : Type} [BEq α] [LawfulBEq α] {x y : Ω → α} (h : Test fun ω => x ω = y ω) :
    Test fun ω => (x ω == y ω) = true := h.congr (by simp)

lemma Test.bool_id (h : Test fun ω => u ω = true) : Test fun ω => u ω = true := h

lemma Test.exists_of_tame {P : Ω → ℕ → Prop} (hP : Test fun x : Ω × ℕ => P x.1 x.2) (hq : Tame q)
    (h : ∀ ω j, P ω j → j < q ω) : Test fun ω => ∃ j, P ω j := (Joint.range hP hq h).subset (by simp)

lemma lt_size_of_testBit {a j : ℕ} (h : a.testBit j = true) : j < a.size := Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h)

lemma Easy.bit_fixed (ha : Easy a) (hb : Fixed b) : Test fun ω => (a ω).testBit (b ω) = true :=
  ha.joint.imp fun _ h ω₀ L hL => (h ω₀ L hL).mono le_rfl (by
    rintro _ rfl; exact ⟨_, ⟨b ω₀, rfl⟩, fun ω hω => by simp only [hb.eq _ _ hω.1]⟩)

lemma Easy.up (ha : Easy a) : Easy fun x : Ω × ℕ => a x.1 := ha.weaken Proj.id.fst
lemma Short.up (ha : Short a) : Short fun x : Ω × ℕ => a x.1 := ha.weaken Proj.id.fst
lemma Test.up (h : Test P) : Test fun x : Ω × ℕ => P x.1 := h.weaken Proj.id.fst

lemma Easy.bit (ha : Easy a) : Test fun x : Ω × ℕ => (a x.1).testBit x.2 = true := ha.up.bit_fixed (.snd .id)

lemma Easy.of_bits {T : Ω × ℕ → Prop} (hT : Test T) (hq : Tame q) (e : ∀ ω j, (a ω).testBit j = true ↔ T (ω, j))
    (h : ∀ ω j, T (ω, j) → j < q ω) : Easy a := by
  simp only [← e] at h
  refine ⟨hq.of_le fun ω => Nat.size_le.2 (Nat.lt_pow_two_of_testBit _ fun j hj => ?_),
    (Joint.range (hT.congr fun x => (e x.1 x.2).symm) hq h).subset (Set.subset_insert _ _)⟩
  exact Bool.eq_false_iff.2 fun e => (h ω j e).not_ge hj

lemma Easy.fixed (ha : Fixed a) (h : Tame fun ω => (a ω).size) : Easy a :=
  .of_bits (T := fun x => (a x.1).testBit x.2 = true)
    (.fixed ((((ha.weaken Proj.id.fst).comp Nat.testBit).app (.snd .id)).comp (· = true))) h (by simp)
    fun _ _ => lt_size_of_testBit

lemma Short.fixed (ha : Fixed a) (h : Tame a) : Short a :=
  ⟨h, .fixed ha (h.of_le fun _ => Nat.size_le.2 Nat.lt_two_pow_self)⟩

lemma Short.const (c : ℕ) : Short fun _ : Ω => c := .fixed (.const c) (.const c)
lemma Easy.const (c : ℕ) : Easy fun _ : Ω => c := (Short.const c).easy
lemma Short.snd {π : Ω → Ω' × ℕ} (h : Proj π) : Short fun ω => (π ω).2 := .fixed (.snd h) (.snd h)
lemma Short.idx : Short fun x : Ω × ℕ => x.2 := .snd .id
lemma Short.of_le (ha : Easy a) (hq : Short q) (h : ∀ ω, a ω ≤ q ω) : Short a := ⟨hq.tame.of_le h, ha⟩

lemma Easy.val {π : Ω → With Ω'} (h : Proj π) : Easy fun ω => (π ω).val := by
  refine Easy.weaken (.of_bits (q := fun x : With Ω' => x.val.size)
    (T := fun x : With Ω' × ℕ => x.1.val.testBit x.2 = true) ⟨0, fun x L _ => ?_⟩
    ⟨1, fun ω => ?_⟩ (by simp) fun _ _ => lt_size_of_testBit) h
  · exact ((Has.empty (inp := Ctx.inp (Ω := With Ω' × ℕ))).input
      (g := fun y : With Ω' × ℕ => y.1.val.testBit x.2) ⟨_, .inr ⟨x.2, rfl⟩, rfl⟩).mono (by simp)
      (by rintro _ rfl; exact ⟨_, .inl rfl, fun y hy => by simp only [hy.1.2]⟩)
  · rw [pow_one]; exact le_max_right _ _

lemma lt_size_of_ne {a b j : ℕ} (h : ¬ a.testBit j = b.testBit j) : j < a.size + b.size := by
  have := @lt_size_of_testBit a j
  have := @lt_size_of_testBit b j
  grind

lemma Test.eq (ha : Easy a) (hb : Easy b) : Test fun ω => a ω = b ω :=
  (Test.exists_of_tame (P := fun ω j => ¬ (a ω).testBit j = (b ω).testBit j) (ha.bit.bool_eq hb.bit).not
    (ha.tame.add hb.tame) fun _ _ => lt_size_of_ne).not.congr fun ω => by
      simp only [not_exists, not_not]; exact ⟨Nat.eq_of_testBit_eq, by simp +contextual⟩

lemma Test.cases {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) : Test fun ω => P ω (q ω) :=
  (Test.exists_of_tame (P := fun ω j => j = q ω ∧ P ω j) ((Test.eq Short.idx.easy hq.easy.up).and hP)
    (hq.tame.add (.const 1)) fun _ _ h => by omega).congr (by simp)

lemma Test.testBit (ha : Easy a) (hb : Easy b) : Test fun ω => (a ω).testBit (b ω) = true :=
  (Test.exists_of_tame (P := fun ω j => j = b ω ∧ (a ω).testBit j) ((Test.eq Short.idx.easy hb.up).and ha.bit)
    ha.tame fun _ _ h => lt_size_of_testBit h.2).congr (by simp)

lemma Test.lt (ha : Easy a) (hb : Easy b) : Test fun ω => a ω < b ω := by
  have h1 : Test fun x : Ω × ℕ => ∃ k, x.2 < k ∧ ¬ (a x.1).testBit k = (b x.1).testBit k :=
    .exists_of_tame (.and (.fixed (((Fixed.snd Proj.id.fst).comp LT.lt).app (.snd .id)))
      (ha.up.bit.bool_eq hb.up.bit).not) (ha.up.tame.add hb.up.tame) fun _ _ h => lt_size_of_ne h.2
  refine (Test.exists_of_tame (P := fun ω j => (b ω).testBit j ∧ ¬ (a ω).testBit j ∧
    ¬ ∃ k, j < k ∧ ¬ (a ω).testBit k = (b ω).testBit k) (hb.bit.and (ha.bit.not.and h1.not)) hb.tame
    fun _ _ h => lt_size_of_testBit h.1).congr fun ω => ⟨?_, fun h => ?_⟩
  · rintro ⟨j, h1, h2, h3⟩; exact Nat.lt_of_testBit j (by simpa using h2) h1 (by simpa using h3)
  · obtain ⟨j, h1, h2⟩ := Nat.exists_most_significant_bit (Nat.xor_ne_zero_iff.2 h.ne)
    simp only [Nat.testBit_xor, bne_eq_false_iff_eq, bne_iff_ne] at h1 h2
    have := fun x y => h.not_gt (Nat.lt_of_testBit j x y fun k hk => (h2 k hk).symm)
    exact ⟨j, by grind, by grind, by simpa using h2⟩

lemma Test.le (ha : Easy a) (hb : Easy b) : Test fun ω => a ω ≤ b ω := (Test.lt hb ha).not.congr (by simp)

lemma Test.exists_lt {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∃ j, j < q ω ∧ P ω j :=
  .exists_of_tame ((Test.lt Short.idx.easy hq.easy.up).and hP) hq.tame fun _ _ h => h.1

lemma Test.exists_le {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∃ j, j ≤ q ω ∧ P ω j :=
  .exists_of_tame ((Test.le Short.idx.easy hq.easy.up).and hP) (hq.tame.add (.const 1)) fun _ _ h => by omega

lemma Test.forall_lt {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∀ j, j < q ω → P ω j := (Test.exists_lt (P := fun ω j => ¬ P ω j) hq hP.not).not.congr (by simp)

lemma Test.forall_le {P : Ω → ℕ → Prop} (hq : Short q) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Test fun ω => ∀ j, j ≤ q ω → P ω j := (Test.exists_le (P := fun ω j => ¬ P ω j) hq hP.not).not.congr (by simp)

lemma Easy.of_two {T : Ω × ℕ → Prop} (ha : Easy a) (hb : Easy b) (hT : Test T)
    (e : ∀ ω j, (q ω).testBit j = true ↔ T (ω, j)) (h : ∀ ω j, T (ω, j) → (a ω).testBit j ∨ (b ω).testBit j) : Easy q :=
  .of_bits hT (ha.tame.add hb.tame) e fun ω j hj => by
    rcases h ω j hj with h | h <;> have := lt_size_of_testBit h <;> omega

lemma Easy.ite {d : ∀ ω, Decidable (P ω)} (h : Test P) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => @ite _ (P ω) (d ω) (a ω) (b ω) :=
  .of_two ha hb ((h.up.and ha.bit).or (h.up.not.and hb.bit)) (fun ω j => by split <;> simp [*]) (by grind)

lemma Short.ite {d : ∀ ω, Decidable (P ω)} (h : Test P) (ha : Short a) (hb : Short b) :
    Short fun ω => @ite _ (P ω) (d ω) (a ω) (b ω) :=
  ⟨(ha.tame.add hb.tame).of_le fun ω => by split <;> simp, .ite h ha.easy hb.easy⟩

lemma Short.toNat (h : Test fun ω => u ω = true) : Short fun ω => (u ω).toNat :=
  (Short.ite (d := inferInstance) h (.const 1) (.const 0)).congr fun ω => by split <;> simp [*]

lemma Easy.xor (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω ^^^ b ω :=
  .of_two ha hb (ha.bit.bxor hb.bit) (by simp) (by grind)

lemma Easy.land (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω &&& b ω :=
  .of_two ha hb (ha.bit.and hb.bit) (by simp) (by grind)

lemma Easy.lor (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω ||| b ω :=
  .of_two ha hb (ha.bit.or hb.bit) (by simp) (by grind)

lemma Easy.min (ha : Easy a) (hb : Easy b) : Easy fun ω => min (a ω) (b ω) := .ite (.le ha hb) ha hb
lemma Easy.max (ha : Easy a) (hb : Easy b) : Easy fun ω => max (a ω) (b ω) := .ite (.le ha hb) hb ha

lemma Easy.mod_two_pow (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω % 2 ^ b ω :=
  .of_two ha ha ((Test.lt Short.idx.easy hb.up).and ha.bit) (by simp) (by grind)

lemma Easy.compl (ha : Easy a) (hq : Short q) : Easy fun ω => 2 ^ q ω - (a ω % 2 ^ q ω + 1) :=
  .of_bits ((Test.lt Short.idx.easy hq.easy.up).and ha.bit.not) hq.tame
    (fun ω j => by rw [Nat.testBit_two_pow_sub_succ (Nat.mod_lt _ (by positivity)), Nat.testBit_mod_two_pow]; grind)
    fun _ _ h => h.1

lemma Easy.add (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω + b ω := by
  have e (ω j) : (a ω + b ω).testBit j = true ↔ ((a ω).testBit j = (b ω).testBit j ↔
      2 ^ j - (a ω % 2 ^ j + 1) < b ω % 2 ^ j) := by
    have := Nat.mod_lt (a ω) (Nat.two_pow_pos j)
    simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div (Nat.two_pow_pos j), decide_eq_decide, decide_eq_true_eq]
    split <;> omega
  refine .of_bits ((ha.bit.bool_eq hb.bit).iff (.lt (ha.up.compl .idx) (hb.up.mod_two_pow Short.idx.easy)))
    ((ha.tame.add hb.tame).add (.const 1)) e fun ω j h => (lt_size_of_testBit ((e ω j).2 h)).trans_le ?_
  exact Nat.size_le.2 ((add_lt_add (Nat.lt_size_self _) (Nat.lt_size_self _)).trans_le (pow_add_pow_le le_rfl _ _))

lemma Short.of_graph (hq : Tame q) (h : Test fun x : Ω × ℕ => x.2 = q x.1) : Short q := by
  have : Test fun x : Ω × ℕ => ∃ i, i = q x.1 ∧ i.testBit x.2 = true :=
    .exists_of_tame (.and (h.weaken (Proj.pair Proj.id.fst.fst .id))
      (.fixed ((((Fixed.snd .id).comp Nat.testBit).app (.snd Proj.id.fst)).comp (· = true))))
      ((hq.weaken Proj.id.fst).add (.const 1)) fun _ _ h => by omega
  exact ⟨hq, .of_bits this hq (by simp) fun ω j ⟨_, e, h⟩ =>
    Nat.lt_two_pow_self.trans_le (e ▸ Nat.ge_two_pow_of_testBit h)⟩

lemma Short.size (ha : Easy a) : Short fun ω => (a ω).size := by
  have h1 : Test fun x : Ω × ℕ => (a x.1).size ≤ x.2 :=
    (Test.eq (ha.up.mod_two_pow Short.idx.easy) ha.up).congr fun x => by
      rw [Nat.size_le, Nat.mod_eq_iff_lt (by positivity)]
  refine .of_graph ha.tame ((h1.and (Test.forall_lt (P := fun x j => ¬ (a x.1).size ≤ j) .idx
    (h1.weaken (Proj.pair Proj.id.fst.fst .id)).not)).congr fun x => ⟨fun h => ?_, by grind⟩)
  have := h.2 (a x.1).size
  omega

lemma Easy.sub (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω - b ω :=
  (Easy.ite (d := inferInstance) (.le hb ha) (((ha.compl (.size ha)).add hb).compl (.size ha)) (.const 0)).congr
    fun ω => by
      have := Nat.lt_size_self (a ω)
      split
      · rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt] <;> omega
      · omega

lemma Easy.div_two_pow (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω / 2 ^ b ω :=
  .of_bits (.testBit ha.up (Short.idx.easy.add hb.up)) ha.tame (by simp [Nat.testBit_div_two_pow])
    fun _ _ h => (Nat.le_add_right _ _).trans_lt (lt_size_of_testBit h)

lemma Easy.mul_two_pow (ha : Easy a) (hq : Short q) : Easy fun ω => a ω * 2 ^ q ω :=
  .of_bits ((Test.le hq.easy.up Short.idx.easy).and (.testBit ha.up (Short.idx.easy.sub hq.easy.up)))
    (ha.tame.add hq.tame) (by simp [Nat.testBit_mul_two_pow])
    fun _ _ h => by have := lt_size_of_testBit h.2; simp only at this; omega

end GaussianFoundations.Seed.Circ
end

-- PlanarCrossing/Drawing/Basic.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {W W' L L' E E' : Type}

def Bal (D : Multiset (Port W)) : Prop := D.map mate = D

lemma paired_iff {G : Net W} : Paired G ↔ Bal (allPorts G) := Iff.rfl

section Bal
variable {D I : Multiset (Port W)} {d d' : Port W}

lemma eq_or_eq_mate (h : d'.1 = d.1) : d' = d ∨ d' = mate d := by
  obtain ⟨e, _ | _⟩ := d <;> obtain ⟨e', _ | _⟩ := d' <;> simp_all

lemma Bal.mem (h : Bal D) (hd : d ∈ D) (e : d'.1 = d.1) : d' ∈ D := by
  obtain rfl | rfl := eq_or_eq_mate e
  · exact hd
  · rw [← h]; exact Multiset.mem_map_of_mem _ hd

lemma Bal.add_iff (h : Bal I) : Bal (D + I) ↔ Bal D := by
  unfold Bal at *; rw [Multiset.map_add, h, add_left_inj]

lemma Bal.filter (h : Bal D) (p : W → Prop) : Bal (D.filter fun d => p d.1) := by
  unfold Bal at *
  conv_rhs => rw [← h, Multiset.filter_map]
  rfl

lemma balanced_add_iff (p : W → Prop) (hD : ∀ d ∈ D, ¬ p d.1) (hI : ∀ d ∈ I, p d.1) : Bal (D + I) ↔ Bal D ∧ Bal I := by
  refine ⟨fun h => ?_, fun h => h.2.add_iff.2 h.1⟩
  have := h.filter p
  rw [Multiset.filter_add, Multiset.filter_eq_nil.2 hD, Multiset.filter_eq_self.2 hI, zero_add] at this
  exact ⟨this.add_iff.1 h, this⟩

lemma balanced_both (I : Multiset (Port W)) : Bal (I + I.map mate) := by simp [Bal, add_comm]

def ren (f : W → W') (d : Port W) : Port W' := (f d.1, d.2)

@[simp] lemma rename_fst (f : W → W') (d : Port W) : (ren f d).1 = f d.1 := rfl

lemma rename_injective₂ {f : W → W'} (hf : f.Injective) : (ren f).Injective := hf.prodMap Function.injective_id

lemma map_rename_mate (f : W → W') : (D.map (ren f)).map mate = (D.map mate).map (ren f) := by
  simp only [Multiset.map_map]; rfl

lemma Bal.map (h : Bal D) (f : W → W') : Bal (D.map (ren f)) := by rw [Bal, map_rename_mate, h]

lemma balanced_map_iff {f : W → W'} (hf : f.Injective) : Bal (D.map (ren f)) ↔ Bal D := by
  rw [Bal, map_rename_mate]; exact (Multiset.map_injective (rename_injective₂ hf)).eq_iff

end Bal

lemma allPorts_map (f : Port W → Port W') (G : Net W) : allPorts (G.map (List.map f)) = (allPorts G).map f := by
  induction G using Multiset.induction <;> simp [*]

section Turns
variable {φ ψ : Port W → ZMod 2} {a b c : ZMod 2} {u v : List (Port W)} {f g : W → ZMod 2}

def flux (f : W → ZMod 2) (v : List (Port W)) : ZMod 2 := (v.map fun d => f d.1).sum

@[simp] lemma flux_nil : flux f [] = 0 := rfl
@[simp] lemma flux_cons (d) : flux f (d :: v) = f d.1 + flux f v := rfl
@[simp] lemma flux_append_eq_add : flux f (u ++ v) = flux f u + flux f v := by simp [flux]
@[simp] lemma flux_reverse_eq : flux f v.reverse = flux f v := by simp [flux]
@[simp] lemma flux_map_mate : flux f (v.map mate) = flux f v := by simp [flux, Function.comp_def]
lemma flux_congr_of_eq (h : ∀ d ∈ v, f d.1 = g d.1) : flux f v = flux g v := congrArg _ (List.map_congr_left h)

lemma turns_append : Turns φ a (u ++ v) c ↔ ∃ b, Turns φ a u b ∧ Turns φ b v c := by
  induction u generalizing a <;> simp [Turns, and_assoc, *]

lemma turns_congr (h : Turns φ a v b) (e : ∀ d ∈ v, ∀ d', d'.1 = d.1 → ψ d' = φ d') : Turns ψ a v b := by
  induction v generalizing a with
  | nil => exact h
  | cons d v ih =>
    rw [List.forall_mem_cons] at e
    exact ⟨(e.1 d rfl).trans h.1, by rw [e.1 (mate d) rfl]; exact ih h.2 e.2⟩

lemma turns_map {φ : Port W' → ZMod 2} (f : W → W') : Turns φ a (v.map (ren f)) b ↔ Turns (φ ∘ ren f) a v b := by
  induction v generalizing a with
  | nil => rfl
  | cons d v ih => exact and_congr Iff.rfl ih

lemma turns_reverse (h : Turns φ a v b) : Turns φ b (v.map mate).reverse a := by
  induction v generalizing a with
  | nil => exact Eq.symm h
  | cons d v ih =>
    rw [List.map_cons, List.reverse_cons, turns_append]
    exact ⟨_, ih h.2, rfl, by rw [mate_mate]; exact h.1⟩

lemma eq_add_flux_of_turns (h : Turns φ a v b) (e : ∀ d ∈ v, f d.1 = φ d + φ (mate d)) : b = a + flux f v := by
  induction v generalizing a with
  | nil => simpa using Eq.symm h
  | cons d v ih =>
    rw [List.forall_mem_cons] at e
    rw [ih h.2 e.2, flux_cons, e.1, h.1]; grind

lemma turns_filter (p : Port W → Bool) (h : Turns φ a v b) (e : ∀ d ∈ v, ¬ p d → φ (mate d) = φ d) :
    Turns φ a (v.filter p) b := by
  induction v generalizing a with
  | nil => exact h
  | cons d v ih =>
    rw [List.forall_mem_cons] at e
    rw [List.filter_cons]; split_ifs with hp
    · exact ⟨h.1, ih h.2 e.2⟩
    · rw [← h.1, ← e.1 hp]; exact ih h.2 e.2

lemma exists_turns (f : W → ZMod 2) (h : (v.map Prod.fst).Nodup) (a : ZMod 2) :
    ∃ ψ, Turns ψ a v (a + flux f v) ∧ ∀ d, f d.1 = ψ d + ψ (mate d) := by
  induction v generalizing a with
  | nil => exact ⟨fun d => if d.2 then f d.1 else 0, by simp [Turns], by rintro ⟨e, _ | _⟩ <;> simp⟩
  | cons d v ih =>
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨ψ, h1, h2⟩ := ih h.2 (a + f d.1)
    refine ⟨fun d' => if d'.1 = d.1 then ψ d' + ψ d + a else ψ d', ⟨by grind, ?_⟩, fun d' => ?_⟩
    · convert turns_congr h1 fun d' hd' d'' e => ?_ using 1
      · simp [h2 d]; ring
      · simp [add_assoc]
      · exact ite_eq_right fun e' => h.1 (List.mem_map.2 ⟨d', hd', e.symm.trans e'⟩)
    · simp only [mate_fst, h2 d']; grind

end Turns

def Flat (G : Net W) : Prop := ∀ f, IsCycle G f → IsBoundary G f

lemma mem_outerVertex {ls : List L} {d : Port (L ⊕ E)} : d ∈ outerVertex ls ↔ ∃ l ∈ ls, (.inl l, false) = d := by simp [outerVertex]

lemma isDisc_of_map (f : L' ⊕ E' → L ⊕ E) {ls' : List L'} {ls : List L} {G : Net (L' ⊕ E')}
    (hr : (outerVertex ls').map (ren f) = outerVertex ls) (hp : Paired (outerVertex ls' ::ₘ G)) (hl : ∀ l, (.inl l, false) ∉ allPorts G)
    (h : IsDisc ls (G.map (List.map (ren f)))) : IsDisc ls' G := by
  have nd := h.nodup
  rw [allPorts_map] at nd
  have tr (d) (hd : d ∈ allPorts (outerVertex ls' ::ₘ G)) : (d.1, true) ∈ allPorts G := by
    simpa [mem_outerVertex] using Bal.mem hp hd (d' := (d.1, true)) rfl
  have sub (d) (hd : d ∈ allPorts G) : d ∈ allPorts (outerVertex ls' ::ₘ G) := by simp [hd]
  have desc {α : Type} (c : L' ⊕ E' → α) (z : α) : ∃ c' : L ⊕ E → α,
      (∀ d ∈ allPorts (outerVertex ls' ::ₘ G), c' (f d.1) = c d.1) ∧
      ∀ w, (¬ ∃ d ∈ allPorts (outerVertex ls' ::ₘ G), f d.1 = w) → c' w = z := by
    refine ⟨fun w => if h : ∃ d ∈ allPorts (outerVertex ls' ::ₘ G), f d.1 = w then c h.choose.1 else z, fun d hd => ?_,
      fun w hw => dite_eq_right hw⟩
    have ex : ∃ d' ∈ allPorts (outerVertex ls' ::ₘ G), f d'.1 = f d.1 := ⟨d, hd, rfl⟩
    have := Multiset.inj_on_of_nodup_map nd _ (tr _ ex.choose_spec.1) _ (tr _ hd) (Prod.ext ex.choose_spec.2 rfl)
    exact (dite_eq_left ex).trans (congrArg c (Prod.mk.inj this).1)
  refine ⟨hp, nd.of_map _, hl, ⟨fun v hv => ?_, fun c hc d hd d' hd' => ?_⟩, fun g hg => ?_⟩
  · simpa using h.linked.ne _ (Multiset.mem_map_of_mem _ hv)
  · obtain ⟨c', e, -⟩ := desc c False
    rw [← e d (sub _ hd), ← e d' (sub _ hd')]
    have := h.linked.spread c'
    simp only [allPorts_map, Multiset.forall_mem_map_iff, List.forall_mem_map, rename_fst] at this
    refine this (fun v hv d hd d' hd' => ?_) d hd d' hd'
    rw [e d (sub _ (mem_allPorts.2 ⟨v, hv, hd⟩)), e d' (sub _ (mem_allPorts.2 ⟨v, hv, hd'⟩))]
    exact hc v hv d hd d' hd'
  · obtain ⟨g', e, z⟩ := desc g 0
    have pl := h.plane g'
    rw [← hr, ← Multiset.map_cons] at pl
    obtain ⟨φ, h1, h2⟩ := pl ⟨Multiset.forall_mem_map_iff.2 fun v hv => by
        rw [List.map_map, ← hg.even v hv]
        exact congrArg _ (List.map_congr_left fun d hd => e d (mem_allPorts.2 ⟨v, hv, hd⟩)),
      fun d hd => z _ fun ⟨d', hd', e⟩ => hd (by
        rw [allPorts_map]
        exact Multiset.mem_map.2 ⟨(d'.1, d.2), Bal.mem hp hd' rfl, Prod.ext e rfl⟩)⟩
    refine ⟨φ ∘ ren f, fun d hd => ?_, fun v hv => ?_⟩
    · rw [← e d hd]; exact h1 (ren f d) (by rw [allPorts_map]; exact Multiset.mem_map_of_mem _ hd)
    · simpa only [turns_map] using h2 _ (Multiset.mem_map_of_mem _ hv)

end GaussianFoundations.Seed.Draw
end
end

-- PlanarCrossing/Circuit/Arithmetic.lean
section
namespace GaussianFoundations.Seed.Circ

open Finset

variable {Ω Ω' : Type} [Ctx Ω] [Ctx Ω'] {a b q r : Ω → ℕ} {f : Ω → ℕ → ℕ} {P : Ω → ℕ → Prop} {S : Ω → Finset ℕ}

lemma Easy.limit {s : Ω → ℕ → ℕ} {step : With (Ω × ℕ) → ℕ} (h0 : Easy fun ω => s ω 0) (hstep : Easy step)
    (hs : ∀ ω j, s ω (j + 1) = step ⟨(ω, j), s ω j⟩) (hq : Tame q) (hB : ∀ ω j, (s ω j).size ≤ q ω)
    (ha : ∀ ω j, q ω ≤ j → s ω j = a ω) : Easy a := by
  refine ⟨hq.of_le fun ω => ha ω _ le_rfl ▸ hB ω _, ?_⟩
  obtain ⟨K₀, h0⟩ := h0.joint
  obtain ⟨K, hK⟩ := hstep.joint
  obtain ⟨k, hk⟩ := hq
  refine ⟨K₀ + (k + 1) * (K + 1) + 1, fun ω₀ L hL => ?_⟩
  have h2 := (Ctx.two_le_size ω₀).trans hL
  have hN : L ≤ L ^ (k + 1) := Nat.le_self_pow (by omega) _
  have hb (ω) (hω : ω ∈ dom ω₀ L) : q ω ≤ L ^ (k + 1) := (hk ω).trans (pow_le_pow hω.2 (by omega) (by omega))
  refine Has.subset ?_ (pow_add_pow_le h2 _ _) subset_rfl
  rw [pow_mul]
  generalize L ^ (k + 1) = N at *
  have key (m) (hm : m ≤ N) : Has (Ctx.fan ω₀) Ctx.inp (dom ω₀ L) (L ^ K₀ + m * N ^ K) (bits fun ω => s ω m) := by
    induction m with
    | zero => simpa using h0 ω₀ L hL
    | succ m ih =>
      have hm : m ≤ N := by omega
      refine ((ih hm).subst (hK ⟨(ω₀, m), 0⟩ N (max_le (max_le (hL.trans hN) hm) (by simp))) le_rfl
        (fun ω => ⟨(ω, m), s ω m⟩) (fun ω hω => ⟨⟨hω.1, rfl⟩, max_le (max_le (hω.2.trans hN) hm)
        ((hB ω m).trans (hb ω hω))⟩) ?_).subset (le_of_eq (by ring)) ?_
      · rintro _ (⟨_, ⟨g, hg, rfl⟩, rfl⟩ | ⟨j, rfl⟩)
        · exact .inl hg
        · exact .inr ⟨j, rfl⟩
      · rintro _ ⟨j, rfl⟩; exact .inr ⟨_, ⟨j, rfl⟩, by simp only [hs]; rfl⟩
  refine (key N le_rfl).mono (le_of_eq (by ring)) ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨_, ⟨j, rfl⟩, fun ω hω => by simp only [ha ω N (hb ω hω)]⟩

lemma Easy.loop {B : Ω → ℕ} (s : Ω → ℕ → ℕ) {step : With (Ω × ℕ) → ℕ} (hq : Short q) (h0 : Easy fun ω => s ω 0)
    (hstep : Easy step) (hs : ∀ ω, ∀ j < q ω, s ω (j + 1) = step ⟨(ω, j), s ω j⟩) (hB : Tame B)
    (hle : ∀ ω, ∀ j ≤ q ω, s ω j < 2 ^ B ω) : Easy fun ω => s ω (q ω) := by
  refine .limit (s := fun ω j => s ω (Min.min j (q ω))) (by simpa using h0)
    (.ite (d := inferInstance) (.lt (Short.snd Proj.id.old).easy (hq.easy.weaken Proj.id.old.fst)) hstep (.val .id))
    (fun ω j => ?_) (hq.tame.add hB) (fun ω j => (Nat.size_le.2 (hle ω _ (by simp))).trans (by simp))
    fun ω j h => by rw [min_eq_right (by omega)]
  dsimp only
  split
  · rw [min_eq_left (by omega), min_eq_left (by omega), hs _ _ ‹_›]
  · rw [min_eq_right (by omega), min_eq_right (by omega)]

lemma Easy.iterate (s : Ω → ℕ → ℕ) (step : Ω → ℕ → ℕ → ℕ) (q B : Ω → ℕ)
    (hs : ∀ ω, ∀ j < q ω, s ω (j + 1) = step ω j (s ω j)) (hle : ∀ ω, ∀ j ≤ q ω, s ω j ≤ B ω) (hq : Short q)
    (hB : Easy B) (h0 : Easy fun ω => s ω 0) (hstep : Easy fun x : With (Ω × ℕ) => step x.old.1 x.old.2 x.val) :
    Easy fun ω => s ω (q ω) :=
  .loop s hq h0 hstep hs hB.tame fun ω j h => (hle ω j h).trans_lt (Nat.lt_size_self _)

lemma Tame.pow (h : Tame q) (k : ℕ) : Tame fun ω => q ω ^ k := by
  induction k with
  | zero => simpa using Tame.const 1
  | succ k ih => exact ih.mul h

lemma Easy.sum_range (hq : Short q) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) : Easy fun ω => ∑ j ∈ range (q ω), f ω j := by
  obtain ⟨K, hK⟩ := hf.tame
  have hs : Tame (Ctx.size (Ω := Ω)) := ⟨1, by simp⟩
  refine .loop (fun ω m => ∑ j ∈ range m, f ω j) hq (.const 0) ((Easy.val .id).add (hf.weaken Proj.id.old))
    (fun _ _ _ => sum_range_succ _ _) (hq.tame.add ((hs.add hq.tame).pow K)) fun ω m hm => ?_
  refine (sum_le_card_nsmul _ _ (2 ^ (Ctx.size ω + q ω) ^ K) fun j hj => ?_).trans_lt ?_
  · rw [mem_range] at hj
    exact (Nat.size_le.1 ((hK (ω, j)).trans (Nat.pow_le_pow_left (max_le (by simp) (by dsimp; omega)) _))).le
  · rw [pow_add, card_range, smul_eq_mul]; gcongr; exact hm.trans_lt Nat.lt_two_pow_self

lemma Easy.mul (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω * b ω := by
  refine (Easy.sum_range (f := fun ω j => if (b ω).testBit j then a ω * 2 ^ j else 0) (.size hb)
    (.ite hb.bit (ha.up.mul_two_pow .idx) (.const 0))).congr fun ω => ?_
  conv_rhs => rw [← Nat.mod_eq_of_lt (Nat.lt_size_self (b ω))]
  induction (b ω).size with
  | zero => simp [Nat.mod_one]
  | succ m ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, ← Nat.toNat_testBit]; split <;> simp [*, mul_add]

lemma Easy.div (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω / b ω := by
  have ha' : Easy fun x : With (Ω × ℕ) => a x.old.1 := ha.weaken Proj.id.old.fst
  have hb' : Easy fun x : With (Ω × ℕ) => b x.old.1 := hb.weaken Proj.id.old.fst
  have h2 : Easy fun x : With (Ω × ℕ) => 2 * x.val := (Easy.const 2).mul (.val .id)
  have he : Short fun x : With (Ω × ℕ) => (a x.old.1).size - (x.old.2 + 1) :=
    .of_le ((Short.size ha').easy.sub ((Short.snd Proj.id.old).easy.add (.const 1))) (.size ha') (by simp)
  have hlt (ω) : a ω / b ω < 2 ^ (a ω).size := (Nat.div_le_self _ _).trans_lt (Nat.lt_size_self _)
  refine (Easy.loop (fun ω j => a ω / b ω / 2 ^ ((a ω).size - j)) (.size ha)
    ((Easy.const 0).congr fun ω => (Nat.div_eq_of_lt (hlt ω)).symm)
    (.ite (d := inferInstance) ((Test.lt (.const 0) hb').and (.le (((h2.add (.const 1)).mul_two_pow he).mul hb') ha'))
      (h2.add (.const 1)) h2) (fun ω j hj => ?_) ha.tame fun ω j _ => (Nat.div_le_self _ _).trans_lt (hlt ω)).congr (by simp)
  dsimp only
  rcases (b ω).eq_zero_or_pos with h | h
  · simp [h]
  simp only [h, true_and, ← Nat.le_div_iff_mul_le h, ← Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
  rw [show (a ω).size - j = (a ω).size - (j + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
  generalize a ω / b ω / 2 ^ ((a ω).size - (j + 1)) = z
  split <;> omega

lemma Easy.mod (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω % b ω :=
  (ha.sub (hb.mul (ha.div hb))).congr fun _ => (Nat.mod_def _ _).symm

lemma Test.dvd (ha : Easy a) (hb : Easy b) : Test fun ω => a ω ∣ b ω :=
  (Test.eq (hb.mod ha) (.const 0)).congr fun _ => Nat.dvd_iff_mod_eq_zero.symm

lemma Easy.pow (ha : Easy a) (hq : Short q) : Easy fun ω => a ω ^ q ω :=
  .loop (fun ω j => a ω ^ j) hq (.const 1) ((Easy.val .id).mul (ha.weaken Proj.id.old.fst)) (fun _ _ _ => rfl)
    ((ha.tame.mul hq.tame).add (.const 1)) fun ω j h => (Nat.pow_le_pow_left (Nat.lt_size_self _).le j).trans_lt (by
      rw [← pow_mul]; exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_of_le (by gcongr)))

lemma Easy.shiftLeft (ha : Easy a) (hq : Short q) : Easy fun ω => a ω <<< q ω :=
  (ha.mul_two_pow hq).congr fun _ => (Nat.shiftLeft_eq _ _).symm

lemma Easy.shiftRight (ha : Easy a) (hb : Easy b) : Easy fun ω => a ω >>> b ω :=
  (ha.div_two_pow hb).congr fun _ => (Nat.shiftRight_eq_div_pow _ _).symm

lemma Short.add (hq : Short q) (hr : Short r) : Short fun ω => q ω + r ω := ⟨hq.tame.add hr.tame, hq.easy.add hr.easy⟩
lemma Short.mul (hq : Short q) (hr : Short r) : Short fun ω => q ω * r ω := ⟨hq.tame.mul hr.tame, hq.easy.mul hr.easy⟩
lemma Short.pow (k : ℕ) (hq : Short q) : Short fun ω => q ω ^ k := ⟨hq.tame.pow k, hq.easy.pow (.const k)⟩
lemma Short.sub (hq : Short q) (ha : Easy a) : Short fun ω => q ω - a ω := .of_le (hq.easy.sub ha) hq (by simp)
lemma Short.min (ha : Easy a) (hq : Short q) : Short fun ω => min (a ω) (q ω) := .of_le (ha.min hq.easy) hq (by simp)
lemma Short.max (hq : Short q) (hr : Short r) : Short fun ω => max (q ω) (r ω) := .ite (.le hq.easy hr.easy) hr hq

lemma Short.div (hq : Short q) (ha : Easy a) : Short fun ω => q ω / a ω :=
  .of_le (hq.easy.div ha) hq fun _ => Nat.div_le_self _ _

lemma Short.mod (hq : Short q) (ha : Easy a) : Short fun ω => q ω % a ω :=
  .of_le (hq.easy.mod ha) hq fun _ => Nat.mod_le _ _

lemma Easy.guard (f : Ω → ℕ → ℕ) (hq : Short q) (ha : Easy a) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) :
    Easy fun ω => if a ω < q ω then f ω (a ω) else 0 :=
  (Easy.sum_range (f := fun ω j => if j = a ω then f ω j else 0) hq
    (.ite (.eq Short.idx.easy ha.up) hf (.const 0))).congr (by simp)

lemma Easy.cases (f : Ω → ℕ → ℕ) (hq : Short q) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) : Easy fun ω => f ω (q ω) :=
  (Easy.guard f (hq.add (.const 1)) hq.easy hf).congr (by simp)

structure Few (S : Ω → Finset ℕ) : Prop where
  mem : Test fun x : Ω × ℕ => x.2 ∈ S x.1
  bound : ∃ q, Short q ∧ ∀ ω, ∀ j ∈ S ω, j < q ω

lemma Few.weaken {S : Ω' → Finset ℕ} {π : Ω → Ω'} (h : Few S) (hπ : Proj π) : Few fun ω => S (π ω) := by
  obtain ⟨q, hq, e⟩ := h.bound
  have : Proj fun x : Ω × ℕ => π x.1 := ⟨fun _ _ e => hπ.same _ _ e.1, fun x => hπ.fan x.1,
    fun x => le_max_of_le_left (hπ.size x.1), fun g hg => ⟨_, hπ.inp g hg, rfl⟩⟩
  exact ⟨h.mem.weaken (this.pair .id), _, hq.weaken hπ, fun _ => e _⟩

lemma Few.range (hq : Short q) : Few fun ω => range (q ω) :=
  ⟨(Test.lt Short.idx.easy hq.easy.up).congr (by simp), q, hq, by simp⟩

lemma Few.Ico (ha : Easy a) (hq : Short q) : Few fun ω => Ico (a ω) (q ω) :=
  ⟨((Test.le ha.up Short.idx.easy).and (.lt Short.idx.easy hq.easy.up)).congr (by simp), q, hq, by simp⟩

lemma Few.filter {d : ∀ ω, DecidablePred (P ω)} (h : Few S) (hP : Test fun x : Ω × ℕ => P x.1 x.2) :
    Few fun ω => @Finset.filter _ (fun j => P ω j) (d ω) (S ω) :=
  ⟨(h.mem.and hP).congr (by simp), h.bound.imp fun _ h => ⟨h.1, fun ω j hj => h.2 ω j (mem_of_mem_filter j hj)⟩⟩

lemma Test.exists_mem (h : Few S) (hP : Test fun x : Ω × ℕ => P x.1 x.2) : Test fun ω => ∃ j, j ∈ S ω ∧ P ω j :=
  let ⟨_, hq, e⟩ := h.bound; .exists_of_tame (h.mem.and hP) hq.tame fun ω j h => e ω j h.1

lemma Test.forall_mem (h : Few S) (hP : Test fun x : Ω × ℕ => P x.1 x.2) : Test fun ω => ∀ j, j ∈ S ω → P ω j :=
  (Test.exists_mem (P := fun ω j => ¬ P ω j) h hP.not).not.congr (by simp)

lemma Test.mem (h : Few S) (ha : Easy a) : Test fun ω => a ω ∈ S ω :=
  (Test.exists_mem (P := fun ω j => j = a ω) h (.eq Short.idx.easy ha.up)).congr (by simp)

lemma Easy.sum (h : Few S) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) : Easy fun ω => ∑ j ∈ S ω, f ω j := by
  obtain ⟨q, hq, e⟩ := h.bound
  refine (Easy.sum_range (f := fun ω j => if j ∈ S ω then f ω j else 0) hq (.ite h.mem hf (.const 0))).congr fun ω => ?_
  rw [sum_ite_mem, inter_eq_right.2 fun j hj => mem_range.2 (e ω j hj)]

lemma Short.card (h : Few S) : Short fun ω => (S ω).card := by
  obtain ⟨q, hq, e⟩ := h.bound
  exact .of_le ((Easy.sum (f := fun _ _ => 1) h (.const 1)).congr (by simp)) hq fun ω =>
    (card_le_card fun j hj => mem_range.2 (e ω j hj)).trans (by simp)

lemma Easy.sup (h : Few S) (hf : Easy fun x : Ω × ℕ => f x.1 x.2) : Easy fun ω => (S ω).sup fun j => f ω j := by
  obtain ⟨q, hq, e⟩ := h.bound
  refine (Easy.iterate (fun ω m => ((range m).filter (· ∈ S ω)).sup (f ω))
    (fun ω j s => if j ∈ S ω then Max.max (f ω j) s else s) q _ (fun ω j _ => ?_)
    (fun ω m _ => Finset.sup_le fun j hj => single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.1 hj).2) hq (.sum h hf)
    (.const 0) (.ite (h.mem.weaken Proj.id.old) (.max (hf.weaken Proj.id.old) (.val .id)) (.val .id))).congr fun ω => ?_
  · simp only [range_add_one, filter_insert]; split <;> simp
  · congr 1; ext j; simpa using e ω j

end GaussianFoundations.Seed.Circ
end

-- PlanarCrossing/Surface/FillingIncidence.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.Surface

variable {W L E : Type}

lemma paired_iff [DecidableEq W] {G : Net W} :
    Paired G ↔ ∀ d, (allPorts G).count (mate d) = (allPorts G).count d := by
  rw [Paired, Multiset.ext]
  refine forall_congr' fun d => ?_
  rw [← Multiset.count_map_eq_count' mate _ mate_injective (mate d), mate_mate]

lemma paired_of_mem [DecidableEq W] {G : Net W}
    (H : ∀ d ∈ allPorts G, (allPorts G).count (mate d) = (allPorts G).count d) : Paired G := by
  refine paired_iff.2 fun d => ?_
  by_cases h : d ∈ allPorts G
  · exact H d h
  by_cases h' : mate d ∈ allPorts G
  · simpa using (H _ h').symm
  · rw [Multiset.count_eq_zero_of_notMem h, Multiset.count_eq_zero_of_notMem h']

section rim

variable [DecidableEq L] [DecidableEq E] (ls : List L) (G : Net (L ⊕ E))

lemma count_inr_allPorts_rim_cons (e s) :
    (allPorts (outerVertex ls ::ₘ G)).count (.inr e, s) = (allPorts G).count (.inr e, s) := by
  rw [allPorts_cons, Multiset.count_add, Multiset.count_eq_zero_of_notMem (by simp [outerVertex]), zero_add]

lemma count_true_allPorts_rim_cons (e) : (allPorts (outerVertex ls ::ₘ G)).count (e, true) = (allPorts G).count (e, true) := by
  rw [allPorts_cons, Multiset.count_add, Multiset.count_eq_zero_of_notMem (by simp [outerVertex]), zero_add]

variable {G}

lemma count_false_allPorts_rim_cons (hG : ∀ l, (.inl l, false) ∉ allPorts G) (l) :
    (allPorts (outerVertex ls ::ₘ G)).count (.inl l, false) = (ls : Multiset L).count l := by
  rw [allPorts_cons, Multiset.count_add, Multiset.count_eq_zero_of_notMem (hG l), add_zero, outerVertex,
    ← Multiset.map_coe, Multiset.coe_reverse]
  exact Multiset.count_map_eq_count' (fun l : L => ((.inl l, false) : Port (L ⊕ E))) _ (fun _ _ h => by simpa using h) l

lemma paired_rim_cons_counts (hG : ∀ l, (.inl l, false) ∉ allPorts G) : Paired (outerVertex ls ::ₘ G) ↔
    (∀ l, (allPorts G).count (.inl l, true) = (ls : Multiset L).count l) ∧
      ∀ e, (allPorts G).count (.inr e, true) = (allPorts G).count (.inr e, false) := by
  simp only [paired_iff, Prod.forall, Sum.forall, Bool.forall_bool, mate_mk, Bool.not_false, Bool.not_true,
    count_inr_allPorts_rim_cons, count_true_allPorts_rim_cons, count_false_allPorts_rim_cons ls hG]
  exact and_congr (forall_congr' fun _ => by omega) (forall_congr' fun _ => by omega)

end rim

lemma box_legs (S : Box L) (R : Multiset S.Tile) (l) : (.inl l, false) ∉ allPorts (R.map S.ports) := by
  simp [mem_allPorts, S.legs]

lemma mem_legWords {b z k y} : (k, y) ∈ legWords b z ↔ k < b ∧ (z k).toNat = y := by simp [legWords]

lemma count_legWords (b z k y) :
    (legWords b z : Multiset (ℕ × ℕ)).count (k, y) = if k < b ∧ (z k).toNat = y then 1 else 0 := by
  have : (legWords b z).Nodup := List.nodup_range.map fun _ _ h => congrArg Prod.fst h
  rw [Multiset.count_eq_of_nodup (Multiset.coe_nodup.2 this)]
  simp only [Multiset.mem_coe, mem_legWords]

lemma mem_inputLegs {h x i k y} :
    (i, k, y) ∈ inputLegs h x ↔ i < 2 ^ h ∧ k < h ^ 3 ∧ ((input h x i).testBit k).toNat = y := by
  simp [inputLegs]

lemma nodup_inputLegs (h x) : (inputLegs h x).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => List.nodup_range.map fun _ _ h => congrArg (·.2.1) h,
    List.nodup_range.imp fun {i j} hij => ?_⟩
  simp only [Function.onFun, List.Disjoint, List.mem_map]
  rintro _ ⟨_, -, rfl⟩ ⟨_, -, h⟩
  exact hij (congrArg Prod.fst h).symm

def gp (h w i : ℕ) (d : Port ((ℕ × ℕ) ⊕ E)) : Port ((ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ ℕ × E)) :=
  (globalPorts h w i [d]).head (by simp [globalPorts])

lemma globalPorts_eq (h w i : ℕ) (v : List (Port ((ℕ × ℕ) ⊕ E))) : globalPorts h w i v = v.map (gp h w i) := rfl

def pos (h w r p : ℕ) : ℕ := h ^ 3 + 2 * w * r + p

variable {h w r p k : ℕ}

lemma pos_not_lt : ¬ pos h w r p < h ^ 3 := by unfold pos; omega

lemma pos_div (hp : p < 2 * w) : (pos h w r p - h ^ 3) / (2 * w) = r := by
  rw [pos, add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp, add_zero]

lemma pos_mod (hp : p < 2 * w) : (pos h w r p - h ^ 3) % (2 * w) = p := by
  rw [pos, add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

lemma pos_inj {r' p'} (hp : p < 2 * w) (hp' : p' < 2 * w) (e : pos h w r p = pos h w r' p') : r = r' ∧ p = p' :=
  ⟨by rw [← pos_div (h := h) (r := r) hp, e, pos_div hp'], by rw [← pos_mod (h := h) (r := r) hp, e, pos_mod hp']⟩

lemma pos_lt (hr : r < h) (hp : p < 2 * w) : pos h w r p < numLegs h w := by
  unfold pos numLegs; nlinarith [Nat.mul_le_mul_left (2 * w) (Nat.succ_le_of_lt hr)]

lemma lt_numLegs (hk : k < h ^ 3) : k < numLegs h w := by unfold numLegs; omega

lemma place_cases (hk : k < numLegs h w) :
    k < h ^ 3 ∨ ∃ r < h, ∃ p < w, k = pos h w r p ∨ k = pos h w r (2 * w - 1 - p) := by
  refine (lt_or_ge k (h ^ 3)).imp_right fun h3 => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h3
  have hn : n < 2 * w * h := by unfold numLegs at hk; linarith
  have hw : 0 < 2 * w := Nat.pos_of_mul_pos_right (by omega : 0 < 2 * w * h)
  have := Nat.mod_lt n hw
  have := Nat.div_add_mod n (2 * w)
  refine ⟨n / (2 * w), Nat.div_lt_of_lt_mul hn, ?_⟩
  unfold pos
  by_cases hp : n % (2 * w) < w
  · exact ⟨_, hp, .inl (by omega)⟩
  · exact ⟨2 * w - 1 - n % (2 * w), by omega, .inr (by omega)⟩

@[simp] lemma gp_inr_eq (i) (e : E) (s) : gp h w i (.inr e, s) = (.inr (.inr (i, e)), s) := rfl

lemma gp_input_leg (hk : k < h ^ 3) (i y s) : gp (E := E) h w i (.inl (k, y), s) = (.inl (i, k, y), true) := by
  simp [gp, globalPorts, hk]

lemma gp_same_node (hp : p < w) (i y s) :
    gp (E := E) h w i (.inl (pos h w r p, y), s) = (.inr (.inl (i, pos h w r p, y)), true) := by
  simp [gp, globalPorts, pos_not_lt, pos_mod (by omega : p < 2 * w), hp]

lemma gp_other_node (hp : p < w) (i : Fin (2 ^ h)) (y s) : gp (E := E) h w i (.inl (pos h w r (2 * w - 1 - p), y), s) =
    (.inr (.inl (neighbour i r, pos h w r p, y)), false) := by
  have a : 2 * w - 1 - p < 2 * w := by omega
  have b : ¬ 2 * w - 1 - p < w := by omega
  simp [gp, globalPorts, pos_not_lt, pos_mod a, pos_div a, b, neighbour]
  unfold pos; omega

lemma nodeBits_input (hk : k < h ^ 3) (x) (y : Setting h w) (i) : nodeBits x y i k = (input h x i).testBit k := by
  simp [nodeBits, hk]

lemma nodeBits_pos_eq_setting (hr : r < h) (hp : p < w) (x) (y : Setting h w) (i) :
    nodeBits x y i (pos h w r p) = y i ⟨r, hr⟩ ⟨p, hp⟩ := by
  have a : p < 2 * w := by omega
  simp [nodeBits, pos_not_lt, pos_mod a, pos_div a, hr, hp]

lemma nodeBits_other (hr : r < h) (hp : p < w) (x) (y : Setting h w) (i) :
    nodeBits x y i (pos h w r (2 * w - 1 - p)) = y (neighbour i r) ⟨r, hr⟩ ⟨p, hp⟩ := by
  have a : 2 * w - 1 - p < 2 * w := by omega
  have b : ¬ 2 * w - 1 - p < w := by omega
  have c : 2 * w - 1 - (2 * w - 1 - p) = p := by omega
  simp [nodeBits, pos_not_lt, pos_mod a, pos_div a, hr, hp, b, c]

lemma neighbour_bijective (r : ℕ) : Function.Bijective fun i : Fin (2 ^ h) => neighbour i r :=
  Finite.injective_iff_bijective.1 fun i j e =>
    Fin.ext ((Nat.ModEq.add_right_cancel' (2 ^ r) (congrArg Fin.val e)).eq_of_lt_of_lt i.2 j.2)

inductive Ok (h w : ℕ) : Port ((ℕ × ℕ) ⊕ E) → Prop
  | inner (e s) : Ok h w (.inr e, s)
  | input (k y) : k < h ^ 3 → Ok h w (.inl (k, y), true)
  | own (r p y) : r < h → p < w → Ok h w (.inl (pos h w r p, y), true)
  | other (r p y) : r < h → p < w → Ok h w (.inl (pos h w r (2 * w - 1 - p), y), true)

lemma gp_inj {i j : Fin (2 ^ h)} {d d' : Port ((ℕ × ℕ) ⊕ E)} (hd : Ok h w d) (hd' : Ok h w d')
    (e : gp h w i d = gp h w j d') : i = j ∧ d = d' := by
  rcases hd with _ | ⟨k, y, hk⟩ | ⟨r, p, y, hr, hp⟩ | ⟨r, p, y, hr, hp⟩ <;>
  rcases hd' with _ | ⟨k', y', hk'⟩ | ⟨r', p', y', hr', hp'⟩ | ⟨r', p', y', hr', hp'⟩ <;>
  simp (disch := assumption) only [gp_inr_eq, gp_input_leg, gp_same_node, gp_other_node] at e <;> simp [Fin.val_inj] at e
  iterate 3 simp [e]
  obtain ⟨rfl, rfl⟩ := pos_inj (by omega) (by omega) e.2.1
  exact ⟨(neighbour_bijective r).1 e.1, by rw [e.2.2]⟩

variable {P : CountedTileSet}

lemma ok_of_mem_ports (t : P.Placed h w) {d} (hd : d ∈ P.ports t.2.1) : Ok h w d := by
  obtain ⟨⟨k, y⟩ | e, s⟩ := d
  · cases s
    · exact (P.legs _ _ hd).elim
    obtain hk | ⟨r, hr, p, hp, rfl | rfl⟩ := place_cases (t.2.2 _ _ _ hd).1
    exacts [.input _ _ hk, .own _ _ _ hr hp, .other _ _ _ hr hp]
  · exact .inner _ _

def part (R : Multiset (P.Placed h w)) (i : Fin (2 ^ h)) : Multiset P.Tile :=
  (R.filter fun t => t.1 = i).map fun t => t.2.1

@[simp] lemma part_zero (i) : part (0 : Multiset (P.Placed h w)) i = 0 := rfl

lemma part_cons (t : P.Placed h w) (R i) : part (t ::ₘ R) i = (if t.1 = i then {t.2.1} else 0) + part R i := by
  unfold part; split_ifs with e <;> simp [e]

lemma sum_part {M : Type} [AddCommMonoid M] (R : Multiset (P.Placed h w)) (f : Fin (2 ^ h) → P.Tile → M) :
    ∑ i, ((part R i).map (f i)).sum = (R.map fun t => f t.1 t.2.1).sum := by
  induction R using Multiset.induction with
  | empty => simp
  | cons t R ih =>
    simp [part_cons, Finset.sum_add_distrib, ih, apply_ite (Multiset.map _), apply_ite Multiset.sum]

lemma sum_card_part (R : Multiset (P.Placed h w)) : ∑ i, (part R i).card = R.card := by
  simpa [Multiset.map_const'] using sum_part R fun _ _ => (1 : ℕ)

abbrev near (R : Multiset (P.Placed h w)) (i : Fin (2 ^ h)) := allPorts ((part R i).map P.ports)

abbrev whole (R : Multiset (P.Placed h w)) := allPorts (R.map CountedTileSet.Placed.ports)

lemma mem_near {R : Multiset (P.Placed h w)} {i d} : d ∈ near R i ↔ ∃ t ∈ R, t.1 = i ∧ d ∈ P.ports t.2.1 := by
  simp [mem_allPorts, part, and_assoc]

lemma mem_whole {R : Multiset (P.Placed h w)} {d} (hd : d ∈ whole R) :
    ∃ (i : Fin (2 ^ h)) (d' : _), Ok h w d' ∧ gp h w i d' = d := by
  obtain ⟨_, hv, hd⟩ := mem_allPorts.1 hd
  obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hv
  obtain ⟨d', hd', e⟩ := List.mem_map.1 hd
  exact ⟨t.1, d', ok_of_mem_ports t hd', e⟩

lemma count_gp (R : Multiset (P.Placed h w)) (i : Fin (2 ^ h)) {d} (hd : Ok h w d) :
    (whole R).count (gp h w i d) = (near R i).count d := by
  induction R using Multiset.induction with
  | empty => simp [whole, near]
  | cons t R ih =>
    simp only [whole, near, part_cons, Multiset.map_cons, Multiset.map_add, allPorts_cons, allPorts_add,
      Multiset.count_add] at ih ⊢
    rw [ih, CountedTileSet.Placed.ports, globalPorts_eq, ← Multiset.map_coe, Multiset.count_map, add_left_inj]
    split_ifs with e
    · rw [Multiset.map_singleton, allPorts, Multiset.singleton_bind, Multiset.count_eq_card_filter_eq]
      refine congrArg _ (Multiset.filter_congr fun d' hd' => ⟨fun e' => (gp_inj hd (ok_of_mem_ports t hd') e').2, ?_⟩)
      rintro rfl; rw [e]
    · rw [Multiset.filter_eq_nil.2 fun d' hd' e' => e (gp_inj hd (ok_of_mem_ports t hd') e').1.symm]; simp

lemma whole_legs (R : Multiset (P.Placed h w)) (l) : (.inl l, false) ∉ whole R := fun hl => by
  obtain ⟨i, d, hd, e⟩ := mem_whole hl
  cases hd <;> simp (disch := assumption) only [gp_inr_eq, gp_input_leg, gp_same_node, gp_other_node] at e <;> simp at e

end GaussianFoundations.Seed.Surface
end
end

-- PlanarCrossing/Compression/FrameSums.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed

variable {T A : Type} {h w b : ℕ}

lemma Agree.mono {ε ε' a b : ℝ} (h : Agree ε a b) (hε : ε ≤ ε') : Agree ε' a b := h.imp fun _ h => h.trans hε

lemma Agree.refl (a : ℝ) : Agree 0 a a := ⟨0, by simp⟩

lemma Agree.add {ε ε' a b a' b' : ℝ} (h : Agree ε a b) (h' : Agree ε' a' b') : Agree (ε + ε') (a + a') (b + b') := by
  obtain ⟨z, h⟩ := h
  obtain ⟨z', h'⟩ := h'
  refine ⟨z + z', ?_⟩
  rw [abs_le] at *; push_cast; constructor <;> linarith

lemma Agree.trans {ε ε' a b c : ℝ} (h : Agree ε a b) (h' : Agree ε' b c) : Agree (ε + ε') a c :=
  (h.add h').imp fun z h => by convert h using 2; ring

lemma Agree.sum {s : Finset T} {ε a b : T → ℝ} (h : ∀ t ∈ s, Agree (ε t) (a t) (b t)) :
    Agree (∑ t ∈ s, ε t) (∑ t ∈ s, a t) (∑ t ∈ s, b t) := by
  induction s using Finset.cons_induction with
  | empty => exact .refl _
  | cons a s ha ih => rw [forall_mem_cons] at h; simp only [sum_cons]; exact h.1.add (ih h.2)

namespace Round

lemma finite_card_le [Finite T] (M : ℕ) : {R : Multiset T | R.card ≤ M}.Finite :=
  ((List.finite_length_le T M).image Multiset.ofList).subset fun R hR => ⟨R.toList, by simpa using hR, by simp⟩

lemma expand_diagram {S : Box ℕ} {m : ℕ} {x} {R} (hR : R ∈ (S.expand m).diagrams (legWords b x)) :
    R.map Sigma.fst ∈ S.diagrams (List.range b) := by
  let f : Port ((ℕ × ℕ) ⊕ (S.expand m).Edge) → Port (ℕ ⊕ S.Edge) := fun d => (d.1.map Prod.fst Prod.fst, d.2)
  have e1 (t) : ((S.expand m).ports t).map f = S.ports t.1 := by
    have (v : List (Port (ℕ ⊕ S.Edge))) : ∀ ys : List ℕ, ys.length = v.length → (List.zipWith addIndex v ys).map
        (fun d => (d.1.map Prod.fst Prod.fst, d.2)) = v := by
      induction v with
      | nil => simp
      | cons d v ih =>
        rintro (_ | ⟨y, ys⟩) h
        · simp at h
        · rw [List.zipWith_cons_cons, List.map_cons, ih ys (by simpa using h)]
          obtain ⟨_ | _, _⟩ := d <;> rfl
    exact this _ _ (by simp)
  have e2 : (outerVertex (List.range b) ::ₘ (R.map Sigma.fst).map S.ports) =
      (outerVertex (legWords b x) ::ₘ R.map (S.expand m).ports).map (List.map f) := by
    rw [Multiset.map_cons]; congr 1
    · simp [outerVertex, legWords, f]; exact fun _ _ => rfl
    · exact (Multiset.map_map ..).trans ((Multiset.map_congr rfl fun t _ => (e1 t).symm).trans (Multiset.map_map ..).symm)
  have e3 (G : Net _) : allPorts (G.map (List.map f)) = (allPorts G).map f := by
    simp [allPorts, Multiset.bind_map, Multiset.map_bind]
  change Paired _
  rw [e2, Paired, e3]
  conv_rhs => rw [← show _ = _ from hR]
  simp only [Multiset.map_map]; rfl

def frameSum [CommSemiring A] (S : Box (ℕ × ℕ)) (h w : ℕ) (x : ℕ → ℕ) (wt : S.Tile → A) : A :=
  ∑ y : Setting h w, ∏ i, S.total (legWords (numLegs h w) (nodeBits x y i)) wt

lemma frameSum_eq [CommSemiring A] {S : Box (ℕ × ℕ)} (hS : ∀ y, (S.diagrams (legWords (numLegs h w) y)).Finite)
    (x : ℕ → ℕ) (wt : S.Tile → A) : frameSum S h w x wt =
    ∑ y : Setting h w, ∑ R ∈ Fintype.piFinset fun i => (hS (nodeBits x y i)).toFinset, ((∑ i, R i).map wt).prod := by
  refine sum_congr rfl fun y _ => ?_
  simp only [Box.total, finsum_mem_eq_finite_toFinset_sum _ (hS _), prod_univ_sum]
  exact sum_congr rfl fun R _ => by rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]

def eval (c : Counter) : Series →+ ℝ := AddMonoidAlgebra.liftNC (Nat.castAddMonoidHom ℝ) fun d => weight (c + d.toAdd)

@[simp] lemma eval_mono (c d : Counter) : eval c (mono d) = weight (c + d) := by
  simp [eval, mono, AddMonoidAlgebra.liftNC_single]

lemma prod_map_mono (R : Multiset T) (c : T → Counter) : (R.map fun t => mono (c t)).prod = mono (R.map c).sum := by
  induction R using Multiset.induction with
  | empty => rfl
  | cons t R ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih]; simp [mono]

lemma prod_mono (s : Finset T) (c : T → Counter) : ∏ t ∈ s, mono (c t) = mono (∑ t ∈ s, c t) := prod_map_mono ..

lemma sum_map_sum {ι M : Type} [AddCommMonoid M] (s : Finset ι) (R : ι → Multiset T) (c : T → M) :
    ((∑ i ∈ s, R i).map c).sum = ∑ i ∈ s, ((R i).map c).sum := by
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.sum_sum]

lemma sum_tally (P : CountedTileSet) (R : Fin (2 ^ h) → Multiset P.Tile) :
    ∑ i, P.diagramCounter (R i) = 2 ^ h • P.start + ((∑ i, R i).map P.count).sum := by
  simp only [CountedTileSet.diagramCounter, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, sum_map_sum]

lemma value_eq {P : CountedTileSet} {M : ℕ} (hP : ∀ y, P.Good (legWords (numLegs h w) y) M) (x : ℕ → ℕ) :
    P.value h w x = eval (2 ^ h • P.start) (frameSum P.toBox h w x fun t => mono (P.count t)) := by
  have hS (y) : (P.diagrams (legWords (numLegs h w) y)).Finite := (finite_card_le M).subset fun R hR => (hP y R hR).1
  have hF : (P.fillings h w x).Finite := (Set.finite_univ.prod (Set.Finite.pi fun _ => finite_card_le M)).subset
    fun p hp => ⟨trivial, fun i _ => (hP _ _ (hp i)).1⟩
  rw [frameSum_eq hS, CountedTileSet.value, finsum_mem_eq_finite_toFinset_sum _ hF]
  simp only [map_sum, prod_map_mono, eval_mono, sum_tally]
  exact sum_finset_product _ _ _ (by simp [CountedTileSet.fillings])

lemma sum_pow_card_le [Fintype T] (s : Finset (Multiset T)) {z : ℝ} (hz : 0 ≤ z) (h : Fintype.card T * z ≤ 1 / 2) :
    ∑ R ∈ s, z ^ R.card ≤ 2 := by
  rw [← sum_fiberwise_of_maps_to' (t := range (s.sup Multiset.card + 1)) (g := Multiset.card)
    (fun R hR => mem_range_succ_iff.2 (le_sup hR)) (z ^ ·)]
  refine (sum_le_sum fun k _ => ?_).trans (sum_geometric_two_le _)
  have : #{R ∈ s | R.card = k} ≤ Fintype.card T ^ k := by
    rw [← card_vector]
    exact card_le_card_of_surjOn (fun v : List.Vector T k => (v.1 : Multiset T)) fun R hR =>
      ⟨⟨R.toList, by simpa using (mem_filter.1 hR).2⟩, mem_univ _, by simp⟩
  calc _ ≤ (Fintype.card T : ℝ) ^ k * z ^ k := by rw [sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast this
    _ ≤ _ := by rw [← mul_pow]; gcongr

lemma frameSum_const_le {S : Box (ℕ × ℕ)} (hS : ∀ y, (S.diagrams (legWords (numLegs h w) y)).Finite) (x : ℕ → ℕ)
    {z : ℝ} (hz : 0 ≤ z) (hc : Fintype.card S.Tile * z ≤ 1 / 2) :
    frameSum S h w x (fun _ => z) ≤ 2 ^ ((w * h + 1) * 2 ^ h) := by
  simp only [frameSum, Box.total, finsum_mem_eq_finite_toFinset_sum _ (hS _), Multiset.map_const',
    Multiset.prod_replicate]
  calc _ ≤ ∑ y : Setting h w, ∏ i : Fin (2 ^ h), (2 : ℝ) := by gcongr; exact sum_pow_card_le _ hz hc
    _ = _ := by simp [Setting]; ring

end Round

end GaussianFoundations.Seed
end
end

-- PlanarCrossing/PlaneNetworks.lean
section
open Classical Finset

namespace GaussianFoundations.Seed

variable {m m' k k' ℓ i j : ℕ} {F G : List ℕ → ℕ} {u v : List ℕ}

lemma Below.mono (h : Below m ℓ u) (hm : m ≤ m') : Below m' ℓ u := ⟨h.1, fun y hy => (h.2 y hy).trans_le hm⟩

lemma Below.one (hu : Below m i u) (hv : Below m j v) {a : ℕ} (ha : a < m) : Below m (i + j + 1) (u ++ a :: v) := by
  unfold Below at *; grind

lemma Below.two (hu : Below m i u) (hv : Below m j v) {a b : ℕ} (ha : a < m) (hb : b < m) :
    Below m (i + j + 2) (u ++ a :: b :: v) := by
  unfold Below at *; grind

lemma Plane.congr (h : Plane m k ℓ F) (e : ∀ ys, Below m ℓ ys → G ys = F ys) : Plane m k ℓ G := by
  cases h with
  | cap h => exact .cap fun a ha => by rw [e _ (by simpa [Below])]; exact h a ha
  | merge t hG h => exact .merge t hG fun u v hu hv a ha b hb => by rw [e _ (hu.two hv ha hb), h u v hu hv a ha b hb]
  | split t hG h => exact .split t hG fun u v hu hv a ha => by rw [e _ (hu.one hv ha), h u v hu hv a ha]

lemma Plane.mono (h : Plane m k ℓ F) (hk : k ≤ k') : Plane m k' ℓ F := by
  induction h generalizing k' with
  | cap h => obtain _ | k' := k'; omega; exact .cap h
  | merge t hG h ih => obtain _ | k' := k'; omega; exact .merge t (ih (by omega)) h
  | split t hG h ih => obtain _ | k' := k'; omega; exact .split t (ih (by omega)) h

lemma Plane.le_pow (h : Plane m k ℓ F) (hm : 1 ≤ m) {ys : List ℕ} (hy : Below m ℓ ys) : F ys ≤ m ^ (2 * k) := by
  have cut {i j : ℕ} {ys : List ℕ} (h : Below m (i + j + 1) ys) :
      ∃ u a v, ys = u ++ a :: v ∧ Below m i u ∧ a < m ∧ Below m j v := by
    have hi : i < ys.length := by rw [h.1]; omega
    exact ⟨ys.take i, ys[i], ys.drop (i + 1), by simp, ⟨by simp; omega, fun y hy => h.2 y (List.mem_of_mem_take hy)⟩,
      h.2 _ (by simp), by simp [h.1], fun y hy => h.2 y (List.mem_of_mem_drop hy)⟩
  have bd {f : ℕ → ℕ} {B : ℕ} (h : ∀ c < m, f c ≤ B) : ∑ c ∈ range m, f c ≤ m * B := by
    simpa using sum_le_card_nsmul (range m) f B fun c hc => h c (mem_range.1 hc)
  induction h generalizing ys with
  | cap h =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hy.1
    exact (h a (hy.2 a (by simp))).trans (Nat.one_le_pow _ _ hm)
  | @merge k i j F G t hG h ih =>
    obtain ⟨u, a, v, rfl, hu, ha, hv⟩ := cut (j := j + 1) hy
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hv.1
    have hb := hv.2 b (by simp)
    have hv : Below m j v := by unfold Below at hv ⊢; grind
    rw [h u v hu hv a ha b hb]
    refine (bd (B := m ^ (2 * k)) fun c hc => ?_).trans ?_
    · split; exact ih (hu.one hv hc); simp
    · rw [← pow_succ']; exact Nat.pow_le_pow_right hm (by omega)
  | @split k i j F G t hG h ih =>
    obtain ⟨u, a, v, rfl, hu, ha, hv⟩ := cut hy
    rw [h u v hu hv a ha]
    refine (bd fun b hb => bd (B := m ^ (2 * k)) fun c hc => ?_).trans (by ring_nf; rfl)
    split; exact ih (hu.two hv hb hc); simp

lemma Plane.widen (h : Plane m k ℓ F) (hm : m ≤ m') :
    Plane m' k ℓ fun ys => if ∀ y ∈ ys, y < m then F ys else 0 := by
  have ext (f : ℕ → ℕ) : ∑ c ∈ range m, f c = ∑ c ∈ range m', if c < m then f c else 0 := by
    rw [← sum_filter]; congr 1; ext; simp; omega
  induction h with
  | cap h => exact .cap fun a _ => by simp; split; exact h a ‹_›; simp
  | merge t hG h ih =>
    refine .merge (fun a b c => a < m ∧ b < m ∧ t a b c) ih fun u v hu hv a _ b _ => ?_
    simp only [List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq]
    split_ifs with H
    · rw [h u v ⟨hu.1, H.1⟩ ⟨hv.1, H.2.2.2⟩ a H.2.1 b H.2.2.1, ext]
      exact sum_congr rfl fun c _ => by split_ifs <;> tauto
    · exact (sum_eq_zero fun c _ => by split_ifs <;> tauto).symm
  | split t hG h ih =>
    refine .split (fun a b c => a < m ∧ t a b c) ih fun u v hu hv a _ => ?_
    simp only [List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq]
    split_ifs with H
    · rw [h u v ⟨hu.1, H.1⟩ ⟨hv.1, H.2.2⟩ a H.2.1, ext]
      refine sum_congr rfl fun b _ => ?_
      split_ifs
      · rw [ext]; exact sum_congr rfl fun c _ => by split_ifs <;> tauto
      · exact (sum_eq_zero fun c _ => by split_ifs <;> tauto).symm
    · exact (sum_eq_zero fun b _ => sum_eq_zero fun c _ => by split_ifs <;> tauto).symm

lemma Plane.exists_widen (h : Plane m k ℓ F) (hm : m ≤ m') :
    ∃ G, Plane m' k ℓ G ∧ ∀ ys, Below m ℓ ys → G ys = F ys :=
  ⟨_, h.widen hm, fun _ hy => ite_eq_left hy.2⟩

lemma Plane.exists_merge (h : Plane m k (i + j + 1) G) (t : ℕ → ℕ → Prop) (f : ℕ → ℕ → ℕ) :
    ∃ F, Plane m (k + 1) (i + j + 2) F ∧ ∀ u v a b, u.length = i → f a b < m →
      F (u ++ a :: b :: v) = if t a b then G (u ++ f a b :: v) else 0 := by
  let T : ℕ → ℕ → ℕ → Bool := fun a b c => c = f a b ∧ t a b
  obtain ⟨F, hF⟩ : ∃ F : List ℕ → ℕ, ∀ u v a b, u.length = i →
      F (u ++ a :: b :: v) = ∑ c ∈ range m, if T a b c then G (u ++ c :: v) else 0 :=
    ⟨fun l => ∑ c ∈ range m, if T (l.drop i).headI (l.drop i).tail.headI c then
      G (l.take i ++ c :: (l.drop i).tail.tail) else 0, fun u v a b hu => by
        simp only [List.drop_left' hu, List.take_left' hu]; rfl⟩
  refine ⟨F, .merge T h fun u v hu _ a _ b _ => hF u v a b hu.1, fun u v a b hu hf => ?_⟩
  simp [hF u v a b hu, T, ite_and, hf]

lemma Plane.exists_split (h : Plane m k (i + j + 2) G) (t : ℕ → ℕ → Prop) (f : ℕ → ℕ) :
    ∃ F, Plane m (k + 1) (i + j + 1) F ∧ ∀ u v a, u.length = i → f a < m →
      F (u ++ a :: v) = ∑ c ∈ range m, if t a c then G (u ++ f a :: c :: v) else 0 := by
  let T : ℕ → ℕ → ℕ → Bool := fun a b c => b = f a ∧ t a c
  obtain ⟨F, hF⟩ : ∃ F : List ℕ → ℕ, ∀ u v a, u.length = i →
      F (u ++ a :: v) = ∑ b ∈ range m, ∑ c ∈ range m, if T a b c then G (u ++ b :: c :: v) else 0 :=
    ⟨fun l => ∑ b ∈ range m, ∑ c ∈ range m, if T (l.drop i).headI b c then
      G (l.take i ++ b :: c :: (l.drop i).tail) else 0, fun u v a hu => by
        simp only [List.drop_left' hu, List.take_left' hu]; rfl⟩
  refine ⟨F, .split T h fun u v hu _ a _ => hF u v a hu.1, fun u v a hu hf => ?_⟩
  simp [hF u v a hu, T, ite_and, hf]

def Drawn (m m' k ℓ : ℕ) (F : List ℕ → ℕ) : Prop := ∃ G, Plane m' k ℓ G ∧ ∀ ys, Below m ℓ ys → G ys = F ys

lemma Drawn.imp (h : Drawn m m' k ℓ F) (hk : k ≤ k') (e : ∀ ys, Below m ℓ ys → F ys = G ys) : Drawn m m' k' ℓ G := by
  obtain ⟨H, h, e'⟩ := h
  exact ⟨H, h.mono hk, fun ys hy => (e' ys hy).trans (e ys hy)⟩

lemma plane_one (hm : 1 ≤ m) (ℓ : ℕ) : Plane m (ℓ + 1) (ℓ + 1) fun _ => 1 := by
  induction ℓ with
  | zero => exact .cap fun _ _ => le_rfl
  | succ ℓ ih =>
    exact Plane.merge (i := ℓ) (j := 0) (fun _ _ c => c = 0) ih fun _ _ _ _ _ _ _ _ => by simp [show 0 < m from hm]

lemma Below.exists_concat (h : Below m (ℓ + 1) u) : ∃ v a, u = v ++ [a] ∧ Below m ℓ v ∧ a < m := by
  obtain rfl | ⟨v, a, rfl⟩ := u.eq_nil_or_concat'
  · simp [Below] at h
  · exact ⟨v, a, rfl, ⟨by simpa using h.1, fun x m => h.2 x (List.mem_append_left _ m)⟩, h.2 a (by simp)⟩

lemma Drawn.sum_last (h : Drawn m m' k (ℓ + 2) F) (hm : m ≤ m') :
    Drawn m m' (k + 1) (ℓ + 1) fun ys => ∑ z : Fin m, F (ys ++ [z.1]) := by
  obtain ⟨G, hG, e⟩ := h
  obtain ⟨H, hH, e'⟩ := Plane.exists_split (i := ℓ) (j := 0) hG (fun _ c => c < m) id
  refine ⟨H, hH, fun ys hy => ?_⟩
  obtain ⟨u, a, rfl, hu, ha⟩ := hy.exists_concat
  dsimp only
  rw [e' u [] a hu.1 (ha.trans_le hm), Fin.sum_univ_eq_sum_range (fun z => F (u ++ [a] ++ [z]))]
  refine (sum_subset_zero_on_sdiff (range_mono hm) (by simp; omega) fun c hc => ?_).symm
  rw [mem_range] at hc
  simpa [hc] using (e _ (hu.two (v := []) (j := 0) (by simp [Below]) ha hc)).symm

lemma Drawn.sum_lasts {q : ℕ} (h : Drawn m m' k (ℓ + q + 1) F) (hm : m ≤ m') :
    Drawn m m' (k + q) (ℓ + 1) fun ys => ∑ z : Fin q → Fin m, F (ys ++ List.ofFn fun i => (z i).1) := by
  induction q generalizing ℓ with
  | zero => simpa using h
  | succ q ih =>
    rw [show ℓ + (q + 1) = ℓ + 1 + q by omega] at h
    refine ((ih h).sum_last hm).imp le_rfl fun ys _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin (q + 1) => Fin m).sum_comp, Fintype.sum_prod_type]
    simp

lemma Drawn.row (h : Drawn m m' k (ℓ + 1) F) {D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D) (hm' : m * D ≤ m')
    (ok : ℕ → ℕ → ℕ → Prop) : Drawn m m' (k + 2 * (ℓ + 1)) (ℓ + 1)
      fun ys => ∑ σ ∈ range D, if ∀ p ≤ ℓ, ok σ p (ys.getD p 0) then F ys else 0 := by
  obtain ⟨G, hG, e⟩ := h
  have h1 : m ≤ m' := by nlinarith
  have h2 : D ≤ m' := by nlinarith
  have key (j : ℕ) : ∀ i, i + j = ℓ → ∃ H, Plane m' (k + 2 * j + 1) (ℓ + 2) H ∧ ∀ u v, Below m (i + 1) u →
      Below m j v → ∀ σ < D, H (u ++ σ :: v) =
        if ∀ p ≤ ℓ, i < p → ok σ p ((u ++ v).getD p 0) then F (u ++ v) else 0 := by
    induction j with
    | zero =>
      rintro i (rfl : i = ℓ)
      obtain ⟨H, hH, e'⟩ := Plane.exists_merge (i := i) (j := 0) hG (fun _ _ => True) fun a _ => a
      refine ⟨H, hH, fun u v hu hv σ _ => ?_⟩
      obtain rfl := List.length_eq_zero_iff.1 hv.1
      rw [ite_eq_left (by omega), List.append_nil, ← e u hu]
      obtain ⟨u, a, rfl, hu, ha⟩ := hu.exists_concat
      simpa using e' u [] a σ hu.1 (by omega)
    | succ j ih =>
      intro i hi
      obtain ⟨H, hH, eH⟩ := ih (i + 1) (by omega)
      obtain rfl : ℓ = i + 1 + j := by omega
      obtain ⟨H₁, hH₁, e₁⟩ := hH.exists_split (fun a c => c = a / m) (· % m)
      obtain ⟨H₂, hH₂, e₂⟩ := hH₁.exists_merge (fun σ y => ok σ (i + 1) y) fun σ y => y + m * σ
      refine ⟨H₂, hH₂, fun u v hu hv σ hσ => ?_⟩
      obtain ⟨y, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hv.1
      have hy := hv.2 y (by simp)
      have a1 : (y + m * σ) % m = y := by simp [Nat.mod_eq_of_lt hy]
      have a2 : (y + m * σ) / m = σ := by rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hy, zero_add]
      have a3 := eH (u ++ [y]) v (hu.one (j := 0) (by simp [Below]) hy)
        ⟨by simpa using hv.1, fun z hz => hv.2 z (by simp [hz])⟩ σ hσ
      have a4 : (u ++ y :: v).getD (i + 1) 0 = y := by simp [← hu.1]
      simp only [List.append_assoc, List.singleton_append] at a3
      rw [e₂ u v σ y hu.1 (by nlinarith), e₁ u v _ hu.1 (by rw [a1]; omega), a1, a2,
        sum_eq_single_of_mem σ (mem_range.2 (by omega)) (by simp +contextual)]
      simp only [↓reduceIte, a3, ← ite_and]
      refine if_congr ⟨fun ⟨a, b⟩ p hp hip => ?_, fun h => ⟨a4 ▸ h (i + 1) (by omega) (by omega),
        fun p hp hip => h p hp (by omega)⟩⟩ rfl rfl
      obtain rfl | hlt : p = i + 1 ∨ i + 1 < p := by omega
      · rwa [a4]
      · exact b p hp hlt
  obtain ⟨H, hH, eH⟩ := key ℓ 0 (zero_add _)
  obtain ⟨H₁, hH₁, e₁⟩ := Plane.exists_split (i := 0) (j := ℓ) (by rw [zero_add]; exact hH)
    (fun y σ => σ < D ∧ ok σ 0 y) id
  refine ⟨H₁, by rwa [zero_add] at hH₁, fun ys hv => ?_⟩
  obtain ⟨y, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hv.1
  have hy := hv.2 y (by simp)
  refine (e₁ [] v y rfl (hy.trans_le h1)).trans
    (sum_subset_zero_on_sdiff (range_mono h2) (by simp; omega) fun σ hσ => ?_).symm
  rw [mem_range] at hσ
  have := eH [y] v (by simpa [Below]) ⟨by simpa using hv.1, fun z hz => hv.2 z (by simp [hz])⟩ σ hσ
  simp only [List.singleton_append] at this
  simp only [List.nil_append, id, this]
  have : (∀ p ≤ ℓ, ok σ p ((y :: v).getD p 0)) ↔ ok σ 0 y ∧ ∀ p ≤ ℓ, 0 < p → ok σ p ((y :: v).getD p 0) :=
    ⟨fun h => ⟨h 0 (by omega), fun p hp _ => h p hp⟩, fun h p hp => by cases p; exact h.1; exact h.2 _ hp (by omega)⟩
  split_ifs <;> first | rfl | tauto

theorem gridClaim : GridClaim := by
  intro m ℓ q s a test hm hℓ hS
  obtain ⟨ℓ, rfl⟩ : ∃ l, ℓ = l + 1 := ⟨ℓ - 1, by omega⟩
  let pos : Fin (ℓ + 1) ⊕ Fin q → ℕ := fun p => finSumFinEquiv p
  have hpos (p) : pos p ≤ ℓ + q := by have := (finSumFinEquiv p).2; simp only [pos]; omega
  have key (T : Finset (Fin s)) : Drawn m (m ^ (a + 1)) ((2 * T.card + 1) * (ℓ + q + 1)) (ℓ + q + 1)
      fun ys => if ∀ c ∈ T, test c fun p => ys.getD (pos p) 0 then 1 else 0 := by
    induction T using Finset.induction with
    | empty => exact ⟨_, (plane_one (Nat.one_le_pow _ _ hm) _).mono (by simp), by simp⟩
    | insert c T hc ih =>
      obtain ⟨S, hSa, hdep⟩ := hS c
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      let code := Fintype.equivFin (S → Fin m)
      let full (z : S → Fin m) (p) : ℕ := if h : p ∈ S then z ⟨p, h⟩ else 0
      obtain ⟨ok, hok⟩ : ∃ ok : ℕ → ℕ → ℕ → Prop, ∀ z i y,
          ok (code z) i y ↔ test c (full z) ∧ ∀ p : S, pos p = i → (z p).1 = y :=
        ⟨fun σ i y => ∃ z, (code z).1 = σ ∧ test c (full z) ∧ ∀ p : S, pos p = i → (z p).1 = y, fun z i y => by
          simp only [Fin.val_inj, code.apply_eq_iff_eq, exists_eq_left]⟩
      refine (ih.row (D := Fintype.card (S → Fin m)) hm Fintype.card_pos ?_ ok).imp ?_ fun ys hy => ?_
      · rw [pow_succ']; gcongr; simpa using Nat.pow_le_pow_right hm hSa
      · rw [card_insert_of_notMem hc]; ring_nf; rfl
      · let z : S → Fin m := fun p => ⟨ys.getD (pos p) 0, by
          rw [List.getD_eq_getElem _ _ (by rw [hy.1]; exact Nat.lt_succ_of_le (hpos _))]; exact hy.2 _ (by simp)⟩
        have hz : test c (full z) = test c fun p => ys.getD (pos p) 0 := hdep fun p hp => dite_eq_left hp
        have e (z') : (∀ p ≤ ℓ + q, ok (code z') p (ys.getD p 0)) ↔ z' = z ∧ test c (full z') := by
          simp only [hok]
          exact ⟨fun h => ⟨funext fun p => Fin.ext ((h _ (hpos p)).2 p rfl), (h 0 (Nat.zero_le _)).1⟩,
            fun h i _ => ⟨h.2, fun p e => by rw [h.1, ← e]⟩⟩
        rw [sum_range, ← code.sum_comp]
        simp only [e, ite_and, sum_ite_eq', mem_univ, ↓reduceIte, hz, forall_mem_insert]
  refine ((key univ).sum_lasts (Nat.le_self_pow (by omega) m)).imp ?_ fun ys hy => ?_
  · simp only [card_univ, Fintype.card_fin]; nlinarith [Nat.zero_le (s * ℓ), Nat.zero_le (s * q)]
  · have (z : Fin q → Fin m) : (fun p => (ys ++ List.ofFn fun i => (z i).1).getD (pos p) 0) = assign ys z := by
      ext (p | p)
      · exact List.getD_append _ _ _ _ (by rw [hy.1]; exact p.2)
      · rw [List.getD_append_right _ _ _ _ (by simp [pos, hy.1])]; simp [pos, hy.1, assign]
    simp only [this]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

end GaussianFoundations.Seed
end

-- PlanarCrossing/Circuit/Part01.lean
section
namespace GaussianFoundations.Seed.Circ

open Ctx Filter

variable {Ω Ω' I α : Type} [Ctx Ω] [Ctx Ω'] {h n : I → ℕ} {P : Ω → I} {a b c : Ω → ℕ}

structure IsPar (h n : I → ℕ) (P : Ω → I) : Prop where
  fixed : Fixed P
  size : ∀ ω, h (P ω) ≤ size ω
  fan : ∀ ω, n (P ω) ≤ fan ω

lemma IsPar.weaken {π : Ω' → Ω} (hP : IsPar h n P) (hπ : Proj π) : IsPar h n fun ω => P (π ω) :=
  ⟨hP.fixed.weaken hπ, fun ω => (hP.size _).trans (hπ.size ω), fun ω => (hP.fan _).trans (hπ.fan ω)⟩

lemma IsPar.short (hP : IsPar h n P) (f : I → ℕ) (K : ℕ) (hf : ∀ p, f p ≤ h p ^ K) : Short fun ω => f (P ω) :=
  .fixed (hP.fixed.comp f) ⟨K, fun ω => (hf _).trans (Nat.pow_le_pow_left (hP.size ω) K)⟩

lemma IsPar.short_h (hP : IsPar h n P) : Short fun ω => h (P ω) := hP.short h 1 (by simp)

lemma Easy.of_fixed (ha : Fixed a) (hb : Easy b) (e : ∀ ω, a ω ≤ b ω) : Easy a :=
  .fixed ha (hb.tame.of_le fun ω => Nat.size_le_size (e ω))

lemma IsPar.easy (hP : IsPar h n P) (f : I → ℕ) (K : ℕ) (hf : ∀ p, f p ≤ 2 ^ h p ^ K) : Easy fun ω => f (P ω) :=
  .of_fixed (hP.fixed.comp f) (.pow (.const 2) (hP.short_h.pow K)) fun _ => hf _

lemma IsPar.lookup (hP : IsPar h n P) {F : Ω → ℕ → Prop} (hF : Fixed F) (ha : Easy a) :
    Test fun ω => F ω (a ω % 2 ^ n (P ω)) :=
  ha.joint.elim fun K hK => ⟨K + 0 + 1, fun ω₀ L hL => by
    refine ((hK ω₀ L hL).gate (P := fun ω => F ω (a ω % 2 ^ n (P ω)))
      ((List.range (n (P ω₀))).map fun j ω => (a ω).testBit j = true) (List.forall_mem_map.2 fun j _ => ⟨j, rfl⟩)
      (by simpa using hP.fan ω₀) fun ω hω ω' hω' e => ?_).subset (pow_add_pow_le ((two_le_size ω₀).trans hL) K 0) (by simp)
    simp only [List.forall_mem_map, List.mem_range] at e
    have : a ω % 2 ^ n (P ω₀) = a ω' % 2 ^ n (P ω₀) := Nat.eq_of_testBit_eq fun j => by
      simp only [Nat.testBit_mod_two_pow]; have := e j; grind
    rw [hF.eq _ _ hω.1, hF.eq _ _ hω'.1, hP.fixed.eq _ _ hω.1, hP.fixed.eq _ _ hω'.1, this]; exact id⟩

lemma IsPar.table (hP : IsPar h n P) (F : I → ℕ → ℕ → ℕ) (K : ℕ) (hF : ∀ p a j, F p a j ≤ 2 ^ h p ^ K)
    (h0 : ∀ p a j, F p a j ≠ 0 → a < 2 ^ n p ∧ j ≤ h p ^ K) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => F (P ω) (a ω) (b ω) := by
  have hP' := hP.weaken (Proj.id (Ω := (Ω × ℕ) × ℕ)).fst.fst
  have : Easy fun x : Ω × ℕ => F (P x.1) (a x.1 % 2 ^ n (P x.1)) x.2 :=
    .of_bits (hP'.lookup (F := fun x r => (F (P x.1.1) r x.1.2).testBit x.2 = true)
      ⟨fun x y e => by rw [hP.fixed.eq _ _ e.1.1, e.1.2, e.2]⟩ ha.up.up) ((hP.short_h.pow K).add (.const 1)).up.tame
      (by simp) fun x j e => Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right one_lt_two).1
        ((Nat.ge_two_pow_of_testBit e).trans (hF _ _ _)))
  have hlt : Test fun ω => a ω < 2 ^ n (P ω) :=
    (Test.cases (P := fun ω j => j ≤ n (P ω)) (.size ha)
      (.fixed ⟨fun x y e => by rw [hP.fixed.eq _ _ e.1, e.2]⟩)).congr fun _ => Nat.size_le
  refine (Easy.ite (d := inferInstance) hlt (.guard (fun ω => F (P ω) (a ω % 2 ^ n (P ω)))
    ((hP.short_h.pow K).add (.const 1)) hb this) (.const 0)).congr fun ω => ?_
  have := h0 (P ω) (a ω) (b ω)
  split_ifs with h1
  · rw [Nat.mod_eq_of_lt h1]
  all_goals omega

lemma IsPar.call (hP : IsPar h n P) (F : I → ℕ → ℕ → ℕ → ℕ) {K : ℕ} (hF : ∀ p, Fast (h p) (n p) K (F p))
    (ha : Easy a) (hb : Easy b) (hc : Easy c) : Easy fun ω => F (P ω) (a ω) (b ω) (c ω) := by
  have hq : Tame fun ω => Ctx.size ω + (a ω).size + (b ω).size + (c ω).size :=
    ((Tame.add ⟨1, by simp⟩ ha.tame).add hb.tame).add hc.tame
  have key (ω N) (hN : Ctx.size ω + (a ω).size + (b ω).size + (c ω).size ≤ N) : h (P ω) ≤ N ∧ 2 ≤ N ∧
      ∃ v : Fin 3 → Fin (2 ^ N), (v 0 : ℕ) = a ω ∧ (v 1 : ℕ) = b ω ∧ (v 2 : ℕ) = c ω :=
    ⟨(hP.size ω).trans (by omega), (two_le_size ω).trans (by omega), ![⟨a ω, Nat.size_le.1 (by omega)⟩,
      ⟨b ω, Nat.size_le.1 (by omega)⟩, ⟨c ω, Nat.size_le.1 (by omega)⟩], rfl, rfl, rfl⟩
  refine .of_bits (T := fun x => (F (P x.1) (a x.1) (b x.1) (c x.1)).testBit x.2 = true) ?_ (hq.pow K) (by simp)
    fun ω j e => (lt_size_of_testBit e).trans_le (Nat.size_le.2 ?_)
  swap
  · obtain ⟨h1, h2, v, e0, e1, e2⟩ := key ω _ le_rfl
    simpa only [e0, e1, e2] using (hF _ _ h1 h2).1 v
  obtain ⟨k, hk⟩ := hq.weaken (Proj.id (Ω := Ω × ℕ)).fst
  obtain ⟨A, hA⟩ := ha.up.joint
  obtain ⟨B, hB⟩ := hb.up.joint
  obtain ⟨C, hC⟩ := hc.up.joint
  refine ⟨A + B + 1 + C + 1 + k * K + 1, fun x₀ L hL => ?_⟩
  have hL2 := (two_le_size x₀).trans hL
  have key (x : Ω × ℕ) (hx : Ctx.size x ≤ L) := key x.1 (L ^ k) ((hk x).trans (Nat.pow_le_pow_left hx k))
  choose! h1 h2 v e0 e1 e2 using key
  obtain ⟨l, hl, hl', hm⟩ := (hF _ _ (h1 x₀ hL) (h2 x₀ hL)).2 x₀.2
  have H := (((hA x₀ L hL).union (hB x₀ L hL)).union (hC x₀ L hL)).mono le_rfl
    (B := {Q | ∃ i j, Q = fun x => (v x i : ℕ).testBit j = true}) (by
      rintro _ ⟨i, j, rfl⟩
      fin_cases i
      · exact ⟨_, .inl (.inl ⟨j, rfl⟩), fun x hx => by simp [e0 x hx.2]⟩
      · exact ⟨_, .inl (.inr ⟨j, rfl⟩), fun x hx => by simp [e1 x hx.2]⟩
      · exact ⟨_, .inr ⟨j, rfl⟩, fun x hx => by simp [e2 x hx.2]⟩)
  refine (H.subst (D' := Set.univ) (B := {fun v : Fin 3 → Fin (2 ^ L ^ k) =>
    (F (P x₀.1) (v 0) (v 1) (v 2)).testBit x₀.2 = true}) ⟨l, hl, hl', by rintro _ rfl; exact ⟨_, hm, by simp⟩⟩
    (hP.fan x₀.1) v (by simp) (by rintro _ ⟨i, j, rfl⟩; exact .inr ⟨i, j, rfl⟩)).mono ?_ ?_
  · rw [← pow_mul]
    linarith [pow_add_pow_le hL2 A B, pow_add_pow_le hL2 (A + B + 1) C, pow_add_pow_le hL2 (A + B + 1 + C + 1) (k * K)]
  · rintro _ rfl
    exact ⟨_, .inr ⟨_, rfl, rfl⟩, fun x hx => by simp [e0 x hx.2, e1 x hx.2, e2 x hx.2, hP.fixed.eq _ _ hx.1.1, hx.1.2]⟩

lemma IsPar.call₂ (hP : IsPar h n P) (F : I → ℕ → ℕ → ℕ) {K : ℕ} (hF : ∀ p, Fast (h p) (n p) K fun a b _ => F p a b)
    (ha : Easy a) (hb : Easy b) : Easy fun ω => F (P ω) (a ω) (b ω) := hP.call _ hF ha hb hb

lemma IsPar.call₁ (hP : IsPar h n P) (F : I → ℕ → ℕ) {K : ℕ} (hF : ∀ p, Fast (h p) (n p) K fun a _ _ => F p a)
    (ha : Easy a) : Easy fun ω => F (P ω) (a ω) := hP.call _ hF ha ha ha

lemma Test.of_toNat {u : Ω → Bool} (h : Easy fun ω => (u ω).toNat) : Test fun ω => u ω = true :=
  (Test.eq h (.const 1)).congr (by simp)

theorem eventually_fast (h n : I → ℕ) (hn : ∀ p, 2 ≤ n p) (F : I → ℕ → ℕ → ℕ → ℕ)
    (H : ∀ (Ω : Type) [Ctx Ω] (P : Ω → I) (a b c : Ω → ℕ), IsPar h n P → Easy a → Easy b → Easy c →
      Easy fun ω => F (P ω) (a ω) (b ω) (c ω)) : ∀ᶠ K in atTop, ∀ p, Fast (h p) (n p) K (F p) := by
  let : Ctx I := ⟨fun p p' => p' = p, n, fun p => max (h p) 2, ∅, hn, by simp⟩
  have hP : IsPar h n fun p : I => p := ⟨⟨fun _ _ e => e⟩, fun _ => le_max_left _ _, fun _ => le_rfl⟩
  obtain ⟨⟨k, hk⟩, K, hK⟩ := H (With (With (With I))) _ _ _ _ (hP.weaken Proj.id.old.old.old) (.val Proj.id.old.old)
    (.val Proj.id.old) (.val .id)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop K] with K' h1 h2 p L hL hL2
  let φ (v : Fin 3 → Fin (2 ^ L)) : With (With (With I)) := ⟨⟨⟨p, v 0⟩, v 1⟩, v 2⟩
  have hφ (v) : size (φ v) ≤ L :=
    max_le (max_le (max_le (max_le hL hL2) (Nat.size_le.2 (v 0).2)) (Nat.size_le.2 (v 1).2)) (Nat.size_le.2 (v 2).2)
  refine ⟨fun v => Nat.size_le.1 ((hk (φ v)).trans (pow_le_pow (hφ v) (by omega) h1)), fun j => ?_⟩
  obtain ⟨l, hl, hl', e⟩ := (Has.empty (n := n p) (D := Set.univ)
    (inp := {g | ∃ i k, g = fun v : Fin 3 → Fin (2 ^ L) => (v i : ℕ).testBit k})).subst (hK (φ 0) L (hφ 0)) le_rfl φ
    (fun v _ => ⟨rfl, hφ v⟩) (by
      rintro _ (⟨_, ⟨_, ⟨_, ⟨⟩, _⟩ | ⟨k, rfl⟩, rfl⟩ | ⟨k, rfl⟩, rfl⟩ | ⟨k, rfl⟩)
      exacts [.inl ⟨0, k, rfl⟩, .inl ⟨1, k, rfl⟩, .inl ⟨2, k, rfl⟩])
  obtain ⟨g, hg, e⟩ := e _ (.inr ⟨_, ⟨j, rfl⟩, rfl⟩)
  refine ⟨l, hl, hl'.trans (by simpa using Nat.pow_le_pow_right (by omega) h2), ?_⟩
  convert hg using 2 with v
  exact Bool.eq_iff_iff.2 (e v trivial).symm

lemma Easy.drop {f : Ω × ℕ → ℕ} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : Easy fun ω => f (ω, 0)) : Easy f :=
  (congrArg (Easy) (funext fun x : Ω × ℕ => e x.1 x.2)).mp (H.weaken Proj.id.fst)
lemma Easy.drop' {f : With Ω → ℕ} (e : ∀ ω j, f ⟨ω, 0⟩ = f ⟨ω, j⟩) (H : Easy fun ω => f ⟨ω, 0⟩) : Easy f :=
  (congrArg (Easy) (funext fun x : With Ω => e x.1 x.2)).mp (H.weaken Proj.id.old)
lemma Short.drop {f : Ω × ℕ → ℕ} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : Short fun ω => f (ω, 0)) : Short f :=
  (congrArg (Short) (funext fun x : Ω × ℕ => e x.1 x.2)).mp (H.weaken Proj.id.fst)
lemma Short.drop' {f : With Ω → ℕ} (e : ∀ ω j, f ⟨ω, 0⟩ = f ⟨ω, j⟩) (H : Short fun ω => f ⟨ω, 0⟩) : Short f :=
  (congrArg (Short) (funext fun x : With Ω => e x.1 x.2)).mp (H.weaken Proj.id.old)
lemma Test.drop {f : Ω × ℕ → Prop} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : Test fun ω => f (ω, 0)) : Test f :=
  (congrArg (Test) (funext fun x : Ω × ℕ => e x.1 x.2)).mp (H.weaken Proj.id.fst)
lemma Test.drop' {f : With Ω → Prop} (e : ∀ ω j, f ⟨ω, 0⟩ = f ⟨ω, j⟩) (H : Test fun ω => f ⟨ω, 0⟩) : Test f :=
  (congrArg (Test) (funext fun x : With Ω => e x.1 x.2)).mp (H.weaken Proj.id.old)
lemma Few.drop {f : Ω × ℕ → Finset ℕ} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : Few fun ω => f (ω, 0)) : Few f :=
  (congrArg (Few) (funext fun x : Ω × ℕ => e x.1 x.2)).mp (H.weaken Proj.id.fst)
lemma Few.drop' {f : With Ω → Finset ℕ} (e : ∀ ω j, f ⟨ω, 0⟩ = f ⟨ω, j⟩) (H : Few fun ω => f ⟨ω, 0⟩) : Few f :=
  (congrArg (Few) (funext fun x : With Ω => e x.1 x.2)).mp (H.weaken Proj.id.old)
lemma Fixed.drop {f : Ω × ℕ → α} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : Fixed fun ω => f (ω, 0)) : Fixed f :=
  (congrArg (Fixed) (funext fun x : Ω × ℕ => e x.1 x.2)).mp (H.weaken Proj.id.fst)
lemma Fixed.drop' {f : With Ω → α} (e : ∀ ω j, f ⟨ω, 0⟩ = f ⟨ω, j⟩) (H : Fixed fun ω => f ⟨ω, 0⟩) : Fixed f :=
  (congrArg (Fixed) (funext fun x : With Ω => e x.1 x.2)).mp (H.weaken Proj.id.old)
lemma IsPar.drop {f : Ω × ℕ → I} (e : ∀ ω j, f (ω, 0) = f (ω, j)) (H : IsPar h n fun ω => f (ω, 0)) : IsPar h n f :=
  (congrArg (IsPar h n) (funext fun x : Ω × ℕ => e x.1 x.2)).mp (H.weaken Proj.id.fst)
lemma IsPar.drop' {f : With Ω → I} (e : ∀ ω j, f ⟨ω, 0⟩ = f ⟨ω, j⟩) (H : IsPar h n fun ω => f ⟨ω, 0⟩) : IsPar h n f :=
  (congrArg (IsPar h n) (funext fun x : With Ω => e x.1 x.2)).mp (H.weaken Proj.id.old)

section Example

private structure Par where
  (h n w : ℕ)
  odd : ℕ → ℕ → Prop
  hn : 2 ≤ n
  hw : w ≤ h ^ 5

private def entry (w a j : ℕ) : ℕ := a / 2 ^ (w * j) % 2 ^ w

open Classical in
private noncomputable def tot (p : Par) (a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range p.h, 2 ^ (p.w * i) * ((Finset.range p.w).filter fun j =>
    p.odd i j ∧ a.testBit j = false ∧ ∀ k < j, k ≠ b → entry p.w a k > entry p.w b i).card

private lemma easy_entry (hc : Easy c) (ha : Easy a) (hb : Easy b) : Easy fun ω => entry (c ω) (a ω) (b ω) := by
  unfold entry; exact (ha.div_two_pow (hc.mul hb)).mod_two_pow hc

private lemma easy_tot {P : Ω → Par} (hP : IsPar Par.h Par.n P) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => tot (P ω) (a ω) (b ω) := by
  have hw := hP.short Par.w 5 Par.hw
  unfold tot
  apply Easy.sum_range
  · exact hP.short_h
  apply Easy.mul
  · exact Easy.pow (.const 2) (hw.up.mul Short.idx)
  apply Short.easy
  apply Short.card
  apply Few.filter
  · exact Few.range hw.up
  apply Test.and
  · exact Test.fixed ⟨fun x y e => by rw [hP.fixed.eq _ _ e.1.1, e.1.2, e.2]⟩
  apply Test.and
  · exact Test.bool_eq (Test.testBit ha.up.up Short.idx.easy) (Test.const _)
  apply Test.forall_lt
  · exact Short.idx
  apply Test.imp
  · exact (Test.eq Short.idx.easy hb.up.up.up).not
  exact Test.lt (easy_entry hw.easy.up.up.up hb.up.up.up Short.idx.easy.up.up)
    (easy_entry hw.easy.up.up.up ha.up.up.up Short.idx.easy)

example : ∀ᶠ K in atTop, ∀ p : Par, Fast p.h p.n K fun a b _ => ∑ j ∈ Finset.range p.h, tot p (a + j) b :=
  eventually_fast Par.h Par.n Par.hn _ fun Ω _ P a b c hP ha hb hc => by
    apply Easy.sum_range
    · exact hP.short_h
    exact easy_tot (hP.weaken Proj.id.fst) (ha.up.add Short.idx.easy) hb.up

end Example

end GaussianFoundations.Seed.Circ
end

-- PlanarCrossing/Packing/Line.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Pack

def opt {M : Type} [Zero M] (g : ℕ → M) (v : ℕ) : M := if v = 0 then 0 else g (v - 1)

variable (S : GaloisData)

def size : ℕ → ℕ := opt fun a => S.item.deg a + 1

def rank : ℕ → ℕ := opt fun a => S.key a + 1

def Packed (N : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ o < N, f o ≠ 0 → S.valid (f o - 1) ∧ ∑ p ∈ range o, size S (f p) = o ∧
    (range o).sup (fun p => rank S (f p)) ≤ S.key (f o - 1)

def items (N : ℕ) (f : ℕ → ℕ) : Finset ℕ := ((range N).filter (f · ≠ 0)).image (f · - 1)

def offset (R : Finset ℕ) (a : ℕ) : ℕ := ∑ b ∈ R with S.key b < S.key a, (S.item.deg b + 1)

def place (R : Finset ℕ) (o : ℕ) : ℕ := if h : ∃ a ∈ R, offset S R a = o then h.choose + 1 else 0

variable {S} {N o p a b : ℕ} {f : ℕ → ℕ} {R : Finset ℕ}

lemma mem_items_iff : a ∈ items N f ↔ ∃ o < N, f o ≠ 0 ∧ f o - 1 = a := by simp [items, and_assoc]

lemma Packed.key_lt (H : Packed S N f) (ho : o < N) (fo : f o ≠ 0) (fp : f p ≠ 0) (h : p < o) :
    S.key (f p - 1) < S.key (f o - 1) := by
  have := Finset.sup_le_iff.1 (H o ho fo).2.2 p (mem_range.2 h)
  rwa [rank, opt, ite_eq_right fp] at this

lemma Packed.key_lt_iff (H : Packed S N f) (ho : o < N) (hp : p < N) (fo : f o ≠ 0) (fp : f p ≠ 0) :
    S.key (f p - 1) < S.key (f o - 1) ↔ p < o := by
  refine ⟨fun h => ?_, H.key_lt ho fo fp⟩
  rcases lt_trichotomy p o with h' | rfl | h'
  · exact h'
  · omega
  · have := H.key_lt hp fp fo h'; omega

lemma Packed.sum_items_eq_sum_range {M : Type} [AddCommMonoid M] (H : Packed S N f) (g : ℕ → M) :
    ∑ a ∈ items N f, g a = ∑ o ∈ range N, opt g (f o) := by
  rw [items, sum_image, sum_filter]
  · simp [opt]
  · intro o ho p hp e
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ho hp e
    have h1 := H.key_lt_iff ho.1 hp.1 ho.2 hp.2
    have h2 := H.key_lt_iff hp.1 ho.1 hp.2 ho.2
    rw [e] at h1 h2; omega

lemma Packed.offset_eq (H : Packed S N f) (ho : o < N) (fo : f o ≠ 0) : offset S (items N f) (f o - 1) = o := by
  refine Eq.trans ?_ (H o ho fo).2.1
  rw [offset, sum_filter, H.sum_items_eq_sum_range, show range o = (range N).filter (· < o) by ext; simp; omega, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  by_cases fp : f p = 0
  · simp [opt, size, fp]
  · simp [opt, size, fp, H.key_lt_iff ho (mem_range.1 hp) fo fp]

lemma Packed.valid (H : Packed S N f) (ha : a ∈ items N f) : S.valid a := by
  obtain ⟨o, ho, fo, rfl⟩ := mem_items_iff.1 ha
  exact (H o ho fo).1

lemma Packed.place_items_eq (H : Packed S N f) (h0 : ∀ o, f o ≠ 0 → o < N) : place S (items N f) = f := by
  ext o
  unfold place
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h.choose_spec
    generalize h.choose = a at *
    obtain ⟨p, hp, fp, rfl⟩ := mem_items_iff.1 h1
    rw [H.offset_eq hp fp] at h2
    subst h2; omega
  · by_contra fo
    have fo := Ne.symm fo
    exact h ⟨_, mem_items_iff.2 ⟨o, h0 o fo, fo, rfl⟩, H.offset_eq (h0 o fo) fo⟩

lemma offset_lt (ha : a ∈ R) (h : S.key a < S.key b) : offset S R a < offset S R b :=
  sum_lt_sum_of_subset (i := a) (fun c => by simp only [mem_filter]; exact fun hc => ⟨hc.1, hc.2.trans h⟩)
    (by simp [ha, h]) (by simp) (by omega) (by simp)

lemma offset_lt_sum (ha : a ∈ R) : offset S R a < ∑ b ∈ R, (S.item.deg b + 1) :=
  sum_lt_sum_of_subset (filter_subset _ _) ha (by simp) (by omega) (by simp)

lemma offset_lt_iff (ha : a ∈ R) (hb : b ∈ R) : offset S R a < offset S R b ↔ S.key a < S.key b := by
  refine ⟨fun h => ?_, offset_lt ha⟩
  rcases lt_trichotomy (S.key a) (S.key b) with h' | h' | h'
  · exact h'
  · simp [offset, h'] at h
  · have := offset_lt hb h'; omega

lemma place_spec (h : place S R o ≠ 0) : place S R o - 1 ∈ R ∧ offset S R (place S R o - 1) = o := by
  unfold place at h ⊢
  split_ifs at h ⊢ with h'
  · exact h'.choose_spec
  · exact absurd rfl h

lemma place_offset (hR : Set.InjOn S.key R) (ha : a ∈ R) : place S R (offset S R a) = a + 1 := by
  have h : ∃ b ∈ R, offset S R b = offset S R a := ⟨a, ha, rfl⟩
  rw [place, dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  have := offset_lt_iff (S := S) ha h1
  have := offset_lt_iff (S := S) h1 ha
  exact congrArg (· + 1) (hR h1 ha (by omega))

lemma items_place_eq (hR : Set.InjOn S.key R) (hN : ∑ b ∈ R, (S.item.deg b + 1) ≤ N) : items N (place S R) = R := by
  ext a
  rw [mem_items_iff]
  constructor
  · rintro ⟨o, -, h, rfl⟩; exact (place_spec h).1
  · exact fun ha => ⟨_, (offset_lt_sum ha).trans_le hN, by simp [place_offset hR ha]⟩

lemma packed_place (hR : Set.InjOn S.key R) (hv : ∀ a ∈ R, S.valid a) : Packed S N (place S R) := by
  intro o _ fo
  obtain ⟨ha, e⟩ := place_spec fo
  generalize place S R o - 1 = a at *
  subst e
  refine ⟨hv a ha, ?_, Finset.sup_le fun p hp => ?_⟩
  · refine (sum_of_injOn (s := R.filter (S.key · < S.key a)) (f := fun b => S.item.deg b + 1) (offset S R)
      ?_ ?_ ?_ ?_).symm
    · intro b hb c hc e
      have := place_offset hR (mem_filter.1 hb).1
      rw [e, place_offset hR (mem_filter.1 hc).1] at this
      omega
    · exact fun b hb => mem_range.2 (offset_lt (mem_filter.1 hb).1 (mem_filter.1 hb).2)
    · intro p hp h
      by_cases fp : place S R p = 0
      · simp [size, opt, fp]
      · obtain ⟨hb, e⟩ := place_spec fp
        exact (h ⟨_, mem_filter.2 ⟨hb, (offset_lt_iff hb ha).1 (by rw [e]; exact mem_range.1 hp)⟩, e⟩).elim
    · intro b hb
      simp [place_offset hR (mem_filter.1 hb).1, size, opt]
  · by_cases fp : place S R p = 0
    · simp [rank, opt, fp]
    · obtain ⟨hb, e⟩ := place_spec fp
      rw [rank, opt, ite_eq_right fp]
      exact (offset_lt_iff hb ha).1 (by rw [e]; exact mem_range.1 hp)

def fld (W a j : ℕ) : ℕ := a / 2 ^ (W * j) % 2 ^ W

def enc (W n : ℕ) (g : ℕ → ℕ) : ℕ := ∑ j ∈ range n, g j * 2 ^ (W * j)

variable {W n : ℕ} {g : ℕ → ℕ}

lemma fld_lt (W a j : ℕ) : fld W a j < 2 ^ W := Nat.mod_lt _ (by positivity)

lemma fld_succ (j : ℕ) : fld W a (j + 1) = fld W (a / 2 ^ W) j := by
  rw [fld, fld, Nat.div_div_eq_div_mul]; congr 2; ring

lemma encode_succ : enc W (n + 1) g = g 0 + 2 ^ W * enc W n fun j => g (j + 1) := by
  rw [enc, enc, sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp
  · exact sum_congr rfl fun _ _ => by ring

lemma encode_add (g g' : ℕ → ℕ) : enc W n g + enc W n g' = enc W n fun j => g j + g' j := by
  simp [enc, add_mul, sum_add_distrib]

lemma encoding_lt_two_pow (h : ∀ j < n, g j < 2 ^ W) : enc W n g < 2 ^ (W * n) := by
  induction n generalizing g with
  | zero => simp [enc]
  | succ n ih =>
    have := ih (g := fun j => g (j + 1)) fun j hj => h _ (by omega)
    rw [encode_succ, mul_add, pow_add, mul_one]
    nlinarith [h 0 (by omega)]

lemma fld_encode (h : ∀ j < n, g j < 2 ^ W) {j : ℕ} (hj : j < n) : fld W (enc W n g) j = g j := by
  induction n generalizing g j with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    rw [encode_succ]
    cases j with
    | zero => simp [fld, Nat.mod_eq_of_lt h0]
    | succ j =>
      rw [fld_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun j hj => h _ (by omega)) (by omega)

lemma encode_fld (ha : a < 2 ^ (W * n)) (h : ∀ j < n, fld W a j = g j) : enc W n g = a := by
  induction n generalizing g a with
  | zero => simp [enc] at ha ⊢; omega
  | succ n ih =>
    rw [encode_succ, ih (a := a / 2 ^ W), ← h 0 (by omega)]
    · simp [fld, Nat.mod_add_div]
    · exact Nat.div_lt_of_lt_mul (ha.trans_eq (by ring))
    · exact fun j hj => (fld_succ j).symm.trans (h _ (by omega))

end GaussianFoundations.Seed.Pack
end
end

