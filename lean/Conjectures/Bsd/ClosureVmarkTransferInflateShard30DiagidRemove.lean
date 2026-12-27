import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureVmarkTransferMarkedonShift
import Conjectures.Bsd.ClosureVmarkTransferFullDiagidShift
import Conjectures.Bsd.ClosureVmarkTransferDiagidInputs
import Conjectures.Bsd.ClosureVmarkTransferInflateShard29Domain
import Conjectures.Bsd.ClosureVmarkTransferMarkedonLattice
import Conjectures.Bsd.ClosureVmarkTransferInflateShard6Domain

open Conjectures.Bsd
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC04.WallDom
  Conjectures.Bsd.RadcomC06Faithful Conjectures.Bsd.RadcomMegaC04C06

private lemma validLarge {u v : Finset ℕ} (le : u ⊆ v) {A : Conjectures.Bsd.SeedC03.HMat ℕ}
    (h : (rat u).Valid A) : (rat v).Valid A :=
  ⟨⟨fun _ _ e => le (h.1.1 e),fun _ _ e => le (h.1.2 e)⟩,h.2⟩

private lemma validSum {u : Finset ℕ} {A B : Conjectures.Bsd.SeedC03.HMat ℕ}
    (a : (rat u).Valid A) (b : (rat u).Valid B) : (rat u).Valid (A+B) := by
  have hit (i j : ℕ) (e : (A+B).mat i j ≠ 0) : A.mat i j ≠ 0 ∨ B.mat i j ≠ 0 := by
    by_contra! z
    change A.mat i j+B.mat i j ≠ 0 at e
    simp [z.1,z.2] at e
  exact ⟨⟨fun i j e => (hit i j e).elim (fun h => a.1.1 h) (fun h => b.1.1 h),
    fun i j e => (hit i j e).elim (fun h => a.1.2 h) (fun h => b.1.2 h)⟩,
    fun i j => add_mem (a.2 i j) (b.2 i j)⟩

theorem Conjectures.Bsd.ClosureVmarkTransferInflateShard30DiagidRemove : ((∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → ∀ (l r : Finset ℕ) (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' r 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun _ _ => True) m' → ∃ (q'' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m'' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q'' r 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q'' r (Conjectures.Bsd.SeedC04.WallDom.rat (l ∪ r)).Valid (fun _ _ => True) m'') → ∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → ∀ (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ l₂₃ l₂₄ l₂₅ l₂₆ l₂₇ l₂₈ l₂₉ l₃₀ r s : Finset ℕ) (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)) (D : Conjectures.Bsd.SeedC03.HMat ℕ → Conjectures.Bsd.SeedC03.QRow ℕ → Prop), s ⊆ r → Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' r 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₃).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₄).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₅).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₆).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₇).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₈).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₉).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₀).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₁).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₂).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₃).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₄).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₅).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₆).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₇).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₈).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₉).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₀).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₁).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₂).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₃).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₄).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₅).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₆).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₇).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₈).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₉).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₃₀).Valid (fun _ _ => True) m' → ∃ (q'' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m'' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q'' s 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q'' s (Conjectures.Bsd.SeedC04.WallDom.rat ((l₁ ∩ l₂ ∩ l₃ ∩ l₄ ∩ l₅ ∩ l₆ ∩ l₇ ∩ l₈ ∩ l₉ ∩ l₁₀ ∩ l₁₁ ∩ l₁₂ ∩ l₁₃ ∩ l₁₄ ∩ l₁₅ ∩ l₁₆ ∩ l₁₇ ∩ l₁₈ ∩ l₁₉ ∩ l₂₀ ∩ l₂₁ ∩ l₂₂ ∩ l₂₃ ∩ l₂₄ ∩ l₂₅ ∩ l₂₆ ∩ l₂₇ ∩ l₂₈ ∩ l₂₉ ∩ l₃₀) ∪ s)).Valid (fun A v => D (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s) + A) v) m'') := by
  intro h T _ _ _ W _ _ _ _ _ _ P _ _ _ _ E K D₀ q good l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ l₂₃ l₂₄ l₂₅ l₂₆ l₂₇ l₂₈ l₂₉ l₃₀ r s a m D st hf ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  let I := l₁ ∩ l₂ ∩ l₃ ∩ l₄ ∩ l₅ ∩ l₆ ∩ l₇ ∩ l₈ ∩ l₉ ∩ l₁₀ ∩ l₁₁ ∩ l₁₂ ∩ l₁₃ ∩ l₁₄ ∩ l₁₅ ∩ l₁₆ ∩ l₁₇ ∩ l₁₈ ∩ l₁₉ ∩ l₂₀ ∩ l₂₁ ∩ l₂₂ ∩ l₂₃ ∩ l₂₄ ∩ l₂₅ ∩ l₂₆ ∩ l₂₇ ∩ l₂₈ ∩ l₂₉ ∩ l₃₀
  have shrink : I ⊆ l₁ := by
    intro x hx
    simp only [I, Finset.mem_inter] at hx
    exact hx.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have mark : PacketRFMarkedOn a r (rat I).Valid (fun _ _ => True) m := by
    refine ⟨⟨?_,ha.laws.one,?_,?_,?_⟩,?_,ha.linear,?_⟩
    · intro A H f u v
      exact ha.laws.on u (validLarge shrink v)
    · intro A H f g u v
      exact ha.laws.add u (validLarge shrink v)
    · intro A H K f g u v w
      exact ha.laws.mul u (validLarge shrink v) (validLarge shrink w)
    · intro A H f p u v
      exact ha.laws.comm u (validLarge shrink v)
    · intro A H f g u v
      exact ha.cover u (validLarge shrink v)
    · intro A H f v u w
      exact ha.map_cut u (validLarge shrink w)
  obtain ⟨b,n,bf,hr⟩ := h T (D₀ := D₀) (q := q) good I r a m hf mark
  have sub : I ∪ s ⊆ I ∪ r := Finset.union_subset_union (Finset.Subset.refl _) st
  have hm : PacketRFMarkedOn b r (rat (I ∪ s)).Valid D n := by
    refine ⟨⟨?_,hr.laws.one,?_,?_,?_⟩,?_,hr.linear,?_⟩
    · intro A H f u v
      exact hr.laws.on u (validLarge sub v)
    · intro A H f g u v
      exact hr.laws.add u (validLarge sub v)
    · intro A H K f g u v w
      exact hr.laws.mul u (validLarge sub v) (validLarge sub w)
    · intro A H f p u v
      exact hr.laws.comm u (validLarge sub v)
    · intro A H f g u v
      exact hr.cover u (validLarge sub v)
    · intro A H f v u w e row _ Bx g j k
      exact hr.map_cut u (validLarge sub w) e row trivial Bx g j k
  refine ⟨_,_,ClosureVmarkTransferFullDiagidShift st bf,
    ClosureVmarkTransferMarkedonShift st ?_ hm⟩
  intro A v
  exact validSum (validLarge Finset.sdiff_subset ClosureVmarkTransferDiagidInputs.1)
    (validLarge st v)
