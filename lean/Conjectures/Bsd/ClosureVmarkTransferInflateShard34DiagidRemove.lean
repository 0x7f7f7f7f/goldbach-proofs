import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureVmarkTransferMarkedonShift
import Conjectures.Bsd.ClosureVmarkTransferFullDiagidShift
import Conjectures.Bsd.ClosureVmarkTransferDiagidInputs
import Conjectures.Bsd.ClosureVmarkTransferInflateShard33Domain
import Conjectures.Bsd.ClosureVmarkTransferMarkedonLattice

private lemma a25ValidMono {u v : Finset ℕ} (le : u ⊆ v)
    {A : Conjectures.Bsd.SeedC03.HMat ℕ} (h : (Conjectures.Bsd.SeedC04.WallDom.rat u).Valid A) : (Conjectures.Bsd.SeedC04.WallDom.rat v).Valid A :=
  ⟨⟨fun _ _ e => le (h.1.1 e), fun _ _ e => le (h.1.2 e)⟩, h.2⟩

private lemma a25MarkedOnMono {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh}
    [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P]
    [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] {E : Conjectures.Bsd.SeedEcTower.Curve}
    {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)} {s : Finset ℕ}
    {G₁ G₂ : Conjectures.Bsd.SeedC03.HMat ℕ → Prop} {D₁ D₂ : Conjectures.Bsd.SeedC03.HMat ℕ → Conjectures.Bsd.SeedC03.QRow ℕ → Prop}
    (hg : ∀ H, G₂ H → G₁ H)
    (hd : ∀ A v, Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → D₂ A v → D₁ A v)
    (h : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q s G₁ D₁ m) :
    Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q s G₂ D₂ m := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro A H u a b e
    exact h.laws.on a (hg H b) e
  · intro A a
    exact h.laws.one a
  · intro A H u v a b e f
    exact h.laws.add a (hg H b) e f
  · intro A H K u v a b c e f
    exact h.laws.mul a (hg H b) (hg K c) e f
  · intro A H u p a b e hp
    exact h.laws.comm a (hg H b) e hp
  · intro A H u v a b e g ne
    exact h.cover a (hg H b) e g ne
  · intro A a c
    exact h.linear a c
  · intro A H f v a b e row dom Bx w g bb
    exact h.map_cut a (hg H b) e row (hd A v row dom) Bx w g bb

private lemma a62ValidSum {u : Finset ℕ} {A B : Conjectures.Bsd.SeedC03.HMat ℕ}
    (a : (Conjectures.Bsd.SeedC04.WallDom.rat u).Valid A) (b : (Conjectures.Bsd.SeedC04.WallDom.rat u).Valid B) :
    (Conjectures.Bsd.SeedC04.WallDom.rat u).Valid (A + B) := by
  have hit (i j : ℕ) (e : (A + B).mat i j ≠ 0) :
      A.mat i j ≠ 0 ∨ B.mat i j ≠ 0 := by
    by_contra! z
    change A.mat i j + B.mat i j ≠ 0 at e
    simp [z.1, z.2] at e
  exact ⟨⟨fun i j e => (hit i j e).elim (fun h => a.1.1 h)
      (fun h => b.1.1 h),
    fun i j e => (hit i j e).elim (fun h => a.1.2 h)
      (fun h => b.1.2 h)⟩,
    fun i j => add_mem (a.2 i j) (b.2 i j)⟩

theorem Conjectures.Bsd.ClosureVmarkTransferInflateShard34DiagidRemove : ((∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → ∀ (l r : Finset ℕ) (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' r 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun _ _ => True) m' → ∃ (q'' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m'' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q'' r 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q'' r (Conjectures.Bsd.SeedC04.WallDom.rat (l ∪ r)).Valid (fun _ _ => True) m'') → ∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → ∀ (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ l₂₃ l₂₄ l₂₅ l₂₆ l₂₇ l₂₈ l₂₉ l₃₀ l₃₁ l₃₂ l₃₃ l₃₄ r s : Finset ℕ) (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)) (D : Conjectures.Bsd.SeedC03.HMat ℕ → Conjectures.Bsd.SeedC03.QRow ℕ → Prop), s ⊆ r → Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' r 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₃).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₄).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₅).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₆).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₇).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₈).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₉).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₀).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₁).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₂).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₃).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₄).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₅).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₆).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₇).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₈).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₁₉).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₀).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₁).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₂).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₃).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₄).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₅).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₆).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₇).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₈).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₂₉).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₃₀).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₃₁).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₃₂).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₃₃).Valid (fun _ _ => True) m' → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l₃₄).Valid (fun _ _ => True) m' → ∃ (q'' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m'' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q'' s 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q'' s (Conjectures.Bsd.SeedC04.WallDom.rat ((l₁ ∩ l₂ ∩ l₃ ∩ l₄ ∩ l₅ ∩ l₆ ∩ l₇ ∩ l₈ ∩ l₉ ∩ l₁₀ ∩ l₁₁ ∩ l₁₂ ∩ l₁₃ ∩ l₁₄ ∩ l₁₅ ∩ l₁₆ ∩ l₁₇ ∩ l₁₈ ∩ l₁₉ ∩ l₂₀ ∩ l₂₁ ∩ l₂₂ ∩ l₂₃ ∩ l₂₄ ∩ l₂₅ ∩ l₂₆ ∩ l₂₇ ∩ l₂₈ ∩ l₂₉ ∩ l₃₀ ∩ l₃₁ ∩ l₃₂ ∩ l₃₃ ∩ l₃₄) ∪ s)).Valid (fun A v => D (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s) + A) v) m'') := by
  intro hinfl
  intro T _ _ _ W _ _ _ _ _ _ P _ _ _ _ E K D₀ q good l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ l₂₃ l₂₄ l₂₅ l₂₆ l₂₇ l₂₈ l₂₉ l₃₀ l₃₁ l₃₂ l₃₃ l₃₄ r s q' m' D hsr hf hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15 hm16 hm17 hm18 hm19 hm20 hm21 hm22 hm23 hm24 hm25 hm26 hm27 hm28 hm29 hm30 hm31 hm32 hm33 hm34
  have hm3334 : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat (l₃₃ ∩ l₃₄)).Valid (fun _ _ => True) m' :=
    a25MarkedOnMono
      (fun H hH => ⟨a25ValidMono Finset.inter_subset_left hH,
        a25ValidMono Finset.inter_subset_right hH⟩)
    (fun A v _ _ => Or.inl trivial)
    (Conjectures.Bsd.ClosureVmarkTransferMarkedonLattice hm33 hm34)
  obtain ⟨q2, m2, hf2, hm2⟩ :=
    Conjectures.Bsd.ClosureVmarkTransferInflateShard33Domain hinfl (D₀ := D₀) (q := q)
      T good l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ l₂₃ l₂₄ l₂₅ l₂₆ l₂₇ l₂₈ l₂₉ l₃₀ l₃₁ l₃₂ (l₃₃ ∩ l₃₄) r q' m' D hf hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15 hm16 hm17 hm18 hm19 hm20 hm21 hm22 hm23 hm24 hm25 hm26 hm27 hm28 hm29 hm30 hm31 hm32 hm3334
  have hm2' : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q2 r (Conjectures.Bsd.SeedC04.WallDom.rat ((l₁ ∩ l₂ ∩ l₃ ∩ l₄ ∩ l₅ ∩ l₆ ∩ l₇ ∩ l₈ ∩ l₉ ∩ l₁₀ ∩ l₁₁ ∩ l₁₂ ∩ l₁₃ ∩ l₁₄ ∩ l₁₅ ∩ l₁₆ ∩ l₁₇ ∩ l₁₈ ∩ l₁₉ ∩ l₂₀ ∩ l₂₁ ∩ l₂₂ ∩ l₂₃ ∩ l₂₄ ∩ l₂₅ ∩ l₂₆ ∩ l₂₇ ∩ l₂₈ ∩ l₂₉ ∩ l₃₀ ∩ l₃₁ ∩ l₃₂ ∩ l₃₃ ∩ l₃₄) ∪ r)).Valid D m2 :=
    a25MarkedOnMono
    (fun H hH => a25ValidMono
      (show ((l₁ ∩ l₂ ∩ l₃ ∩ l₄ ∩ l₅ ∩ l₆ ∩ l₇ ∩ l₈ ∩ l₉ ∩ l₁₀ ∩ l₁₁ ∩ l₁₂ ∩ l₁₃ ∩ l₁₄ ∩ l₁₅ ∩ l₁₆ ∩ l₁₇ ∩ l₁₈ ∩ l₁₉ ∩ l₂₀ ∩ l₂₁ ∩ l₂₂ ∩ l₂₃ ∩ l₂₄ ∩ l₂₅ ∩ l₂₆ ∩ l₂₇ ∩ l₂₈ ∩ l₂₉ ∩ l₃₀ ∩ l₃₁ ∩ l₃₂ ∩ l₃₃ ∩ l₃₄) ∪ r) ⊆ ((l₁ ∩ l₂ ∩ l₃ ∩ l₄ ∩ l₅ ∩ l₆ ∩ l₇ ∩ l₈ ∩ l₉ ∩ l₁₀ ∩ l₁₁ ∩ l₁₂ ∩ l₁₃ ∩ l₁₄ ∩ l₁₅ ∩ l₁₆ ∩ l₁₇ ∩ l₁₈ ∩ l₁₉ ∩ l₂₀ ∩ l₂₁ ∩ l₂₂ ∩ l₂₃ ∩ l₂₄ ∩ l₂₅ ∩ l₂₆ ∩ l₂₇ ∩ l₂₈ ∩ l₂₉ ∩ l₃₀ ∩ l₃₁ ∩ l₃₂ ∩ (l₃₃ ∩ l₃₄)) ∪ r) from
        by intro x hx
           simp only [Finset.mem_union, Finset.mem_inter] at hx ⊢
           tauto) hH)
    (fun A v _ d => d) hm2
  refine ⟨q2.shift (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s)), fun H A u => m2 H (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s) + A) u,
    Conjectures.Bsd.ClosureVmarkTransferFullDiagidShift hsr hf2, ?_⟩
  exact a25MarkedOnMono
    (fun H hH => a25ValidMono
      (show ((l₁ ∩ l₂ ∩ l₃ ∩ l₄ ∩ l₅ ∩ l₆ ∩ l₇ ∩ l₈ ∩ l₉ ∩ l₁₀ ∩ l₁₁ ∩ l₁₂ ∩ l₁₃ ∩ l₁₄ ∩ l₁₅ ∩ l₁₆ ∩ l₁₇ ∩ l₁₈ ∩ l₁₉ ∩ l₂₀ ∩ l₂₁ ∩ l₂₂ ∩ l₂₃ ∩ l₂₄ ∩ l₂₅ ∩ l₂₆ ∩ l₂₇ ∩ l₂₈ ∩ l₂₉ ∩ l₃₀ ∩ l₃₁ ∩ l₃₂ ∩ l₃₃ ∩ l₃₄) ∪ s) ⊆ ((l₁ ∩ l₂ ∩ l₃ ∩ l₄ ∩ l₅ ∩ l₆ ∩ l₇ ∩ l₈ ∩ l₉ ∩ l₁₀ ∩ l₁₁ ∩ l₁₂ ∩ l₁₃ ∩ l₁₄ ∩ l₁₅ ∩ l₁₆ ∩ l₁₇ ∩ l₁₈ ∩ l₁₉ ∩ l₂₀ ∩ l₂₁ ∩ l₂₂ ∩ l₂₃ ∩ l₂₄ ∩ l₂₅ ∩ l₂₆ ∩ l₂₇ ∩ l₂₈ ∩ l₂₉ ∩ l₃₀ ∩ l₃₁ ∩ l₃₂ ∩ l₃₃ ∩ l₃₄) ∪ r) from
        by intro x hx
           rcases Finset.mem_union.mp hx with h | h
           · exact Finset.mem_union_left _ h
           · exact Finset.mem_union_right _ (hsr h)) hH)
    (fun A v _ d => d) (Conjectures.Bsd.ClosureVmarkTransferMarkedonShift hsr
      (fun A hA => a62ValidSum
        (a25ValidMono Finset.sdiff_subset
          Conjectures.Bsd.ClosureVmarkTransferDiagidInputs.1)
        (a25ValidMono hsr hA)) hm2')
