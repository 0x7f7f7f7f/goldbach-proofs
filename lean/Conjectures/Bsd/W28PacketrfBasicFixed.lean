import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_01_Det


open Conjectures.Bsd

namespace E132Aux

theorem compl07 {L : Type*} [Lattice L] {lo hi x y : L}
    (h : RadcomMegaC04C06.IsComplOn lo hi x y) :
    RadcomMegaC07C08.IsComplOn lo hi x y := ⟨h.inf, h.sup⟩

theorem splits07 {L : Type*} [Lattice L] {x y u : L}
    (h : RadcomMegaC04C06.SplitsAt x y u) :
    RadcomMegaC07C08.SplitsAt x y u := ⟨h.lower, h.upper, h.sup⟩

theorem fan07 {L Λ : Type*} [Lattice L] {lo hi : L} {a : ℝ} {P : Λ → ℝ → L}
    (h : RadcomMegaC04C06.IsFan lo hi a P) : RadcomMegaC07C08.IsFan lo hi a P :=
  ⟨h.le, h.pos, h.mem, h.anti, h.zero, h.full, fun hp => compl07 (h.compl hp)⟩

theorem fanStable07 {L Λ : Type*} [Lattice L] {lo hi : L} {a : ℝ} {P : Λ → ℝ → L} {u : L}
    (h : RadcomMegaC04C06.FanStable lo hi a P u) :
    RadcomMegaC07C08.FanStable lo hi a P u :=
  ⟨h.mem, fun hp => splits07 (h.splits hp)⟩

theorem fanFam07 {L Λ ι : Type*} [Lattice L] {lo hi : L} {s : Set ι}
    {a a' : ι → ℝ} {P : ι → Λ → ℝ → L}
    (ha : ∀ i ∈ s, a' i = a i)
    (h : RadcomMegaC04C06.IsFanFam lo hi s a P) :
    RadcomMegaC07C08.IsFanFam lo hi s a' P where
  le := h.le
  fan hi' := by
    rw [ha _ hi']
    exact fan07 (h.fan hi')
  stable hi' hj' hij g t := by
    rw [ha _ hi']
    exact fanStable07 (h.stable hi' hj' hij g t)


theorem packetRow04 {s : Finset ℕ} {v : SeedC03.QRow ℕ}
    (h : SeedC04.PacketRow s v) : RadcomMegaC04C06.PacketRow s v := by
  cases h with
  | axis hi => exact .axis hi
  | pair hi hj hne hz => exact .pair hi hj hne hz

theorem posDefOn04 {A : SeedC03.HMat ℕ} {s : Finset ℕ}
    (h : RadcomMegaC07C08.hmatPosDefOn A s) : A.PosDefOn s := by
  intro x hrows hx
  have hx' : TowerUnified.QMatEquiv ℕ Unit x ≠ 0 := by
    intro hzero
    apply hx
    apply SeedC03.QMat.ext
    intro i j
    have h1 := congrArg (fun M : SeedEcTower.QMat ℕ Unit => M.toMatrix i j) hzero
    simpa using h1
  have hrows' : SeedEcTower.QMat.Rows (TowerUnified.QMatEquiv ℕ Unit x) s := by
    intro i j hij
    exact hrows hij
  have h2 := h hrows' hx'
  rw [SeedEcTower.HMat.quad, TowerUnified.hmatEquiv_mat, ← TowerUnified.qmatEquiv_adj,
    ← TowerUnified.qmatEquiv_mul, ← TowerUnified.qmatEquiv_mul] at h2
  exact h2

theorem ratReal04 {t : ℝ} (h : RadcomMegaC07C08.RatReal t) :
    SeedC04.RatReal t := h

theorem coreFixed {W : SeedC03.Coh} [RadcomMegaC04C06.Coords W]
    {P : SeedC04.GoodSet} [instR : RadcomC06Faithful.RRegular W P]
    {E : SeedEcTower.Curve} {q : RadcomC06Faithful.PacketRF W P E}
    {s : Finset ℕ} {c : ℝ}
    (z07 : RadcomMegaC07C08.Zonal W)
    (hhere : z07.toHere = RadcomMegaC04C06.Zonal.toHere)
    (h : RadcomMegaC04C06.PacketRFCore q s c) :
    @SpineP677.PacketCoreFixed W z07.toHere P
      (cast (show @RadcomC06Faithful.RRegular W RadcomMegaC04C06.Zonal.toHere P =
        @RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E
      (cast (show @RadcomC06Faithful.PacketRF W RadcomMegaC04C06.Zonal.toHere P instR E =
        @RadcomC06Faithful.PacketRF W z07.toHere P
          (cast (show @RadcomC06Faithful.RRegular W RadcomMegaC04C06.Zonal.toHere P =
            @RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E
        from by cases z07; simp only [] at hhere; subst hhere; rfl) q) z07 s c := by
  letI : RadcomMegaC07C08.Zonal W := z07
  cases z07
  simp only [] at hhere
  subst hhere
  letI : (RadcomC06Faithful.R W P).Length :=
    (RadcomC06Faithful.rpack W P).length
  exact
      { wall := ⟨h.wall.laws, h.wall.cover, fun {A} hv => h.wall.rk hv⟩
        le := fun hv hr B w g b => h.le hv (packetRow04 hr) B w g b
        packet_ok := fun hv hpd hr =>
          let hpkt := h.packet hv (posDefOn04 hpd) (packetRow04 hr)
          { fan := fun B w => fan07 (hpkt.fan B w)
            spec_fan := fun {p} hp {d} hd B w => fan07 (hpkt.spec_fan hp hd B w)
            map_rad := hpkt.map_rad
            map_res := hpkt.map_res }
        map_wall := fun hv hp hr B w g b =>
          h.map_wall hv hp (packetRow04 hr) B w g b
        inf := fun hv hpd hr ht ht0 htle B w g =>
          h.inf hv (posDefOn04 hpd) (packetRow04 hr) (ratReal04 ht) ht0 htle B w g
        inf_spec := by
          intro A v t hv hpd hr ht ht0 htle p d hp hd B w g
          exact h.inf_spec hv (posDefOn04 hpd) (packetRow04 hr) (ratReal04 ht)
            ht0 htle hp hd B w g }


theorem diag_re_pos {A : SeedC03.HMat ℕ} {s : Finset ℕ} {k : ℕ}
    (hk : k ∈ s) (hpd : A.PosDefOn s) : 0 < (A.mat.toMatrix k k).re := by
  have hrows : SeedC03.QMat.Rows (SeedC03.QMat.single k () (1 : Quaternion ℝ)) s := by
    intro i j hne
    by_cases hik : i = k
    · exact hik ▸ hk
    · exfalso
      apply hne
      rw [SeedC03.QMat.single_apply]
      simp [hik]
  have hne : SeedC03.QMat.single k () (1 : Quaternion ℝ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun M : SeedC03.QCol ℕ => M.toMatrix k ()) h0
    simp [SeedC03.QMat.single_apply] at h1
  have h := hpd hrows hne
  have hquad : A.quad (SeedC03.QMat.single k () (1 : Quaternion ℝ)) =
      (A.mat.toMatrix k k).re := by
    simp only [SeedC03.HMat.quad, SeedC03.QMat.tr, SeedC03.QMat.mul_apply,
      SeedC03.QMat.adj_apply, SeedC03.QMat.single_apply, finsum_unique]
    rw [finsum_eq_single _ k (fun b hb => by simp [hb]),
      finsum_eq_single _ k (fun b hb => by simp [hb])]
    simp
  rwa [hquad] at h


theorem span_unitRow_diag {A : SeedC03.HMat ℕ} {s : Finset ℕ} {i : ℕ}
    (hi : i ∈ s) (hdiag : ∀ i j : ℕ, i ≠ j → A i j = 0)
    (hpd : A.PosDefOn s) :
    RadcomMegaC07C08.hmatDiagonal A i =
      RadcomMegaC04C06.hmatSpan A s (SeedC03.QMat.unitRow i) := by
  have hpos : ∀ k ∈ s, 0 < (A.mat.toMatrix k k).re :=
    fun k hk => diag_re_pos hk hpd
  have hne : ∀ k ∈ s, A.mat.toMatrix k k ≠ 0 := by
    intro k hk h0
    have h1 := hpos k hk
    rw [h0] at h1
    simp at h1
  have hrestr : ∀ a b : s, (A.restr s).mat.toMatrix a b =
      A.mat.toMatrix a.val b.val := by
    intro a b
    simp only [SeedC03.HMat.restr, SeedC03.HMat.select, SeedC03.HMat.push]
    rw [SeedC03.QMat.mul_apply,
      finsum_eq_single _ b.val (fun k hk => by
        simp [SeedC03.QMat.adj_apply, SeedC03.QMat.select,
          SeedC03.QMat.of_apply, Ne.symm hk]),
      SeedC03.QMat.mul_apply,
      finsum_eq_single _ a.val (fun k hk => by
        simp [SeedC03.QMat.select, SeedC03.QMat.of_apply, Ne.symm hk])]
    simp [SeedC03.QMat.adj_apply, SeedC03.QMat.select,
      SeedC03.QMat.of_apply]
  set D : SeedC03.QMat s s := SeedC03.QMat.of
    (fun a b => if a = b then (A.mat.toMatrix a.val a.val)⁻¹ else 0)
    ⟨Finset.univ, Finset.univ, fun _ _ _ =>
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩ with hD
  have hDapply : ∀ a b : s, D.toMatrix a b =
      if a = b then (A.mat.toMatrix a.val a.val)⁻¹ else 0 :=
    fun a b => SeedC03.QMat.of_apply _ _ a b
  have hMD : (A.restr s).mat * D = 1 := by
    apply SeedC03.QMat.ext
    intro a b
    rw [SeedC03.QMat.mul_apply_fintype, SeedC03.QMat.one_apply,
      Finset.sum_eq_single a]
    · rw [hrestr, hDapply]
      by_cases hab : a = b
      · subst hab
        simp [mul_inv_cancel₀ (hne a.val a.property)]
      · simp [hab]
    · intro c _ hc
      rw [hrestr, hdiag a.val c.val (fun h => hc (Subtype.ext h.symm))]
      simp
    · simp
  have hDM : D * (A.restr s).mat = 1 := by
    apply SeedC03.QMat.ext
    intro a b
    rw [SeedC03.QMat.mul_apply_fintype, SeedC03.QMat.one_apply,
      Finset.sum_eq_single b]
    · rw [hrestr, hDapply]
      by_cases hab : a = b
      · subst hab
        simp [inv_mul_cancel₀ (hne a.val a.property)]
      · simp [hab]
    · intro c _ hc
      rw [hrestr, hdiag c.val b.val (fun h => hc (Subtype.ext h))]
      simp
    · simp
  have hinv : Ring.inverse (A.restr s).mat = D := by
    have hu := Ring.inverse_unit
      (⟨(A.restr s).mat, D, hMD, hDM⟩ : (SeedC03.QMat s s)ˣ)
    exact hu
  have hstar : star (A.mat.toMatrix i i) = A.mat.toMatrix i i := by
    have h1 := congrArg (fun M : SeedC03.QMat ℕ ℕ => M.toMatrix i i) A.adj_mat
    rwa [SeedC03.QMat.adj_apply] at h1
  have himI : (A.mat.toMatrix i i).imI = 0 := by
    have h1 := congrArg (fun q : Quaternion ℝ => q.imI) hstar
    simp at h1
    linarith
  have himJ : (A.mat.toMatrix i i).imJ = 0 := by
    have h1 := congrArg (fun q : Quaternion ℝ => q.imJ) hstar
    simp at h1
    linarith
  have himK : (A.mat.toMatrix i i).imK = 0 := by
    have h1 := congrArg (fun q : Quaternion ℝ => q.imK) hstar
    simp at h1
    linarith
  have hq : A.mat.toMatrix i i =
      algebraMap ℝ (Quaternion ℝ) (A.mat.toMatrix i i).re := by
    exact Quaternion.ext _ _ rfl himI himJ himK
  have hinvre : ((A.mat.toMatrix i i)⁻¹).re =
      (A.mat.toMatrix i i).re⁻¹ := by
    rw [hq, ← map_inv₀]
    rfl
  show (A.mat.toMatrix i i).re =
    RadcomMegaC04C06.hmatSpan A s (SeedC03.QMat.unitRow i)
  unfold RadcomMegaC04C06.hmatSpan
  rw [hinv]
  dsimp only []
  rw [SeedC03.QMat.tr, finsum_unique, SeedC03.QMat.mul_apply_fintype,
    Finset.sum_eq_single ⟨i, hi⟩]
  · rw [SeedC03.QMat.mul_apply_fintype, Finset.sum_eq_single ⟨i, hi⟩]
    · simp [SeedC03.QMat.adj_apply, SeedC03.QMat.unitRow,
        SeedC03.QMat.single_apply, hDapply, hinvre]
    · intro c _ hc
      have hc' : c.val ≠ i := fun h => hc (Subtype.ext h)
      simp [SeedC03.QMat.adj_apply, SeedC03.QMat.unitRow,
        SeedC03.QMat.single_apply, hc']
    · simp
  · intro c _ hc
    have hc' : c.val ≠ i := fun h => hc (Subtype.ext h)
    simp [SeedC03.QMat.unitRow, SeedC03.QMat.single_apply, hc']
  · simp

theorem lawsFixed {W : SeedC03.Coh} [RadcomMegaC04C06.Coords W]
    {P : SeedC04.GoodSet} [instR : RadcomC06Faithful.RRegular W P]
    {E : SeedEcTower.Curve} {q : RadcomC06Faithful.PacketRF W P E}
    {s : Finset ℕ} {c : ℝ}
    (z07 : RadcomMegaC07C08.Zonal W)
    (hhere : z07.toHere = RadcomMegaC04C06.Zonal.toHere)
    (h : RadcomMegaC04C06.PacketRFLaws q s c) :
    @SpineP677.PacketLawsFixed W z07.toHere P
      (cast (show @RadcomC06Faithful.RRegular W RadcomMegaC04C06.Zonal.toHere P =
        @RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E
      (cast (show @RadcomC06Faithful.PacketRF W RadcomMegaC04C06.Zonal.toHere P instR E =
        @RadcomC06Faithful.PacketRF W z07.toHere P
          (cast (show @RadcomC06Faithful.RRegular W RadcomMegaC04C06.Zonal.toHere P =
            @RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E
        from by cases z07; simp only [] at hhere; subst hhere; rfl) q) z07 s c := by
  letI : RadcomMegaC07C08.Zonal W := z07
  cases z07
  simp only [] at hhere
  subst hhere
  exact
    { toPacketCoreFixed := coreFixed _ rfl h.toPacketRFCore
      fam := fun hv hpd hdiag B w =>
        fanFam07 (fun i hi =>
          span_unitRow_diag hi hdiag (posDefOn04 hpd))
          (h.fam hv (posDefOn04 hpd) hdiag B w)
      pair := fun hv hpd hdiag hi hj hij hz B w g g' ⦃b b'⦄ hb hb' =>
        h.pair hv (posDefOn04 hpd) hdiag hi hj hij hz B w g g' hb hb' }

theorem basicFixed {W : SeedC03.Coh} [RadcomMegaC04C06.Coords W]
    {P : SeedC04.GoodSet} [instR : RadcomC06Faithful.RRegular W P]
    {E : SeedEcTower.Curve} {q : RadcomC06Faithful.PacketRF W P E}
    {s : Finset ℕ} {c : ℝ}
    (z07 : RadcomMegaC07C08.Zonal W)
    (hhere : z07.toHere = RadcomMegaC04C06.Zonal.toHere)
    (h : RadcomMegaC04C06.PacketRFBasic q s c) :
    @SpineP677.PacketBasicFixed W z07.toHere P
      (cast (show @RadcomC06Faithful.RRegular W RadcomMegaC04C06.Zonal.toHere P =
        @RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E
      (cast (show @RadcomC06Faithful.PacketRF W RadcomMegaC04C06.Zonal.toHere P instR E =
        @RadcomC06Faithful.PacketRF W z07.toHere P
          (cast (show @RadcomC06Faithful.RRegular W RadcomMegaC04C06.Zonal.toHere P =
            @RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E
        from by cases z07; simp only [] at hhere; subst hhere; rfl) q) z07 s c := by
  letI : RadcomMegaC07C08.Zonal W := z07
  cases z07
  simp only [] at hhere
  subst hhere
  exact
    { toPacketLawsFixed := lawsFixed _ rfl h.toPacketRFLaws
      reg := fun hv hr B w g ⦃b⦄ hb =>
        h.reg hv (packetRow04 hr) B w g (ratReal04 hb) }

end E132Aux


theorem Conjectures.Bsd.W28PacketrfBasicFixed : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [instR : Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s : Finset ℕ} {c : ℝ} (z07 : Conjectures.Bsd.RadcomMegaC07C08.Zonal W) (hhere : z07.toHere = Conjectures.Bsd.RadcomMegaC04C06.Zonal.toHere), Conjectures.Bsd.RadcomMegaC04C06.PacketRFBasic q s c → @Conjectures.Bsd.SpineP677.PacketBasicFixed W z07.toHere P (cast (show @Conjectures.Bsd.RadcomC06Faithful.RRegular W Conjectures.Bsd.RadcomMegaC04C06.Zonal.toHere P = @Conjectures.Bsd.RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E (cast (show @Conjectures.Bsd.RadcomC06Faithful.PacketRF W Conjectures.Bsd.RadcomMegaC04C06.Zonal.toHere P instR E = @Conjectures.Bsd.RadcomC06Faithful.PacketRF W z07.toHere P (cast (show @Conjectures.Bsd.RadcomC06Faithful.RRegular W Conjectures.Bsd.RadcomMegaC04C06.Zonal.toHere P = @Conjectures.Bsd.RadcomC06Faithful.RRegular W z07.toHere P from by rw [hhere]) instR) E from by cases z07; simp only [] at hhere; subst hhere; rfl) q) z07 s c) := by
  intro W _ P instR E q s c z07 hhere h
  exact E132Aux.basicFixed z07 hhere h
