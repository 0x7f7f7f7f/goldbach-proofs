import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open scoped Quaternion
open Conjectures.Bsd.RadcomC06Faithful
open scoped Quaternion
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open scoped Quaternion
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Eport13Aux


theorem charge_eval_sub_full {C : Sheet} [C.Reg] (t : C.Charge) {A : C.Ob}
    {U : C.Cut} (hu : U ≤ A.full) :
    t.eval (A.sub U).full = t.eval U := by
  have hm := t.map (A.incl U) (le_rfl : (A.incl U).src.full ≤
    (A.incl U).src.full)
  rw [inf_of_le_right (A.incl U).ker_le_full, ob_incl_mono A U, t.zero,
    show (A.incl U).map (A.incl U).src.full = (A.incl U).im from rfl,
    ob_incl_im, inf_of_le_left hu, Ob.src_incl] at hm
  simp at hm
  exact hm.symm

theorem ratReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, RatReal (f i)) : RatReal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      obtain ⟨p, hp⟩ := hf a (Finset.mem_insert_self a s)
      obtain ⟨t, ht⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
      exact ⟨p + t, by push_cast; rw [hp, ht]⟩

theorem charge_pos_of_cut_bot (W : Coh) {A : W.C.Ob} {U : W.C.Cut}
    (hu : U ≤ A.full) (he : Map.PP.cut (F := W.η) U = ⊥) (hne : U ≠ ⊥) :
    0 < W.charge.eval U := by
  have hr : W.r (A.sub U) = 0 := by
    have hm : (W.η.arr (A.incl U)).Mono := by
      rw [Arr.Mono, ← pp_cut_ker, show (A.incl U).ker = ⊥ from ob_incl_mono A U,
        pp_cut_bot]
    have heq : len (W.η.arr (A.incl U)).im =
        len (W.η.arr (A.incl U)).src.full := by
      have h1 := (Length.charge W.G).map (W.η.arr (A.incl U)) le_rfl
      rw [show (W.η.arr (A.incl U)).ker = ⊥ from hm] at h1
      simp [(Length.charge W.G).zero] at h1
      exact h1
    have heq2 : len (Map.PP.cut (F := W.η) U) = W.r (A.sub U) := by
      have eU : U = (A.incl U).im := by
        rw [ob_incl_im, inf_of_le_left hu]
      nth_rewrite 1 [eU]
      rw [pp_cut_im, heq, W.η.src_arr, Ob.src_incl]
      rfl
    rw [he] at heq2
    rw [← heq2]
    exact Cut.len_bot
  have hsub : W.d (A.sub U) = W.charge.eval U :=
    charge_eval_sub_full W.charge hu
  rw [← hsub]
  apply W.tor_pos hr
  intro hbot
  apply hne
  have him : (A.incl U).map (A.sub U).full = (A.incl U).im := rfl
  rw [hbot] at him
  have hmb : (A.incl U).map ⊥ = ⊥ := by
    apply Cut.sg_injective
    ext y
    exact ⟨by rintro ⟨x, rfl, rfl⟩; exact map_zero _,
      by rintro rfl; exact ⟨0, rfl, map_zero _⟩⟩
  rw [hmb, ob_incl_im, inf_of_le_left hu] at him
  exact him.symm

theorem charge_lt_of_cut_eq (W : Coh) {A : W.C.Ob} {U V : W.C.Cut}
    (hUV : U < V) (hV : V ≤ A.full) (he : Map.PP.cut (F := W.η) U = Map.PP.cut (F := W.η) V) :
    W.charge.eval U < W.charge.eval V := by
  have hU : U ≤ A.full := hUV.le.trans hV
  have hne : (A.proj U).map V ≠ ⊥ := by
    intro h0
    apply hUV.not_ge
    intro x hxV
    have hxU : (A.proj U) x ∈ (A.proj U).map V := ⟨x, hxV, rfl⟩
    rw [h0] at hxU
    have hxker : x ∈ (A.proj U).ker := ⟨by rw [ob_proj_src]; exact hV hxV, hxU⟩
    rw [ob_proj_ker, inf_of_le_left hU] at hxker
    exact hxker
  have heq : Map.PP.cut (F := W.η) ((A.proj U).map V) = ⊥ := by
    rw [pp_cut_map, ← he, ← pp_cut_map]
    · have hm : (A.proj U).map U = ⊥ := by
        apply Cut.sg_injective
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (show x ∈ (A.proj U).ker by
            rw [ob_proj_ker, inf_of_le_left hU]; exact hx).2
        · rintro rfl
          exact ⟨0, U.sg.zero_mem, map_zero _⟩
      rw [hm, pp_cut_bot]
    · rw [ob_proj_src]; exact hU
    · rw [ob_proj_src]; exact hV
  have hpos := charge_pos_of_cut_bot W ((A.proj U).map_le_full V) heq hne
  have hm := W.charge.map (U := V) (A.proj U) (by rw [ob_proj_src]; exact hV)
  have hker : (A.proj U).ker = U := by rw [ob_proj_ker, inf_of_le_left hU]
  rw [hker, inf_of_le_right hUV.le] at hm
  linarith

theorem charge_le_of_cut_eq (W : Coh) {A : W.C.Ob} {U V : W.C.Cut}
    (hUV : U ≤ V) (hV : V ≤ A.full) (he : Map.PP.cut (F := W.η) U = Map.PP.cut (F := W.η) V) :
    W.charge.eval U ≤ W.charge.eval V :=
  hUV.eq_or_lt.elim (fun h => h ▸ le_rfl)
    (fun h => (charge_lt_of_cut_eq W h hV he).le)

theorem saturated_le_iff (W : Coh) {A : W.C.Ob} {U V : W.C.Cut}
    (h : W.Saturated A U) (hv : V ≤ A.full) :
    V ≤ U ↔ Map.PP.cut (F := W.η) V ≤ Map.PP.cut (F := W.η) U := by
  constructor
  · exact fun k => pp_cut_mono W.η k
  · intro e
    have hmap : Map.PP.cut (F := W.η) ((A.proj U).map V) = ⊥ := by
      rw [pp_cut_map W.η (A.proj U) (by rw [ob_proj_src]; exact hv), ← le_bot_iff]
      rintro y ⟨x, hx, rfl⟩
      have hk : x ∈ (W.η.arr (A.proj U)).ker := by
        rw [← pp_cut_ker, ob_proj_ker, inf_of_le_left h.le]
        exact e hx
      exact hk.2
    have hbot : (A.proj U).map V = ⊥ :=
      (W.bundle_iff (A.quot U)).mp h.bundle ((A.proj U).map_le_full V) hmap
    intro x hxV
    have hmem : (A.proj U) x ∈ (A.proj U).map V := ⟨x, hxV, rfl⟩
    rw [hbot] at hmem
    have hker : x ∈ (A.proj U).ker := ⟨by rw [ob_proj_src]; exact hv hxV, hmem⟩
    rw [ob_proj_ker, inf_of_le_left h.le] at hker
    exact hker

theorem saturated_comap (W : Coh) {A B : W.C.Ob} {f : W.C.Arr} {V : W.C.Cut}
    (h : W.Saturated B V) (hf : Arr.On f A B) :
    W.Saturated A (f.comap V) := by
  have hle : f.comap V ≤ A.full := hf.src ▸ f.comap_le_full V
  refine ⟨hle, (W.bundle_iff _).mpr ?_⟩
  intro Z hZ heZ
  have hPle : (A.proj (f.comap V)).comap Z ≤ A.full := by
    have hp := (A.proj (f.comap V)).comap_le_full Z
    rw [ob_proj_src] at hp
    exact hp
  have heP : Map.PP.cut (F := W.η) ((A.proj (f.comap V)).comap Z) ≤ Map.PP.cut (F := W.η) (f.comap V) := by
    have hz : Z ≤ (A.proj (f.comap V)).tgt.full := hZ
    change Map.PP.cut (F := W.η) Z = ⊥ at heZ
    rw [pp_cut_comap W.η (A.proj (f.comap V)) hz, heZ]
    have hker : (W.η.arr (A.proj (f.comap V))).ker = Map.PP.cut (F := W.η) (f.comap V) := by
      rw [← pp_cut_ker, ob_proj_ker, inf_of_le_left hle]
    intro x hx
    exact hker ▸ ⟨hx.1, hx.2⟩
  have hmap_le : Map.PP.cut (F := W.η) (f.map ((A.proj (f.comap V)).comap Z)) ≤ Map.PP.cut (F := W.η) V := by
    rw [pp_cut_map W.η f (by rw [hf.src]; exact hPle)]
    rintro y ⟨x, hx, rfl⟩
    have hx' : x ∈ Map.PP.cut (F := W.η) (f.comap V) := heP hx
    rw [pp_cut_comap W.η f (hf.tgt ▸ h.le)] at hx'
    exact hx'.2
  have hsub : f.map ((A.proj (f.comap V)).comap Z) ≤ V :=
    (saturated_le_iff W h (hf.tgt ▸ f.map_le_full _)).mpr hmap_le
  have hsub' : (A.proj (f.comap V)).comap Z ≤ f.comap V :=
    fun x hx => ⟨hf.src ▸ hPle hx, hsub ⟨x, hx, rfl⟩⟩
  apply Cut.sg_injective
  ext z
  constructor
  · intro hz
    have hsurj : z ∈ (A.proj (f.comap V)).im := by
      rw [show (A.proj (f.comap V)).im = (A.quot (f.comap V)).full from
        ob_proj_epi A _]
      exact hZ hz
    obtain ⟨x, hx, rfl⟩ := hsurj
    exact (show x ∈ (A.proj (f.comap V)).ker by
      rw [ob_proj_ker, inf_of_le_left hle]; exact hsub' ⟨hx, hz⟩).2
  · rintro rfl
    exact Z.sg.zero_mem

theorem exists_saturated (W : Coh) {A : W.C.Ob} {U : W.C.Cut}
    (hu : U ≤ A.full) :
    ∃ V, W.Saturated A V ∧ Map.PP.cut (F := W.η) V = Map.PP.cut (F := W.η) U := by
  obtain ⟨T, hT, hTe, hTb⟩ := W.exists_torsion (A.quot U)
  refine ⟨(A.proj U).comap T,
    saturated_comap W ⟨hT, hTb⟩ ⟨ob_proj_src A U, rfl⟩, ?_⟩
  rw [pp_cut_comap W.η (A.proj U) (show T ≤ (A.proj U).tgt.full from hT),
    show Map.PP.cut (F := W.η) T = ⊥ from hTe]
  have hker : (W.η.arr (A.proj U)).ker = Map.PP.cut (F := W.η) U := by
    rw [← pp_cut_ker, ob_proj_ker, inf_of_le_left hu]
  exact hker

theorem sat_spec_of_exists (W : Coh) {A : W.C.Ob} {X : W.G.Cut}
    (hex : ∃ V, W.Saturated A V ∧ Map.PP.cut (F := W.η) V = X) :
    W.Saturated A (W.sat A X) ∧ Map.PP.cut (F := W.η) (W.sat A X) = X :=
  Classical.epsilon_spec hex

theorem charge_le_deg (W : Coh) {A : W.C.Ob} {U : W.C.Cut}
    (hu : U ≤ A.full) :
    W.charge.eval U ≤ W.deg A (Map.PP.cut (F := W.η) U) := by
  obtain ⟨V, hV, hVe⟩ := exists_saturated W hu
  obtain ⟨hs, he⟩ := sat_spec_of_exists W ⟨V, hV, hVe⟩
  have hle : U ≤ W.sat A (Map.PP.cut (F := W.η) U) :=
    (saturated_le_iff W hs hu).mpr he.ge
  exact charge_le_of_cut_eq W hle hs.le he.symm

theorem deg_le_charge_of_saturated (W : Coh) {A : W.C.Ob} {V : W.C.Cut}
    (hV : W.Saturated A V) :
    W.deg A (Map.PP.cut (F := W.η) V) ≤ W.charge.eval V := by
  obtain ⟨hs, he⟩ := sat_spec_of_exists W ⟨V, hV, rfl⟩
  have hle : W.sat A (Map.PP.cut (F := W.η) V) ≤ V :=
    (saturated_le_iff W hV hs.le).mpr he.le
  exact charge_le_of_cut_eq W hle hV.le he


theorem fmeet_le_init {L : Type*} [Lattice L] {ι : Type*} (hi : L)
    (s : Finset ι) (f : ι → L) : fmeet hi s f ≤ hi := by
  classical
  induction s using Finset.induction with
  | empty => simp [fmeet]
  | insert a s ha ih =>
      rw [fmeet, Finset.fold_insert ha]
      exact inf_le_right.trans ih

theorem fmeet_le_of_mem {L : Type*} [Lattice L] {ι : Type*} (hi : L)
    (s : Finset ι) (f : ι → L) {a : ι} (ha : a ∈ s) :
    fmeet hi s f ≤ f a := by
  classical
  induction s using Finset.induction with
  | empty => simp at ha
  | insert b s hb ih =>
      rw [fmeet, Finset.fold_insert hb]
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact inf_le_left
      · exact inf_le_right.trans (ih ha')

theorem le_fmeet {L : Type*} [Lattice L] {ι : Type*} {x hi : L}
    (s : Finset ι) (f : ι → L) (hhi : x ≤ hi) (hf : ∀ a ∈ s, x ≤ f a) :
    x ≤ fmeet hi s f := by
  classical
  induction s using Finset.induction with
  | empty => simpa [fmeet] using hhi
  | insert a s ha ih =>
      rw [fmeet, Finset.fold_insert ha]
      exact le_inf (hf a (Finset.mem_insert_self a s))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

theorem fjoin_le {L : Type*} [Lattice L] {ι : Type*} {lo y : L}
    (s : Finset ι) (f : ι → L) (hlo : lo ≤ y) (hf : ∀ a ∈ s, f a ≤ y) :
    fjoin lo s f ≤ y := by
  classical
  induction s using Finset.induction with
  | empty => simpa [fjoin] using hlo
  | insert a s ha ih =>
      rw [fjoin, Finset.fold_insert ha]
      exact sup_le (hf a (Finset.mem_insert_self a s))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

theorem ker_eq_fmeet {C : Sheet} {E : SeedEcTower.Curve}
    {ι : Type*} (lo hi : C.Cut) (a : ι → ℝ)
    (P : ι → curveDyadic E → ℝ → C.Cut) (I : Finset ι) (n : ℕ)
    {cells : Set (I → curveGrid E (2 ^ n))} (hfin : cells.Finite) :
    PacketGrid.ker lo hi a P I n cells =
      fmeet hi hfin.toFinset (PacketGrid.cell lo a P I n) := by
  by_cases hempty : cells = ∅
  · subst hempty
    unfold PacketGrid.ker
    simp [fmeet]
  · obtain ⟨x0, hx0⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have hex : ∃ m, IsGLB (PacketGrid.cell lo a P I n '' cells) m :=
      ⟨fmeet (PacketGrid.cell lo a P I n x0) hfin.toFinset
          (PacketGrid.cell lo a P I n),
        fun y hy => by
          obtain ⟨x, hx, rfl⟩ := hy
          exact fmeet_le_of_mem _ _ _ (hfin.mem_toFinset.mpr hx),
        fun z hz => le_fmeet _ _
          (hz ⟨x0, hx0, rfl⟩)
          (fun x hx => hz ⟨x, hfin.mem_toFinset.mp hx, rfl⟩)⟩
    have hglb : IsGLB (PacketGrid.cell lo a P I n '' cells)
        (sInf (PacketGrid.cell lo a P I n '' cells)) :=
      Classical.epsilon_spec hex
    unfold PacketGrid.ker
    rw [if_neg hempty]
    apply le_antisymm
    · apply le_fmeet
      · exact inf_le_left
      · intro x hx
        exact inf_le_right.trans
          (hglb.1 ⟨x, hfin.mem_toFinset.mp hx, rfl⟩)
    · apply le_inf (fmeet_le_init hi hfin.toFinset _)
      apply hglb.2
      rintro y ⟨x, hx, rfl⟩
      exact fmeet_le_of_mem hi hfin.toFinset _
        (hfin.mem_toFinset.mpr hx)

theorem reg_inf (W : Coh) {A : W.C.Ob} {X Y : W.G.Cut}
    (hX : W.Reg A X) (hY : W.Reg A Y) : W.Reg A (X ⊓ Y) := by
  obtain ⟨U, hU, hUX⟩ := hX.lift
  obtain ⟨V, hV, hVY⟩ := hY.lift
  refine ⟨⟨hX.bundle, inf_le_left.trans hX.le⟩, U ⊓ V,
    inf_le_left.trans hU, ?_⟩
  show Map.PP.cut (F := W.η) (U ⊓ V) = X ⊓ Y
  rw [pp_cut_inf W.η hU hV]
  show W.η.cut U ⊓ W.η.cut V = X ⊓ Y
  rw [hUX, hVY]

theorem reg_sup (W : Coh) {A : W.C.Ob} {X Y : W.G.Cut}
    (hX : W.Reg A X) (hY : W.Reg A Y) : W.Reg A (X ⊔ Y) := by
  obtain ⟨U, hU, hUX⟩ := hX.lift
  obtain ⟨V, hV, hVY⟩ := hY.lift
  refine ⟨⟨hX.bundle, sup_le hX.le hY.le⟩, U ⊔ V,
    sup_le hU hV, ?_⟩
  show Map.PP.cut (F := W.η) (U ⊔ V) = X ⊔ Y
  rw [pp_cut_sup]
  show W.η.cut U ⊔ W.η.cut V = X ⊔ Y
  rw [hUX, hVY]

theorem reg_bot (W : Coh) {A : W.C.Ob} (hb : W.Bundle A) :
    W.Reg A ⊥ :=
  ⟨⟨hb, bot_le⟩, ⊥, bot_le, pp_cut_bot W.η⟩

theorem reg_full (W : Coh) {A : W.C.Ob} (hb : W.Bundle A) :
    W.Reg A (W.η.ob A).full :=
  ⟨⟨hb, le_rfl⟩, A.full, le_rfl, pp_cut_full W.η A⟩

theorem reg_fmeet (W : Coh) {A : W.C.Ob} {ι : Type*} {hi : W.G.Cut}
    (hhi : W.Reg A hi) (s : Finset ι) (f : ι → W.G.Cut)
    (hf : ∀ a ∈ s, W.Reg A (f a)) : W.Reg A (fmeet hi s f) := by
  classical
  induction s using Finset.induction with
  | empty => simpa [fmeet] using hhi
  | insert a s ha ih =>
      rw [fmeet, Finset.fold_insert ha]
      exact reg_inf W (hf a (Finset.mem_insert_self a s))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

theorem reg_fjoin (W : Coh) {A : W.C.Ob} {ι : Type*} {lo : W.G.Cut}
    (hlo : W.Reg A lo) (s : Finset ι) (f : ι → W.G.Cut)
    (hf : ∀ a ∈ s, W.Reg A (f a)) : W.Reg A (fjoin lo s f) := by
  classical
  induction s using Finset.induction with
  | empty => simpa [fjoin] using hlo
  | insert a s ha ih =>
      rw [fjoin, Finset.fold_insert ha]
      exact reg_sup W (hf a (Finset.mem_insert_self a s))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

theorem fjoin_cut_eq {C D : Sheet} (F : C.Map D) [F.PP] {ι : Type*}
    (s : Finset ι) (f : ι → C.Cut) (f' : ι → D.Cut) (hf : ∀ a ∈ s, f' a = Map.PP.cut (F := F) (f a)) :
    fjoin ⊥ s f' = Map.PP.cut (F := F) (fjoin ⊥ s f) := by
  classical
  induction s using Finset.induction with
  | empty => simp [fjoin, pp_cut_bot]
  | insert a s ha ih =>
      rw [fjoin, Finset.fold_insert ha, fjoin, Finset.fold_insert ha,
        pp_cut_sup, hf a (Finset.mem_insert_self a s)]
      congr 1
      exact ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem fmeet_cut_eq {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    {ι : Type*} {X : C.Ob} {hi : C.Cut} (hhi : hi ≤ X.full)
    (s : Finset ι) (f : ι → C.Cut) (f' : ι → D.Cut)
    (hf : ∀ a ∈ s, f a ≤ X.full) (hfe : ∀ a ∈ s, f' a = Map.PP.cut (F := F) (f a)) :
    fmeet (Map.PP.cut (F := F) hi) s f' = Map.PP.cut (F := F) (fmeet hi s f) := by
  classical
  induction s using Finset.induction with
  | empty => simp [fmeet]
  | insert a s ha ih =>
      rw [fmeet, Finset.fold_insert ha, fmeet, Finset.fold_insert ha]
      show f' a ⊓ fmeet (Map.PP.cut (F := F) hi) s f' =
        Map.PP.cut (F := F) (f a ⊓ fmeet hi s f)
      rw [pp_cut_inf F (hf a (Finset.mem_insert_self a s))
          ((fmeet_le_init hi s f).trans hhi),
        hfe a (Finset.mem_insert_self a s),
        ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
          (fun b hb => hfe b (Finset.mem_insert_of_mem hb))]

theorem ratReal_re_of_mem {x : ℍ} (hx : x ∈ SeedC04.qRat) :
    RadcomMegaC07C08.RatReal x.re := by
  obtain ⟨q, hq⟩ := hx
  refine ⟨q, ?_⟩
  rw [← hq]
  simp

theorem ratReal_span {s : Finset ℕ} {A : SeedC03.HMat ℕ} {v : SeedC03.QRow ℕ}
    (hA : (SeedC04.WallDom.rat s).Valid A) (hv : SeedC04.PacketRow s v) :
    RadcomMegaC07C08.RatReal (RadcomMegaC07C08.hmatSpan A s v) := by
  obtain ⟨hOn, hEnt⟩ := hA
  have hAent : ∀ a b, A.mat.toMatrix a b ∈ SeedC04.qRat :=
    fun a b => hEnt a b
  have hvEnt : ∀ a b, v.toMatrix a b ∈ SeedC04.qRat := by
    cases hv with
    | axis hi =>
        rename_i i
        intro a b
        by_cases hb : b = i <;>
          simp [SeedC03.QMat.unitRow, SeedC03.QMat.single, hb]
    | pair hi hj hij hz =>
        rename_i i j z
        intro a b
        by_cases hb1 : b = i <;> by_cases hb2 : b = j <;>
          simp [SeedC03.QMat.unitRow, SeedC03.QMat.single, hb1, hb2, hij,
            Ne.symm hij]
  have hvSupp : ∃ t : Finset ℕ, ∀ k ∉ t, v.toMatrix () k = 0 := by
    cases hv with
    | axis hi =>
        rename_i i
        refine ⟨{i}, fun k hk => ?_⟩
        simp [SeedC03.QMat.unitRow, SeedC03.QMat.single,
          Finset.mem_singleton.not.mp hk]
    | pair hi hj hij hz =>
        rename_i i j z
        refine ⟨{i, j}, fun k hk => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [SeedC03.QMat.unitRow, SeedC03.QMat.single, hk.1, hk.2]
  obtain ⟨t, ht⟩ := hvSupp
  unfold RadcomMegaC07C08.hmatSpan SeedEcTower.HMat.quad SeedEcTower.QMat.tr
  rw [finsum_eq_sum_of_fintype]
  simp only [Finset.univ_unique, Finset.sum_singleton,
    SeedEcTower.QMat.mul_apply, SeedEcTower.QMat.adj_apply, star_star]
  apply ratReal_re_of_mem
  show (∑ᶠ k, (∑ᶠ l, v.toMatrix () l * A.mat.toMatrix l k) *
      star (v.toMatrix () k)) ∈ SeedC04.qRat
  have hsupp : Function.support (fun k =>
      (∑ᶠ l, v.toMatrix () l * A.mat.toMatrix l k) *
        star (v.toMatrix () k)) ⊆ ↑t := by
    intro k hk
    by_contra hkt
    exact hk (by simp [ht k (by simpa using hkt)])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  apply sum_mem
  intro k _
  apply mul_mem _ (SeedC04.qRat.star_mem' (hvEnt () k))
  have hsupp2 : Function.support (fun l =>
      v.toMatrix () l * A.mat.toMatrix l k) ⊆ ↑t := by
    intro l hl
    by_contra hlt
    exact hl (by simp [ht l (by simpa using hlt)])
  rw [finsum_eq_sum_of_support_subset _ hsupp2]
  apply sum_mem
  intro l _
  exact mul_mem (hvEnt () l) (hAent l k)
end Eport13Aux

theorem Conjectures.Bsd.W28GridTransport : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [Conjectures.Bsd.RadcomC06Faithful.RRegular V P] {E : Conjectures.Bsd.SeedEcTower.Curve} {ys : Finset ℕ} {c : ℝ} (f : W.Strong V) (q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF V P E), Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic q ys c → (∀ A, Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.rf q' A = f.c.table (Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.rf q A)) → (∀ A B w x g b, q'.cut A B w x g b = f.g.cut (q.cut A B w x g b)) → ∀ g : Conjectures.Bsd.RadcomMegaC07C08.GridTest E, g.Valid ys → g.cells.Finite → Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.gridPrice q' ys g ≤ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.gridPrice q ys g) := by
  intro W V _ _ P _ _ E ys c f q q' hbasic hrf hqcut g hg hfin
  have hmul_ob : ∀ {C D : Sheet} [C.Tensor] [D.Tensor] [C.Ab] [D.Ab] [C.Tag]
      [D.Tag] (F : C.Map D) [F.Total] [F.PP] [F.Sym] [F.Strict] (X Y : C.Ob),
      F.ob (X * Y) = F.ob X * F.ob Y := by
    intro C D _ _ _ _ _ _ F _ _ _ _ X Y
    have h1 := (inferInstance : F.Sym).toSplits.split_on X Y
    have hsid : (inferInstance : F.Sym).toSplits.split X Y =
        (F.ob X * F.ob Y).id :=
      Map.StrictMul.split_id (F := F) X Y (Map.Total.all X) (Map.Total.all Y)
    rw [hsid] at h1
    have hsrc := h1.src
    rw [Ob.src_id] at hsrc
    exact hsrc.symm
  have hsub_ob : ∀ {C D : Sheet} [C.Tensor] [D.Tensor] [C.Ab] [D.Ab] [C.Tag]
      [D.Tag] (F : C.Map D) [F.Total] [F.PP] [F.Sym] [F.Strict] (X : C.Ob)
      (U : C.Cut), U ≤ X.full → F.ob (X.sub U) = (F.ob X).sub (F.cut U) := by
    intro C D _ _ _ _ _ _ F _ _ _ _ X U hU
    have hincl := Map.StrictSub.incl (F := F) X U (Map.Total.all X)
      (Map.Total.all (X.sub U)) hU
    have h1 := congrArg Arr.src hincl
    rwa [F.src_arr, Ob.src_incl, Ob.src_incl] at h1
  have hcharge_cut : ∀ {A : W.C.Ob} {U : W.C.Cut}, U ≤ A.full →
      V.charge.eval (f.c.cut U) = W.charge.eval U := by
    intro A U hU
    have hsub_charge : ∀ {C : Sheet} [C.Reg] (t : C.Charge) {A : C.Ob}
        {U : C.Cut}, U ≤ A.full → t.eval U = t.eval (A.sub U).full := by
      intro C _ t A U hU
      have hm := t.map (A.incl U) (le_rfl : (A.incl U).src.full ≤
        (A.incl U).src.full)
      rw [inf_of_le_right (A.incl U).ker_le_full, ob_incl_mono A U, t.zero,
        show (A.incl U).map (A.incl U).src.full = (A.incl U).im from rfl,
        ob_incl_im, inf_of_le_left hU] at hm
      simp at hm
      rw [Ob.src_incl] at hm
      exact hm
    have hbound : f.c.cut U ≤ (f.c.ob A).full :=
      (pp_cut_mono f.c hU).trans_eq (pp_cut_full f.c A)
    calc V.charge.eval (f.c.cut U)
        = V.charge.eval ((f.c.ob A).sub (f.c.cut U)).full :=
          hsub_charge V.charge hbound
      _ = V.d (f.c.ob (A.sub U)) := by
          rw [← hsub_ob f.c A U hU]
          rfl
      _ = W.charge.eval U := by
          rw [f.toMap.d]
          exact (hsub_charge W.charge hU).symm
  have hηcut : ∀ {A : W.C.Ob} {U : W.C.Cut}, U ≤ A.full →
      Map.PP.cut (F := V.η) (f.c.cut U) = f.g.cut (Map.PP.cut (F := W.η) U) := by
    intro A U hU
    have e1 : f.c.cut U = (f.c.arr (A.incl U)).im := by
      rw [← pp_cut_im, ob_incl_im, inf_of_le_left hU]
      exact rfl
    have h1 : Map.PP.cut (F := V.η) (f.c.cut U) =
        (V.η.arr (f.c.arr (A.incl U))).im := by
      rw [e1, pp_cut_im]
    have e2 : Map.PP.cut (F := W.η) U = (W.η.arr (A.incl U)).im := by
      rw [← pp_cut_im, ob_incl_im, inf_of_le_left hU]
    have h2 : f.g.cut (Map.PP.cut (F := W.η) U) =
        (f.g.arr (W.η.arr (A.incl U))).im := by
      rw [e2]
      show Map.PP.cut (F := f.g) ((W.η.arr (A.incl U)).im) = _
      rw [pp_cut_im]
    exact h1.trans (by rw [f.toMap.eta_arr]; exact h2.symm)
  have hS : ∀ A B w, PacketRFExt.S q' A B w =
      f.c.ob (PacketRFExt.S q A B w) := by
    intro A B w
    show Table.S (PacketRFExt.rf q' A) B w =
      f.c.ob (Table.S (PacketRFExt.rf q A) B w)
    rw [hrf]
    rfl
  have hgS : PacketRFExt.gS q' g.A g.B g.B.mass =
      f.g.ob (PacketRFExt.gS q g.A g.B g.B.mass) := by
    show V.η.ob (PacketRFExt.S q' g.A g.B g.B.mass) =
      f.g.ob (W.η.ob (PacketRFExt.S q g.A g.B g.B.mass))
    rw [hS, f.toMap.eta_ob]
  have hhi : (PacketRFExt.gS q' g.A g.B g.B.mass).full =
      f.g.cut (PacketRFExt.gS q g.A g.B g.B.mass).full := by
    rw [hgS]
    exact (pp_cut_full f.g _).symm
  have hsingle_le : ∀ i ∈ g.I, ∀ t : curveDyadic E,
      q.cut g.A g.B g.B.mass (g.v i) t (PacketGrid.depth (g.a ys i) g.n) ≤
        (PacketRFExt.gS q g.A g.B g.B.mass).full :=
    fun i hi t => hbasic.le hg.valid (hg.row i hi) g.B g.B.mass t _
  have hcell_le : ∀ x : g.I → curveGrid E (2 ^ g.n),
      PacketGrid.cell ⊥ (g.a ys) (fun i => q.cut g.A g.B g.B.mass (g.v i))
          g.I g.n x ≤ (PacketRFExt.gS q g.A g.B g.B.mass).full := by
    intro x
    unfold PacketGrid.cell cellKer
    apply Eport13Aux.fjoin_le
    · exact bot_le
    · intro i _
      show PacketGrid.single (g.a ys i)
          (q.cut g.A g.B g.B.mass (g.v i)) g.n (x i) ≤ _
      unfold PacketGrid.single
      exact hsingle_le i i.2 _
  have hcell_eq : ∀ x : g.I → curveGrid E (2 ^ g.n),
      PacketGrid.cell ⊥ (g.a ys) (fun i => q'.cut g.A g.B g.B.mass (g.v i))
          g.I g.n x =
        f.g.cut (PacketGrid.cell ⊥ (g.a ys)
          (fun i => q.cut g.A g.B g.B.mass (g.v i)) g.I g.n x) := by
    intro x
    unfold PacketGrid.cell cellKer
    show fjoin ⊥ g.I.attach _ = Map.PP.cut (F := f.g) (fjoin ⊥ g.I.attach _)
    apply Eport13Aux.fjoin_cut_eq
    intro i _
    show PacketGrid.single (g.a ys i)
        (q'.cut g.A g.B g.B.mass (g.v i)) g.n (x i) =
      f.g.cut (PacketGrid.single (g.a ys i)
        (q.cut g.A g.B g.B.mass (g.v i)) g.n (x i))
    unfold PacketGrid.single
    exact hqcut g.A g.B g.B.mass (g.v i) _ _
  have hker : PacketRFExt.gridCut q ys g =
      fmeet (PacketRFExt.gS q g.A g.B g.B.mass).full hfin.toFinset
        (PacketGrid.cell ⊥ (g.a ys)
          (fun i => q.cut g.A g.B g.B.mass (g.v i)) g.I g.n) :=
    Eport13Aux.ker_eq_fmeet _ _ _ _ _ _ hfin
  have hker' : PacketRFExt.gridCut q' ys g =
      fmeet (PacketRFExt.gS q' g.A g.B g.B.mass).full hfin.toFinset
        (PacketGrid.cell ⊥ (g.a ys)
          (fun i => q'.cut g.A g.B g.B.mass (g.v i)) g.I g.n) :=
    Eport13Aux.ker_eq_fmeet _ _ _ _ _ _ hfin
  have hfmeet_eq : ∀ s : Finset (g.I → curveGrid E (2 ^ g.n)),
      fmeet (PacketRFExt.gS q' g.A g.B g.B.mass).full s
          (PacketGrid.cell ⊥ (g.a ys)
            (fun i => q'.cut g.A g.B g.B.mass (g.v i)) g.I g.n) =
        f.g.cut (fmeet (PacketRFExt.gS q g.A g.B g.B.mass).full s
          (PacketGrid.cell ⊥ (g.a ys)
            (fun i => q.cut g.A g.B g.B.mass (g.v i)) g.I g.n)) := by
    intro s
    rw [hhi]
    show fmeet (Map.PP.cut (F := f.g) _) s _ =
      Map.PP.cut (F := f.g) (fmeet _ s _)
    apply Eport13Aux.fmeet_cut_eq f.g le_rfl s _ _
    · intro x _
      exact hcell_le x
    · intro x _
      exact hcell_eq x
  have hgridCut : PacketRFExt.gridCut q' ys g =
      f.g.cut (PacketRFExt.gridCut q ys g) := by
    rw [hker', hker, hfmeet_eq]
  have hbundle : W.Bundle (PacketRFExt.S q g.A g.B g.B.mass) := by
    have hisrf : (PacketRFExt.rf q g.A).IsRF P :=
      ((rack W P).range _).mp ⟨q.X g.A, rfl⟩
    exact hisrf.bundle_S g.B g.B.mass
  have hspan_rat : ∀ i ∈ g.I, RatReal (g.a ys i) := by
    intro i hi
    exact Eport13Aux.ratReal_span hg.valid (hg.row i hi)
  have hdepth_rat : ∀ i ∈ g.I, RatReal (PacketGrid.depth (g.a ys i) g.n) := by
    intro i hi
    obtain ⟨t, ht⟩ := hspan_rat i hi
    refine ⟨t / (2 ^ g.n) ^ 2, ?_⟩
    unfold PacketGrid.depth
    rw [← ht]
    push_cast
    ring
  have hreg_single : ∀ i ∈ g.I, ∀ t : curveDyadic E,
      W.Reg (PacketRFExt.S q g.A g.B g.B.mass)
        (q.cut g.A g.B g.B.mass (g.v i) t
          (PacketGrid.depth (g.a ys i) g.n)) := by
    intro i hi t
    exact hbasic.reg hg.valid (hg.row i hi) g.B g.B.mass t (hdepth_rat i hi)
  have hreg_cell : ∀ x : g.I → curveGrid E (2 ^ g.n),
      W.Reg (PacketRFExt.S q g.A g.B g.B.mass)
        (PacketGrid.cell ⊥ (g.a ys)
          (fun i => q.cut g.A g.B g.B.mass (g.v i)) g.I g.n x) := by
    intro x
    unfold PacketGrid.cell cellKer
    apply Eport13Aux.reg_fjoin W (Eport13Aux.reg_bot W hbundle)
    intro i _
    show W.Reg (PacketRFExt.S q g.A g.B g.B.mass)
      (PacketGrid.single (g.a ys i)
        (q.cut g.A g.B g.B.mass (g.v i)) g.n (x i))
    unfold PacketGrid.single
    exact hreg_single i i.2 _
  have hreg_grid : W.Reg (PacketRFExt.S q g.A g.B g.B.mass)
      (PacketRFExt.gridCut q ys g) := by
    rw [hker]
    apply Eport13Aux.reg_fmeet W _ _ _
      (fun x _ => hreg_cell x)
    show W.Reg (PacketRFExt.S q g.A g.B g.B.mass)
      (PacketRFExt.gS q g.A g.B g.B.mass).full
    exact Eport13Aux.reg_full W hbundle
  obtain ⟨U0, hU0, hU0e⟩ := hreg_grid.lift
  have hU0e' : Map.PP.cut (F := W.η) U0 =
      PacketRFExt.gridCut q ys g := hU0e
  obtain ⟨Vsat, hVsat, hVsate⟩ := Eport13Aux.exists_saturated W hU0
  have hdeg_le_charge : W.deg (PacketRFExt.S q g.A g.B g.B.mass)
        (PacketRFExt.gridCut q ys g) ≤ W.charge.eval Vsat := by
    have h1 := Eport13Aux.deg_le_charge_of_saturated W hVsat
    rw [hVsate, hU0e'] at h1
    exact h1
  have hcut_bound : f.c.cut Vsat ≤
      (PacketRFExt.S q' g.A g.B g.B.mass).full := by
    rw [hS]
    exact (pp_cut_mono f.c hVsat.le).trans_eq (pp_cut_full f.c _)
  have hcharge_le_deg : V.charge.eval (f.c.cut Vsat) ≤
      V.deg (PacketRFExt.S q' g.A g.B g.B.mass)
        (PacketRFExt.gridCut q' ys g) := by
    have h1 := Eport13Aux.charge_le_deg V hcut_bound
    have h2 : Map.PP.cut (F := V.η) (f.c.cut Vsat) = PacketRFExt.gridCut q' ys g := by
      rw [hηcut hVsat.le, hVsate, hU0e', hgridCut]
    rw [h2] at h1
    exact h1
  have hdeg_le : W.deg (PacketRFExt.S q g.A g.B g.B.mass)
        (PacketRFExt.gridCut q ys g) ≤
      V.deg (PacketRFExt.S q' g.A g.B g.B.mass)
        (PacketRFExt.gridCut q' ys g) :=
    hdeg_le_charge.trans (by
      rw [← hcharge_cut hVsat.le]
      exact hcharge_le_deg)
  have hd_eq : V.d (PacketRFExt.S q' g.A g.B g.B.mass) =
      W.d (PacketRFExt.S q g.A g.B g.B.mass) := by
    rw [hS, f.toMap.d]
  show PacketRFExt.gridPrice q' ys g ≤ PacketRFExt.gridPrice q ys g
  unfold PacketRFExt.gridPrice CohExt.qdeg
  linarith
