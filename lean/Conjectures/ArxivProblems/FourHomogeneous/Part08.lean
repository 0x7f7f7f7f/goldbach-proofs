import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part03
import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part05
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part07

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- BorderPairOrder -/
section
namespace Chroma
open Finset

theorem Border.Couple.reindex {p : Border 3} {i : Fin 3} {x c y : Hue}
    (σ : Equiv.Perm (Fin 3)) (h : p.Couple (σ i) x c y) :
    (p.reindex σ).Couple i x c y := by
  refine ⟨h.1, h.2.1, fun j hj => h.2.2.1 (σ j) (σ.injective.ne hj), ?_⟩
  have he : (univ.erase i).image (fun j => (p.reindex σ j).1) =
      (univ.erase (σ i)).image (fun j => (p j).1) := by
    ext z
    simp only [mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨j, hj, hz⟩
      exact ⟨σ j, σ.injective.ne hj, hz⟩
    · rintro ⟨j, hj, hz⟩
      exact ⟨σ.symm j, fun e => hj (σ.symm_apply_eq.mp e), by simpa [Border.reindex] using hz⟩
  rw [he]
  exact h.2.2.2

namespace Frame
variable {V : Type} {G : Frame V} {a : Fin 3 → V}

theorem Trial.reindex {i : Fin 3} {x c y : Hue} (σ : Equiv.Perm (Fin 3))
    (h : G.Trial a (σ i) x c y) : G.Trial (a ∘ σ) i x c y := by
  obtain ⟨p, ho, hp⟩ := h
  exact ⟨p.reindex σ, ho.reindex σ, hp.reindex σ⟩

theorem PairChoice.reindex (h : G.PairChoice a) (σ : Equiv.Perm (Fin 3)) :
    G.PairChoice (a ∘ σ) := by
  intro i
  rcases h (σ i) with ⟨r, s, t⟩ | ⟨r, s, t, u⟩
  · exact .inl ⟨r.reindex σ, s.reindex σ, t.reindex σ⟩
  · exact .inr ⟨r.reindex σ, s.reindex σ, t.reindex σ, u.reindex σ⟩

end Frame
end Chroma
end

/- BorderPairMask -/
section
/-! A mask records the border words that can realize a prescribed trial.
The seven trial masks for any kept port are independent of the offered list. -/
namespace Chroma
open Finset

namespace Border

private def pairAccept (i : Fin 3) (r : Hue) : ℕ :=
  reject (plane (2*i.val) r.val ||| plane (2*i.val+1) r.val)

private theorem pairAccept_iff {w : ℕ} (hw : w < 4096) (i : Fin 3) (r : Hue) :
    (pairAccept i r).testBit w = true ↔ (read w).Accepts i r := by
  rw [pairAccept, reject_iff hw, Nat.testBit_or, Bool.or_eq_true, not_or,
    plane_hue_iff (by omega) hw, plane_hue_iff (by omega) hw]
  exact ⟨fun h => ⟨Ne.symm h.1, Ne.symm h.2⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

private def pairTwo (j k : Fin 3) (x : Hue) : ℕ :=
  let eq := same (2*j.val) (2*k.val)
  let a := plane (2*j.val) x.val
  let b := plane (2*k.val) x.val
  (eq &&& reject a) ||| (reject eq &&& (a ||| b))

private theorem pairTwo_sound {w : ℕ} (hw : w < 4096) (j k : Fin 3) (x : Hue)
    (h : (pairTwo j k x).testBit w = true) :
    ({x, (read w j).1, (read w k).1} : Finset Hue).card = 2 := by
  have hj : 2 * j.val < 6 := by omega
  have hk : 2 * k.val < 6 := by omega
  simp only [pairTwo, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
    reject_iff hw, same_iff hj hk hw, plane_hue_iff hj hw, plane_hue_iff hk hw] at h
  dsimp only [read]
  rcases h with ⟨he, hn⟩ | ⟨hn, he|he⟩
  · rw [← he, insert_eq_of_mem (mem_singleton_self _)]
    exact card_pair (Ne.symm hn)
  · rw [← he, insert_idem]
    exact card_pair hn
  · rw [← he, insert_comm, insert_eq_of_mem (mem_singleton_self _)]
    exact card_pair hn

private def pairPattern (i j k : Fin 3) (x c y : Hue) (e : Equiv.Perm Hue) : ℕ :=
  plane (2*i.val) (e c).val &&& pairAccept i (e y) &&& pairAccept j (e 0) &&&
    pairAccept k (e 0) &&& pairTwo j k (e x)

private theorem pairPattern_sound {w : ℕ} (hw : w < 4096) {i j k : Fin 3}
    (he : univ.erase i = {j, k}) {x c y : Hue} {e : Equiv.Perm Hue}
    (h : (pairPattern i j k x c y e).testBit w = true) :
    ((read w).permute e.symm).Couple i x c y := by
  have hj : 2 * i.val < 6 := by omega
  simp only [pairPattern, Nat.testBit_and, Bool.and_eq_true, plane_hue_iff hj hw,
    pairAccept_iff hw, and_assoc] at h
  obtain ⟨hc, hi, ha, hb, ht⟩ := h
  have acc (u : Fin 3) (t : Hue) (hu : (read w).Accepts u (e t)) :
      ((read w).permute e.symm).Accepts u t := by
    simpa only [Equiv.symm_apply_apply] using ((read w).accepts_permute_iff e.symm u (e t)).mpr hu
  refine ⟨(congrArg e.symm hc).trans (e.symm_apply_apply c), acc i y hi, ?_, ?_⟩
  · intro u hu
    have hm : u ∈ univ.erase i := mem_erase.mpr ⟨hu, mem_univ _⟩
    rw [he, mem_insert, mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact acc u 0 ha
    · exact acc u 0 hb
  · have hm := card_image_of_injective ({e x, (read w j).1, (read w k).1} : Finset Hue)
      e.symm.injective
    rw [image_insert, image_insert, image_singleton, Equiv.symm_apply_apply] at hm
    rw [he, image_insert, image_singleton]
    exact hm.trans (pairTwo_sound hw j k _ ht)

private def pairPerms (f : Equiv.Perm Hue → ℕ) : ℕ :=
  f (Equiv.refl Hue) ||| f (Equiv.swap 0 1) ||| f (Equiv.swap 0 2) ||| f (Equiv.swap 1 2) |||
    f ((Equiv.swap 0 1).trans (Equiv.swap 1 2)) |||
    f ((Equiv.swap 1 2).trans (Equiv.swap 0 1))

private theorem pairPerms_sound {f : Equiv.Perm Hue → ℕ} {w : ℕ}
    (h : (pairPerms f).testBit w = true) :
    ∃ e : Equiv.Perm Hue, e.symm topHue = topHue ∧ (f e).testBit w = true := by
  simp only [pairPerms, Nat.testBit_or, Bool.or_eq_true, or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact ⟨Equiv.refl Hue, rfl, h⟩
  · exact ⟨Equiv.swap 0 1, rfl, h⟩
  · exact ⟨Equiv.swap 0 2, rfl, h⟩
  · exact ⟨Equiv.swap 1 2, rfl, h⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), rfl, h⟩
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), rfl, h⟩

private theorem pairWord_mod (w : ℕ) : read (w % 4096) = read w := by
  have hd (j : ℕ) (hj : j < 6) : pickHue (w % 4096) j = pickHue w j := by
    have h := Board.pair_low (w % 4096) 6 (w / 4096) hj
    change bitPair (w % 4096 + 4096 * (w / 4096)) j = _ at h
    rw [Nat.mod_add_div] at h
    exact Fin.ext h.symm
  funext i
  rw [read, read, hd _ (by omega), hd _ (by omega)]

private def pairWords (qs : List ℕ) : ℕ := Board.omitBits (qs.map (· % 4096))

private def pairHit (m : ℕ) (i j k : Fin 3) (x c y : Hue) : Bool :=
  (m &&& pairPerms (pairPattern i j k x c y)) != 0

private def pairRow (m : ℕ) (i j k : Fin 3) : Bool :=
  let f := pairHit m i j k
  (f 1 0 1 && f 1 0 3 && f 3 0 1) || (f 1 1 0 && f 1 1 3 && f 3 1 0 && f 3 1 3)

def pairCheck (qs : List ℕ) : Bool :=
  let m := pairWords qs
  pairRow m 0 1 2 && pairRow m 1 2 0 && pairRow m 2 0 1

private theorem pairBit {m : ℕ} (h : m ≠ 0) : ∃ w, m.testBit w = true := by
  by_contra! hn
  exact h (Nat.eq_of_testBit_eq (fun i => by simpa using hn i))

end Border

namespace Frame
open Border
variable {V : Type} {G : Frame V} {a : Fin 3 → V} {qs : List ℕ}

private theorem pairHit_sound (ho : ∀ w ∈ qs, G.Offers a (read w)) {i j k : Fin 3}
    (he : univ.erase i = {j, k}) {x c y : Hue}
    (h : pairHit (pairWords qs) i j k x c y = true) : G.Trial a i x c y := by
  rw [pairHit, bne_iff_ne] at h
  obtain ⟨w, hw⟩ := pairBit h
  rw [Nat.testBit_and, Bool.and_eq_true] at hw
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (Board.omitBits_sound _ hw.1)
  obtain ⟨e, ht, hp⟩ := pairPerms_sound hw.2
  have ha : G.Offers a (read (u % 4096)) := by rw [pairWord_mod]; exact ho u hu
  exact ⟨_, ha.permute e.symm ht, pairPattern_sound (Nat.mod_lt u (by decide)) he hp⟩

private theorem pairRow_sound (ho : ∀ w ∈ qs, G.Offers a (read w)) {i j k : Fin 3}
    (he : univ.erase i = {j, k}) (h : pairRow (pairWords qs) i j k = true) :
    (G.Trial a i 1 0 1 ∧ G.Trial a i 1 0 3 ∧ G.Trial a i 3 0 1) ∨
    (G.Trial a i 1 1 0 ∧ G.Trial a i 1 1 3 ∧ G.Trial a i 3 1 0 ∧ G.Trial a i 3 1 3) := by
  simp only [pairRow, Bool.or_eq_true, Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨r, s, t⟩ | ⟨r, s, t, u⟩
  · exact .inl ⟨pairHit_sound ho he r, pairHit_sound ho he s, pairHit_sound ho he t⟩
  · exact .inr ⟨pairHit_sound ho he r, pairHit_sound ho he s, pairHit_sound ho he t,
      pairHit_sound ho he u⟩

theorem pairCheck_sound (ho : ∀ w ∈ qs, G.Offers a (Border.read w))
    (h : Border.pairCheck qs = true) : G.PairChoice a := by
  simp only [pairCheck, Bool.and_eq_true] at h
  intro i
  fin_cases i
  · exact pairRow_sound ho (by decide) h.1.1
  · exact pairRow_sound ho (by decide) h.1.2
  · exact pairRow_sound ho (by decide) h.2

end Frame
end Chroma
end

/- SlotProof -/
section
namespace Chroma
open Finset
variable {V : Type} {G H : Frame V} {a : Fin 3 → V}

theorem Frame.Replaces.of_lift (hp : H.Replaces a)
    (hl : ∀ p, H.Offers a p → G.Offers a p) : G.Replaces a := by
  have trans {Q} (h : H.Covers a Q) : G.Covers a Q := by
    intro p hg hq
    obtain ⟨q,hq,hf⟩ := h p hg hq
    exact ⟨q,hl q hq,hf⟩
  have step {i x c y} (h : H.Trial a i x c y) : G.Trial a i x c y := by
    obtain ⟨p,hp,he⟩ := h
    exact ⟨p,hl p hp,he⟩
  refine ⟨hp.1.imp trans trans,?_⟩
  intro i
  rcases hp.2 i with h|h
  · exact .inl ⟨step h.1,step h.2.1,step h.2.2⟩
  · exact .inr ⟨step h.1,step h.2.1,step h.2.2.1,step h.2.2.2⟩

theorem Frame.Replaces.reindex (hp : G.Replaces a) (σ : Equiv.Perm (Fin 3)) :
    G.Replaces (a ∘ σ) :=
  ⟨hp.1.imp (fun h => h.point_reindex σ) (fun h => h.face_reindex σ),
    hp.2.reindex σ⟩

namespace Slots

variable [DecidableEq V] {s : Table} {f : ℕ → V} {t : Fin 3 → V}
  {g : Grid} {r : Row}

theorem Grid.slot (h : G.Models s f) (fw : WellFormed s)
    (hv : g.Valid s) (hs : G.Selected t) (ht : G.Tight t) :
    ∃ r ∈ g.cases, ∃ σ : Equiv.Perm (Fin 3), t = (f ∘ r.idx) ∘ σ := by
  have chosen (i : Fin 3) : ∃ k ∈ g.holes, f k = t i := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.nb (t i)).card by rw [hs.degree]; decide)
    have he := G.src hy
    rw [h.verts] at he
    obtain ⟨k,hk,he⟩ := mem_image.mp he
    have hl := mem_range.mp hk
    refine ⟨k,(hv.1 k hl).mp ?_,he⟩
    rw [← h.copy.card hl fw,← h.nb k hl,he,hs.degree]
  choose b hb eq using chosen
  have bi : Function.Injective b := fun i j e =>
    hs.inj ((eq i).symm.trans ((congrArg f e).trans (eq j)))
  obtain ⟨r,σ,rfl,hi,hj⟩ := sort_three bi
  have he : t = (f ∘ r.idx) ∘ σ := funext fun i => (eq i).symm
  have hr : ∀ i, r.idx i ∈ g.holes := by
    intro i
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hb (σ.symm i)
  refine ⟨r,Grid.mem.mpr ⟨hr 0,hr 1,hr 2,hi,hj,?_⟩,σ,he⟩
  intro u hu
  have inrange {i : ℕ} (e : i ∈ g.holes) : i ∈ range s.length := mem_range.mpr (hv.2.1 _ e)
  have spare {i : ℕ} (e : i ∈ g.holes) (hno : r.has i ≠ true) : G.Spare t (f i) := by
    have hb := hv.2.1 i e
    refine ⟨?_,?_⟩
    · rw [h.nb i hb,h.copy.card hb fw]
      exact (hv.1 i hb).mpr e
    intro j ea
    have hh := h.inj (inrange e) (inrange (hr (σ j))) (ea.trans (eq j).symm)
    apply hno
    rw [hh]
    generalize σ j = k
    fin_cases k <;> simp [Row.has,Row.idx]
  obtain ⟨ha,hb,hc,hne,hab,hbc⟩ := hv.2.2 u hu
  rw [Row.hits,Bool.or_eq_true,Bool.or_eq_true]
  by_contra hn
  have a := spare ha (fun e => hn (.inl (.inl e)))
  have b := spare hb (fun e => hn (.inl (.inr e)))
  have c := spare hc (fun e => hn (.inr e))
  exact hne (h.inj (inrange ha) (inrange hc)
    (ht _ _ _ a b c (by rw [h.nb u.i (hv.2.1 _ ha)];exact mem_image_of_mem f hab)
      (by rw [h.nb u.j (hv.2.1 _ hb)];exact mem_image_of_mem f hbc)))

structure Packet where
  face : Bool
  draws : List (ℕ × ℕ)

def Packet.valid (z : Packet) (s : Table) (r : Row) : Bool :=
  let ws := z.draws.map Prod.snd
  z.draws.all (fun cw => checkOffer s r.idx cw.1 cw.2) &&
    Border.markCheck z.face ws && Border.pairCheck ws

theorem Packet.sound {z : Packet} (h : G.Models s f) (fw : WellFormed s)
    (hv : g.Valid s) (hr : r ∈ g.cases) (ok : z.valid s r = true) :
    G.Replaces (f ∘ r.idx) := by
  simp only [valid,Bool.and_eq_true] at ok
  obtain ⟨hb,hi⟩ := Grid.bounds hv hr
  have ho : ∀ w ∈ z.draws.map Prod.snd, G.Offers (f ∘ r.idx) (Border.read w) := by
    intro w hw
    obtain ⟨cw,hcw,rfl⟩ := List.mem_map.mp hw
    exact h.offer_all fw hb hi ok.1.1 cw hcw
  refine ⟨?_,Frame.pairCheck_sound ho ok.2⟩
  have cv := Frame.covers_markCheck ho ok.1.2
  split at cv
  · exact .inr cv
  · exact .inl cv

end Slots
end Chroma
end

/- SlotBoth -/
section
namespace Chroma.Slots

def both (s : Table) : List Row → List Packet → Bool
  | [], [] => true
  | r :: rs, z :: zs =>
    z.valid s r && Border.linkCheck (z.draws.map Prod.snd) && both s rs zs
  | _, _ => false

theorem both_sound {s : Table} {rs : List Row} {zs : List Packet}
    (h : both s rs zs = true) {t : Row} (ht : t ∈ rs) :
    ∃ z : Packet, z.valid s t = true ∧ Border.linkCheck (z.draws.map Prod.snd) = true := by
  induction rs generalizing zs with
  | nil => contradiction
  | cons r rs ih =>
    cases zs with
    | nil => simp [both] at h
    | cons z zs =>
      rw [both,Bool.and_eq_true,Bool.and_eq_true] at h
      rcases List.mem_cons.mp ht with rfl|hm
      · exact ⟨z,h.1⟩
      · exact ih h.2 hm

def Certified (s : Table) : Prop :=
  ∃ g : Grid, WellFormed s ∧ g.Valid s ∧ ∃ zs : List Packet, both s g.cases zs = true

theorem Certified.outcomes {V : Type} [DecidableEq V] {G : Frame V} {t : Fin 3 → V}
    {s : Table} (h : Certified s) (hh : G.Has s) (hs : G.Selected t) (ht : G.Tight t) :
    G.Replaces t ∧ G.Links t := by
  obtain ⟨g,hw,hg,zs,hz⟩ := h
  obtain ⟨f,hf⟩ := hh
  obtain ⟨r,hr,σ,e⟩ := Grid.slot hf hw hg hs ht
  obtain ⟨z,he,hk⟩ := both_sound hz hr
  have hp := Packet.sound hf hw hg hr he
  simp only [Packet.valid,Bool.and_eq_true] at he
  obtain ⟨hb,hi⟩ := Grid.bounds hg hr
  have ho : ∀ w ∈ z.draws.map Prod.snd, G.Offers (f ∘ r.idx) (Border.read w) := by
    intro w hm
    obtain ⟨cw,hcw,rfl⟩ := List.mem_map.mp hm
    exact hf.offer_all hw hb hi he.1.1 cw hcw
  rw [e]
  exact ⟨hp.reindex σ,(Frame.linkCheck_sound ho hk).reindex σ⟩

end Chroma.Slots
end

/- DualCases -/
section
namespace Chroma.Slots

theorem dual_specT2x2 : Certified specT2x2 := by
  refine ⟨⟨[2,3,4,5],[]⟩, ?_, ?_, [⟨true,[(2340,3522),(436,295),(1235,2237),(484,310),(2836,1857),(444,487),(412,301),(948,807),(2964,1901)]⟩,
    ⟨true,[(660,3181),(484,1078),(380,2267),(3364,1986),(436,1063),(3604,833),(412,2093),(1235,445),(3620,962)]⟩,
    ⟨true,[(660,3117),(2836,625),(3395,3032),(3604,865),(436,1047),(2844,3697),(2332,721),(2868,627),(2484,1751)]⟩,
    ⟨true,[(2340,1756),(3604,868),(1820,3512),(724,3111),(2836,628),(484,1043),(2332,728),(3395,3025),(740,3107)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT2x4 : Certified specT2x4 := by
  refine ⟨⟨[2,3,4,5,6,7],[⟨4,5,6⟩,⟨5,6,7⟩]⟩, ?_, ?_, [⟨true,[(4756,3181),(4580,1078),(4540,1255),(19740,2945),(4532,1063),(7652,1846),(8604,3117),(17619,445)]⟩,
    ⟨true,[(37156,3522),(4532,295),(17635,1150),(28995,2840),(4580,310),(12724,807),(33939,3297),(4476,475)]⟩,
    ⟨true,[(4756,3117),(39700,625),(19779,3032),(39220,1747),(40468,865),(4532,1047),(35612,1649),(18028,3566),(39732,627)]⟩,
    ⟨false,[(39196,2513),(47412,3027),(37148,3345),(34588,3249),(8812,558),(45716,1837),(9836,3822),(4972,318),(37172,3347)]⟩,
    ⟨true,[(57876,801),(39708,625),(8852,3117),(39220,1747),(4532,1047),(35732,3709),(26220,494),(35604,3697),(39348,1751)]⟩,
    ⟨true,[(27932,561),(24860,3777),(4532,327),(30275,1816),(37524,3533),(45492,1927),(4716,462),(25196,3726),(37172,3395)]⟩,
    ⟨false,[(4532,1095),(17987,472),(8812,1166),(36148,3763),(8628,3271),(26179,3480),(8852,3213),(7604,1143),(53780,1985)]⟩,
    ⟨true,[(53571,2968),(28995,2488),(8852,3117),(37172,1747),(4532,1047),(29292,3518),(25196,494),(37300,1751)]⟩,
    ⟨true,[(19740,2968),(18204,2488),(39204,1756),(4820,3111),(4580,1043),(36243,3038),(35219,3614),(4836,3107)]⟩,
    ⟨false,[(4580,275),(37148,3352),(34963,2126),(14036,3047),(6628,3539),(39196,2520),(39204,2524),(12772,787),(45588,1828)]⟩,
    ⟨true,[(39700,1652),(58947,1825),(39204,1756),(8916,3111),(4580,1043),(58916,1004),(39315,3614),(57876,804),(8932,3107)]⟩,
    ⟨true,[(31043,801),(36124,1208),(33939,3102),(4836,451),(18755,3297),(4580,323),(37412,3532),(40484,316),(4820,455)]⟩,
    ⟨false,[(26179,3473),(11988,3255),(17987,465),(53827,3009),(34963,558),(40484,1596),(39059,3822),(50323,798),(4820,1223)]⟩,
    ⟨true,[(37156,1756),(39315,3742),(28956,3512),(8916,3111),(45588,628),(4580,1043),(37148,728),(53571,2961),(58068,871)]⟩,
    ⟨true,[(18716,3309),(19740,2233),(28995,2953),(18204,1179),(37652,3459)]⟩,
    ⟨true,[(53571,2889),(19740,2489),(39700,1575),(20035,382),(53780,1986),(50964,2971),(35604,3687),(36372,3702),(35100,1773),(40468,1590),(39196,621),(18204,2459)]⟩,
    ⟨true,[(18204,2379),(28995,2489),(57876,866),(45340,3697),(37652,1747),(50964,2955),(58900,814),(45588,626),(25155,3558),(46612,574),(53571,2969),(26179,3426)]⟩,
    ⟨true,[(24899,3564),(19740,2443),(28995,2488),(53571,2964),(53780,1948)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT2x6 : Certified specT2x6 := by
  refine ⟨⟨[2,3,4,5,6,7,8,9],[⟨4,5,6⟩,⟨5,6,7⟩,⟨6,7,8⟩,⟨7,8,9⟩]⟩, ?_, ?_, [⟨true,[(647700,801),(559900,625),(74388,3117),(629044,1747),(70068,1047),(288540,3505),(288364,3566),(625460,3699)]⟩,
    ⟨false,[(70068,1095),(73140,1143),(280131,472),(625972,3763),(139884,2190),(288323,3480),(135788,3278),(74164,3271),(643604,1985)]⟩,
    ⟨false,[(402028,3726),(630044,2417),(748852,819),(594204,3393),(139884,654),(106132,3389),(280131,1240),(463171,2888)]⟩,
    ⟨true,[(315715,2968),(291100,2481),(74388,3117),(626996,1747),(70068,1047),(635188,627),(287340,3566),(635412,625)]⟩,
    ⟨false,[(626972,2513),(758068,3027),(594204,3345),(553244,3249),(139884,558),(729748,1837),(156268,3822),(78444,318),(594228,3347)]⟩,
    ⟨true,[(926228,801),(635164,625),(139924,3117),(626996,1747),(70068,1047),(418371,3560),(942612,993),(569652,3699),(627124,1751)]⟩,
    ⟨true,[(629524,1652),(315676,2840),(629028,1756),(74452,3111),(70116,1043),(625428,3700),(563484,3800),(124628,999),(74468,3107)]⟩,
    ⟨false,[(288323,3473),(77524,3255),(280131,465),(315971,3009),(559251,558),(630308,1596),(563347,3822),(574611,798),(70356,1223)]⟩,
    ⟨false,[(559507,2286),(484931,1937),(208596,951),(280131,1233),(559251,2094),(729380,1996),(594204,3400),(281884,1208)]⟩,
    ⟨true,[(315715,2961),(291100,2488),(626980,1756),(74452,3111),(70116,1043),(123604,871),(561555,3806),(647700,868)]⟩,
    ⟨false,[(70116,275),(201188,787),(594204,3352),(221908,3047),(559251,2190),(626972,2520),(542867,3278),(102884,3539),(729620,1828)]⟩,
    ⟨true,[(635412,1652),(889155,3025),(626980,1756),(139988,3111),(70116,1043),(926228,804),(627091,3806),(942804,999)]⟩,
    ⟨false,[(629020,1645),(313628,1005),(640532,3038),(280131,466),(288323,3474),(280348,411),(290371,3518),(288540,3355),(624924,3821),(643604,1986)]⟩,
    ⟨true,[(297244,3309),(560412,2233),(463171,2889),(280348,1179),(297756,3175),(594452,3522)]⟩,
    ⟨false,[(626972,1745),(643356,1937),(629020,1693),(645908,1815),(640788,2955),(288323,3426),(645404,1821),(287299,3558),(635412,626)]⟩,
    ⟨false,[(626972,2513),(758548,3027),(594204,3345),(629524,2455),(596252,3549),(629020,2461),(602644,3378),(746260,995),(280348,1099)]⟩,
    ⟨true,[(627484,723),(292419,370),(856387,2841),(280348,2379),(930324,818),(422467,3510),(891203,2961),(559892,3719),(626972,721),(418371,3558),(419395,3426)]⟩,
    ⟨true,[(301340,3309),(647700,306),(463171,2953),(280348,1051),(629524,2407),(729620,1858),(648724,318)]⟩,
    ⟨true,[(825667,993),(446748,305),(629524,1639),(856387,2889),(641812,1719),(563484,1773),(943636,926),(419612,411),(452163,3506),(625428,1767),(629020,621)]⟩,
    ⟨true,[(287004,3564),(291100,2488),(630292,1555),(647700,872),(626196,3655),(315676,2964)]⟩,
    ⟨false,[(626972,2516),(597276,3479),(594204,3348),(630292,2323),(740884,903),(280131,1101),(757268,2887),(296515,3277),(729620,1832)]⟩,
    ⟨true,[(418115,3564),(635412,1652),(281884,2443),(926228,808),(856596,1820),(942612,1000)]⟩,
    ⟨false,[(288323,1241),(476739,1949),(280131,1053),(729620,1864),(740884,919),(594204,3396),(732692,1867),(598300,3532),(643604,380)]⟩,
    ⟨false,[(288323,473),(863764,1995),(280131,285),(419395,3481),(577820,1716),(626196,1767),(806420,2839),(411203,3549),(860692,1992)]⟩,
    ⟨true,[(401731,3564),(467523,2488),(281884,2379),(856387,2964),(544028,1739),(856596,1948)]⟩,
    ⟨true,[(299292,3309),(315676,2233),(729620,1858),(635412,2343),(746004,798),(291100,1179)]⟩,
    ⟨false,[(288323,470),(292419,407),(419395,3478),(930324,835),(815636,2971),(626972,621),(561436,1773),(423491,3351),(860692,1986)]⟩,
    ⟨false,[(419395,3430),(832020,2887),(594204,721),(626972,669),(926228,866),(758044,3773),(856387,2961),(553492,3787),(403011,3566),(729620,626)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT2x8 : Certified specT2x8 := by
  refine ⟨⟨[2,3,4,5,6,7,8,9,10,11],[⟨4,5,6⟩,⟨5,6,7⟩,⟨6,7,8⟩,⟨7,8,9⟩,⟨8,9,10⟩,⟨9,10,11⟩]⟩, ?_, ?_, [⟨true,[(10363412,801),(4485443,440),(1188500,3117),(10064180,1747),(1118644,1047),(4612716,3566),(4616476,3505),(10072500,1655)]⟩,
    ⟨true,[(10072596,1652),(5050652,2840),(10064164,1756),(1188564,3111),(1118692,1043),(9015699,3806),(5083459,3025),(10367508,820)]⟩,
    ⟨false,[(10064156,1745),(10328348,1949),(10384916,894),(10066204,1693),(10363412,802),(4612675,3558),(4613699,3426),(10252820,2994),(10072596,1650)]⟩,
    ⟨false,[(10019604,3699),(10066204,1645),(10294036,1859),(10066708,1639),(10000668,3821),(4613699,3474),(10001172,3815),(4482627,466),(10297876,1986)]⟩,
    ⟨true,[(4757788,3309),(4514371,1142),(7409987,2889),(4474652,1051),(7475523,3017),(10066708,2407),(11674132,1922),(10085908,2366)]⟩,
    ⟨true,[(4612380,3564),(10072596,1652),(10067476,1555),(10363412,808),(9997844,3655),(5050652,2836),(10379796,1000)]⟩,
    ⟨false,[(4482627,473),(10300948,1995),(4474435,285),(4613699,3481),(10259740,2859),(10080540,1652),(4605507,3549)]⟩,
    ⟨false,[(4482627,1241),(7620163,1821),(12177940,2940),(4474435,1053),(7479875,2952),(9507100,3396),(9511196,3532),(11850260,956),(10080788,2428)]⟩,
    ⟨true,[(4595996,3564),(9113884,1652),(5050652,2964),(8949020,651),(5120284,1900),(10067476,1683),(10031636,1756)]⟩,
    ⟨false,[(10031388,2516),(9510172,3351),(12078612,3015),(9507100,3348),(8949020,2187),(4474435,1101),(4736579,3277),(9653780,3511),(11674132,1832)]⟩,
    ⟨true,[(6693187,3564),(9113884,1652),(4476188,2379),(8932636,1739),(14819860,808),(13701652,1820),(15082004,1000)]⟩,
    ⟨false,[(4482627,470),(4486723,407),(4613699,3478),(4617795,3351),(10367508,835),(10064156,1645),(10252820,2971),(9998620,3821),(10084884,1590)]⟩,
    ⟨true,[(4755740,3309),(8966428,2233),(4485404,1179),(7479875,2946),(4763932,3175),(11674132,1922),(9511444,3522)]⟩,
    ⟨false,[(10031388,1745),(10293532,1937),(10064156,1693),(10326300,1821),(10334740,1815),(4613699,3430),(10252820,2955),(4597315,3566),(10166804,626)]⟩,
    ⟨false,[(10031388,2513),(12136980,3027),(9507100,3345),(10064156,2461),(9539868,3549),(7484995,2859),(4679235,1142)]⟩,
    ⟨false,[(14819860,802),(15163924,894),(13050388,2994),(10064156,669),(6710851,3430),(10031388,721),(6694467,3566),(14836244,1006),(10166804,1650)]⟩,
    ⟨true,[(4821276,3309),(10363412,306),(11674132,1858),(10072596,2407),(11952660,798),(4485404,1051),(10379796,318)]⟩,
    ⟨false,[(4613699,470),(6714947,3479),(9318932,3699),(6710851,3478),(10072596,1639),(9015580,1773),(10064156,621),(13709844,1859),(13771284,1986)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT2x10 : Certified specT2x10 := by
  refine ⟨⟨[2,3,4,5,6,7,8,9,10,11,12,13],[⟨4,5,6⟩,⟨5,6,7⟩,⟨6,7,8⟩,⟨7,8,9⟩,⟨8,9,10⟩,⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,13⟩]⟩, ?_, ?_, [⟨true,[(73802012,3564),(161157404,1652),(165814804,808),(161062420,1683),(164138268,2955),(80810268,2836),(143166748,651),(71766300,436)]⟩,
    ⟨false,[(161026332,1745),(165253404,1949),(166158868,894),(161059100,1693),(165814804,802),(73803331,3566),(73819715,3430),(164045332,2994),(161161748,1650)]⟩,
    ⟨false,[(71722563,470),(73823811,3479),(160313876,3699),(73819715,3478),(161067540,1639),(160010524,3821),(161059100,1645),(164704788,1859),(164766228,1986)]⟩,
    ⟨true,[(76124444,3309),(72246851,1142),(161067540,2407),(186786324,1922),(191259156,926),(161247764,2491),(71594268,1051),(118628931,3010)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT4x4 : Certified specT4x4 := by
  refine ⟨⟨[2,3,4,5,6,7,8,9],[⟨2,3,4⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨7,8,9⟩]⟩, ?_, ?_, [⟨true,[(74860,3294),(140412,2203),(136412,3257),(315676,2881),(647444,833),(70876,1209),(643380,1923)]⟩,
    ⟨true,[(594212,3522),(403052,3742),(279779,1150),(463939,2840),(72164,310),(203188,807),(140396,734),(70780,411)]⟩,
    ⟨false,[(140908,2158),(189996,3042),(121700,1854),(140844,2274),(287811,3400),(647444,785),(643940,1982),(72484,1138)]⟩,
    ⟨false,[(140908,622),(727908,1854),(594204,3345),(727844,1906),(140844,738),(594332,3549),(72548,318),(594492,3363)]⟩,
    ⟨true,[(72116,1127),(315676,2945),(282211,370),(76180,3181),(137628,3117),(122404,1842),(73252,1074)]⟩,
    ⟨true,[(73252,306),(72124,295),(463939,2840),(594468,3522),(543123,3297),(203188,871),(71860,487)]⟩,
    ⟨true,[(280467,306),(71388,1059),(315676,2836),(120348,2028),(287875,3522),(70876,1163),(563347,3726),(76564,3192)]⟩,
    ⟨true,[(71388,291),(280467,1074),(463939,2881),(476307,1998),(594460,3372),(71196,492),(596252,3540),(729876,1848)]⟩,
    ⟨false,[(559507,742),(643812,1995),(563331,3618),(125412,867),(559251,558),(563587,3822),(71908,1255),(564291,3633)]⟩,
    ⟨false,[(559507,2278),(755859,2862),(202980,999),(559251,2094),(594204,3460),(729364,1860),(208148,884),(72996,380)]⟩,
    ⟨true,[(561692,3804),(569628,1652),(315932,2972),(70876,1051),(72164,1043),(315676,2964),(635348,631)]⟩,
    ⟨false,[(626972,2516),(594396,3351),(745940,999),(594204,3348),(559251,2126),(72164,275),(729556,1831),(729364,1828)]⟩,
    ⟨true,[(635156,1652),(70876,2075),(943171,1825),(626980,1756),(627228,732),(926164,807),(925972,804)]⟩,
    ⟨true,[(496707,801),(446748,564),(397788,3783),(70876,331),(300099,3297),(542867,3102),(563347,2286),(647636,311)]⟩,
    ⟨false,[(418883,3473),(190932,3255),(287811,465),(647652,1587),(559251,558),(624787,3822),(581908,3700),(805011,798)]⟩,
    ⟨true,[(594212,1756),(925972,868),(725276,3700),(70876,2075),(729364,628),(926164,871),(594460,732),(857155,2961)]⟩,
    ⟨true,[(76052,3181),(73252,1078),(72476,1255),(315676,2945),(72484,1063),(122404,1846),(137500,3117),(281875,441)]⟩,
    ⟨true,[(542995,3309),(560403,2233),(72484,295),(594468,3522),(729364,1857),(71452,475),(207124,877)]⟩,
    ⟨true,[(76052,3117),(629020,1757),(320579,2020),(280339,395),(647444,865),(635668,627),(561436,3793),(291100,2481)]⟩,
    ⟨false,[(626972,2513),(748308,999),(594204,3345),(731924,1831),(71964,285),(104732,3549),(745748,993),(145692,573)]⟩,
    ⟨true,[(925972,801),(635164,625),(280339,395),(141588,3117),(628803,3612),(635668,1651),(569620,3697)]⟩,
    ⟨true,[(446748,561),(496707,804),(300867,3303),(280339,1051),(397596,3777),(137500,717),(596252,3405),(729876,1859)]⟩,
    ⟨false,[(418883,3476),(288579,471),(582420,3699),(287811,468),(71964,2125),(72484,1095),(860948,1987),(860436,1985)]⟩,
    ⟨true,[(596035,3804),(926787,1892),(729364,625),(280339,331),(72484,1047),(463132,3505),(926484,867),(729876,627)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT4x6 : Certified specT4x6 := by
  refine ⟨⟨[2,3,4,5,6,7,8,9,10,11],[⟨2,3,4⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨7,8,9⟩,⟨8,9,10⟩,⟨9,10,11⟩]⟩, ?_, ?_, [⟨true,[(9015836,3804),(10072340,1652),(5137475,1825),(1119452,1051),(1120740,1043),(5051459,2961),(10072532,1655)]⟩,
    ⟨false,[(4613187,3473),(7213532,3015),(4482115,465),(10019108,3708),(8947859,558),(9013395,3822),(9246867,2894),(10080540,1652),(10363348,903)]⟩,
    ⟨false,[(8951955,2286),(7758915,1937),(3729876,1911),(9507100,3396),(4482115,1233),(8947859,2094),(11669796,1996),(7480387,2945),(1120732,327)]⟩,
    ⟨true,[(8983068,3804),(9113884,1652),(10363156,868),(1119452,1051),(1120740,1043),(5051459,2961),(10166740,631)]⟩,
    ⟨false,[(10031388,2516),(9507292,3351),(11936212,999),(9507100,3348),(1120740,275),(8669331,3150),(8947859,2190),(11674068,1831),(11673876,1828)]⟩,
    ⟨true,[(10166548,1652),(1119452,2075),(14820419,1825),(10031396,1756),(10031644,732),(14819796,807),(14819604,804)]⟩,
    ⟨true,[(10363156,801),(8958236,625),(4474643,395),(1190164,3117),(9017411,3612),(10072852,1651),(10006804,3697)]⟩,
    ⟨false,[(4613187,3476),(4482883,471),(10019604,3699),(4482115,468),(1121060,1095),(1120540,1101),(1186076,3277),(10298132,1987),(10297620,1985)]⟩,
    ⟨false,[(9509148,3405),(10080540,2417),(3730196,1911),(4482115,1236),(9507100,3393),(1120540,333),(1698068,3389),(8966428,2225),(8948627,2091)]⟩,
    ⟨true,[(8984643,3804),(5121091,1892),(10166548,625),(4474643,331),(1121060,1047),(4657436,2481),(10363668,867)]⟩,
    ⟨false,[(10031388,2513),(4953923,3255),(9507100,3345),(11938068,1005),(1120540,285),(1644828,3549),(9115932,2173),(7758915,1892),(10167060,2419)]⟩,
    ⟨true,[(10033219,3804),(14819604,801),(10162460,625),(4474643,331),(1121060,1047),(4657436,2481),(14820116,803)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT4x8 : Certified specT4x8 := by
  refine ⟨⟨[2,3,4,5,6,7,8,9,10,11,12,13],[⟨2,3,4⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨7,8,9⟩,⟨8,9,10⟩,⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,13⟩]⟩, ?_, ?_, [⟨true,[(144249372,3804),(161161492,1652),(81929283,1825),(17896668,1051),(17897956,1043),(81368131,2961),(161161684,1655)]⟩,
    ⟨true,[(144250947,3804),(165814548,801),(143331612,625),(71583507,331),(17898276,1047),(107417884,2481),(165815060,803)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT4x10 : Certified specT4x10 := by
  refine ⟨⟨[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[⟨2,3,4⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨7,8,9⟩,⟨8,9,10⟩,⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,13⟩,⟨12,13,14⟩,⟨13,14,15⟩]⟩, ?_, ?_, [], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT6x6 : Certified specT6x6 := by
  refine ⟨⟨[2,3,4,5,6,7,8,9,10,11,12,13],[⟨2,3,4⟩,⟨3,4,5⟩,⟨4,5,6⟩,⟨5,6,7⟩,⟨8,9,10⟩,⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,13⟩]⟩, ?_, ?_, [], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT6x8 : Certified specT6x8 := by
  refine ⟨⟨[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[⟨2,3,4⟩,⟨3,4,5⟩,⟨4,5,6⟩,⟨5,6,7⟩,⟨8,9,10⟩,⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,13⟩,⟨12,13,14⟩,⟨13,14,15⟩]⟩, ?_, ?_, [], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT6x10 : Certified specT6x10 := by
  refine ⟨⟨[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[⟨2,3,4⟩,⟨3,4,5⟩,⟨4,5,6⟩,⟨5,6,7⟩,⟨8,9,10⟩,⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,13⟩,⟨12,13,14⟩,⟨13,14,15⟩,⟨14,15,16⟩,⟨15,16,17⟩]⟩, ?_, ?_, [], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT8x8 : Certified specT8x8 := by
  refine ⟨⟨[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[⟨2,3,4⟩,⟨3,4,5⟩,⟨4,5,6⟩,⟨5,6,7⟩,⟨6,7,8⟩,⟨7,8,9⟩,⟨10,11,12⟩,⟨11,12,13⟩,⟨12,13,14⟩,⟨13,14,15⟩,⟨14,15,16⟩,⟨15,16,17⟩]⟩, ?_, ?_, [], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT8x10 : Certified specT8x10 := by
  refine ⟨⟨[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],[⟨2,3,4⟩,⟨3,4,5⟩,⟨4,5,6⟩,⟨5,6,7⟩,⟨6,7,8⟩,⟨7,8,9⟩,⟨10,11,12⟩,⟨11,12,13⟩,⟨12,13,14⟩,⟨13,14,15⟩,⟨14,15,16⟩,⟨15,16,17⟩,⟨16,17,18⟩,⟨17,18,19⟩]⟩, ?_, ?_, [], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specT10x10 : Certified specT10x10 := by
  refine ⟨⟨[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[⟨2,3,4⟩,⟨3,4,5⟩,⟨4,5,6⟩,⟨5,6,7⟩,⟨6,7,8⟩,⟨7,8,9⟩,⟨8,9,10⟩,⟨9,10,11⟩,⟨12,13,14⟩,⟨13,14,15⟩,⟨14,15,16⟩,⟨15,16,17⟩,⟨16,17,18⟩,⟨17,18,19⟩,⟨18,19,20⟩,⟨19,20,21⟩]⟩, ?_, ?_, [], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specQ : Certified specQ := by
  refine ⟨⟨[4,5,6,7],[]⟩, ?_, ?_, [⟨false,[(43636,742),(10948,3682),(16196,2995),(17708,1053),(30755,1892),(11636,697)]⟩,
    ⟨false,[(43732,622),(35380,3622),(53012,2875),(5516,1233),(53891,1862),(34772,667)]⟩,
    ⟨false,[(42708,622),(43572,3622),(63252,2939),(9924,2274),(51508,2953),(10180,2275)]⟩,
    ⟨false,[(43380,1582),(43716,742),(64836,1979),(35124,3714),(14020,2233),(36148,3715)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specB2 : Certified specB2 := by
  refine ⟨⟨[6,7,8],[]⟩, ?_, ?_, [⟨true,[(136344,3789),(201948,2953),(54492,2233),(81012,2443)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specB4 : Certified specB4 := by
  refine ⟨⟨[6,7,8,9,10],[⟨7,8,9⟩,⟨8,9,10⟩]⟩, ?_, ?_, [⟨true,[(300184,3309),(466076,2953),(318620,2233),(294004,1179),(1160016,3427)]⟩,
    ⟨false,[(285967,285),(1678607,1773),(1995376,787),(2170012,3145),(2235548,2249),(417039,3549),(1880912,3043),(2921360,2017)]⟩,
    ⟨true,[(2233496,3789),(2282384,561),(1129588,2443),(3216604,2889),(3707792,2017)]⟩,
    ⟨true,[(1596687,3789),(2990672,786),(2335312,1138),(2241140,2091),(1269007,2237),(1129588,1051),(1942096,1810)]⟩,
    ⟨false,[(1676144,3473),(1815376,3507),(1151856,465),(285967,2125),(466076,2233),(2519668,3691),(3257168,979),(1129588,2331)]⟩,
    ⟨true,[(2167960,3789),(3216604,2953),(857308,2233),(1129588,2379),(2170008,1741)]⟩,
    ⟨true,[(400540,3564),(466076,2488),(1856368,2953),(318620,395),(2216848,3223)]⟩,
    ⟨false,[(1155664,470),(1172048,407),(1679952,3478),(3445648,3022),(1807216,3518),(2233052,556),(3724176,1867),(2497692,748),(3249040,982)]⟩,
    ⟨false,[(2167516,708),(3216092,900),(2233052,652),(2413456,3803),(3021980,3772),(1679952,3430),(3593104,2835),(1614416,3566),(2986896,1590)]⟩,
    ⟨true,[(595164,3309),(466076,2203),(857308,2233),(3216604,2945),(3249040,909)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specB6 : Certified specB6 := by
  refine ⟨⟨[6,7,8,9,10,11,12],[⟨7,8,9⟩,⟨8,9,10⟩,⟨9,10,11⟩,⟨10,11,12⟩]⟩, ?_, ?_, [⟨true,[(4756632,3309),(35836816,561),(7412892,2889),(4488308,1179),(37262224,2017),(18461520,3427)]⟩,
    ⟨false,[(18453360,3473),(7945332,987),(17929072,465),(4480271,1101),(4742415,3277),(20030032,978),(17906804,283),(7421044,2843),(18431092,3547)]⟩,
    ⟨true,[(25713935,3789),(18063952,1138),(47817296,914),(35795572,2091),(9133327,573),(47293008,978),(17906804,1051),(31040080,1938)]⟩,
    ⟨true,[(39916696,3789),(7412892,2953),(5053596,2233),(17906804,331),(35795572,651),(37327760,1825),(18719312,2418)]⟩,
    ⟨false,[(4480271,285),(48525936,3027),(34675868,3145),(6577423,3549),(35724444,2249),(26778895,1773),(31879792,915),(46764944,2017)]⟩,
    ⟨true,[(35722392,3789),(36541328,561),(51451100,2889),(17906804,2379),(59347856,2017),(35724440,1741)]⟩,
    ⟨false,[(17932880,470),(17949264,407),(18457168,3478),(37000080,3022),(18584432,3518),(35789980,556),(37278608,1867),(36052124,3820),(35885968,626)]⟩,
    ⟨true,[(6691996,3564),(40311964,2488),(29643632,2889),(4512924,395),(6741148,3363),(34706320,3286)]⟩,
    ⟨false,[(35724444,708),(36773020,900),(35789980,652),(36838556,844),(36885392,835),(18457168,3430),(37016464,2971),(18391632,3566),(36541328,1590)]⟩,
    ⟨false,[(35724444,2244),(48354192,3015),(34675868,3140),(35789980,2188),(29942352,2859),(18719312,1142),(34741404,3276)]⟩,
    ⟨false,[(35721948,708),(52564700,908),(59544464,1854),(35787484,652),(60396432,1894),(26780240,3566),(26845776,3430),(55350160,2878),(36475792,638)]⟩,
    ⟨true,[(6429852,3564),(37327760,1142),(29643632,2953),(4512924,331),(35836816,2083),(46699408,1870),(37262224,1150)]⟩,
    ⟨false,[(18457168,470),(26862160,3479),(59036560,1995),(26845776,3478),(35836816,547),(35789980,1580),(39984284,748),(54842256,2891),(52007824,982)]⟩,
    ⟨true,[(4791452,3309),(5053596,2233),(35885968,583),(37327760,1833),(36148112,3603),(7412892,2945)]⟩,
    ⟨false,[(35724444,2241),(34806940,3203),(34675868,3137),(31957584,787),(35885968,2119),(30122576,2923),(17932880,1101),(18981456,3277),(46764944,2025)]⟩,
    ⟨true,[(8983772,3309),(36541328,561),(4660380,2203),(60396432,1897),(51483536,845),(59347856,2025)]⟩,
    ⟨false,[(18457168,1241),(30515792,1949),(17932880,1053),(31957584,803),(47813520,793),(30646864,1943),(34675868,3089),(35200156,3293),(36803472,1085)]⟩,
    ⟨false,[(18457168,473),(52138896,987),(17932880,285),(26845776,3481),(26321488,3549),(57086684,2923),(36770524,561)]⟩,
    ⟨true,[(10032348,3309),(29922160,2488),(4660380,2075),(51451100,2945),(38214812,731),(51483536,909)]⟩,
    ⟨true,[(6364316,3564),(7412892,2488),(47813520,790),(36541328,2147),(46764944,1870),(18719312,1175)]⟩,
    ⟨false,[(18457168,470),(18719312,407),(26845776,3478),(27107920,3351),(60658576,1815),(35721948,556),(55415696,2955),(39918748,748),(52007824,982)]⟩,
    ⟨false,[(34673372,708),(51450588,900),(35721948,652),(38638480,3803),(48307356,3772),(26845776,3430),(57512848,2835),(25797200,3566),(47813520,1590)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specB8 : Certified specB8 := by
  refine ⟨⟨[6,7,8,9,10,11,12,13,14],[⟨7,8,9⟩,⟨8,9,10⟩,⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,13⟩,⟨12,13,14⟩]⟩, ?_, ?_, [⟨true,[(639702168,3789),(573412240,561),(118561948,2889),(286342260,331),(596218768,2017),(572666484,651),(597267344,1889),(287154768,370)]⟩,
    ⟨false,[(572595356,708),(589438108,908),(596415376,1854),(572660892,652),(597267344,1894),(295215696,3566),(295281232,3430),(592221072,2878),(573346704,638)]⟩,
    ⟨false,[(286892624,470),(295297616,3479),(595907472,1995),(295281232,3478),(572707728,547),(572660892,556),(576855196,3820),(591713168,2891),(588878736,982)]⟩,
    ⟨true,[(107093148,3564),(288989776,1142),(474239856,2889),(71621788,331),(478434160,3017),(572707728,2083),(747148176,1934),(574133136,2174)]⟩,
    ⟨true,[(76094620,3309),(573412240,561),(572756880,583),(597267344,1897),(577213328,3603),(118561948,2881),(596218768,2025)]⟩,
    ⟨false,[(286892624,473),(589009808,987),(286368336,285),(295281232,3481),(294756944,3549),(593960092,2923),(573643932,561)]⟩,
    ⟨false,[(286892624,1241),(487694928,1821),(775000976,2877),(286368336,1053),(496607824,1945),(554769564,3089),(555293852,3293),(758223760,829),(742672263,1860),(644302727,2407)]⟩,
    ⟨true,[(77143196,3309),(651238556,561),(118561948,2945),(286499408,327),(127474844,813),(572756880,647),(571577232,717)]⟩,
    ⟨false,[(571546780,2241),(554900636,3139),(773034896,3015),(554769564,3137),(286499408,1095),(286368336,1101),(303145552,3277),(567514000,3191),(748262288,2025)]⟩,
    ⟨true,[(144250076,3309),(651238556,561),(71769244,2075),(642194588,731),(966366096,1897),(823235472,845),(949588880,2025)]⟩,
    ⟨false,[(286892624,470),(287154768,407),(295281232,3478),(295543376,3351),(597529488,1815),(572595356,556),(592286608,2955),(576789660,3820),(574198672,626)]⟩,
    ⟨true,[(107027612,3564),(644947100,2488),(72162460,395),(756093660,788),(107814044,3363),(765039504,918),(555324304,3286)]⟩,
    ⟨false,[(571546780,708),(588323996,900),(572595356,652),(589372572,844),(590189456,835),(295281232,3430),(592286608,2971),(294232656,3566),(584684432,1590)]⟩,
    ⟨false,[(571546780,2244),(773690256,3015),(554769564,3140),(572595356,2188),(479044176,2859),(299475536,1142),(555818140,3276)]⟩,
    ⟨false,[(571544284,708),(841028316,908),(952734608,1854),(572592860,652),(966366096,1894),(428450384,3566),(429498960,3430),(885625744,2878),(583635856,638)]⟩,
    ⟨true,[(102833308,3564),(597267344,1142),(765039504,790),(573412240,2083),(747213712,1870),(287154768,1047),(596218768,1150)]⟩,
    ⟨false,[(295281232,470),(429761104,3479),(944608144,1995),(429498960,3478),(573412240,547),(572595356,1580),(639704220,748),(877499280,2891),(832148368,982)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specB10 : Certified specB10 := by
  refine ⟨⟨[6,7,8,9,10,11,12,13,14,15,16],[⟨7,8,9⟩,⟨8,9,10⟩,⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,13⟩,⟨12,13,14⟩,⟨13,14,15⟩,⟨14,15,16⟩]⟩, ?_, ?_, [⟨true,[(1217993884,3309),(9174064284,561),(9556300688,1897),(9162691472,647),(9502661788,2971),(4581466704,327),(1896946844,2881),(1154555036,1201)]⟩,
    ⟨false,[(9161481372,708),(9430965404,908),(9542669200,1854),(9162529948,652),(9556300688,1894),(4723417680,3566),(4724466256,3430),(9475560336,2878),(9173570448,638)]⟩,
    ⟨false,[(4590248528,470),(4724728400,3479),(9534542736,1995),(4724466256,3478),(9163346832,547),(9162529948,556),(9229638812,3820),(9467433872,2891),(9422082960,982)]⟩,
    ⟨true,[(1713446044,3564),(4623802960,1142),(9163346832,2083),(12240655248,918),(11954394000,1934),(9182221200,2235),(4582122064,1047),(12231709404,980)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specD1 : Certified specD1 := by
  refine ⟨⟨[6,7,8,9],[]⟩, ?_, ?_, [⟨false,[(695248,3625),(633620,2530),(333500,2381),(472188,2955),(488636,1815),(382851,369),(480444,1821),(384784,2481)]⟩,
    ⟨true,[(794064,2953),(276336,2443),(313155,2488),(531344,1741),(596884,717)]⟩,
    ⟨true,[(272976,3534),(797392,1862),(278352,2443),(218383,2233)]⟩,
    ⟨true,[(104980,3294),(891604,786),(122644,2203),(218428,2233)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specD3 : Certified specD3 := by
  refine ⟨⟨[6,7,8,9,10,11],[⟨9,10,11⟩]⟩, ?_, ?_, [⟨false,[(8956752,622),(10288464,2939),(4474755,468),(10131920,3625),(10004816,3694),(9247956,2953),(4507523,372)]⟩,
    ⟨true,[(12065232,2953),(1062268,395),(1099087,440),(4823824,3297),(1583956,3406),(4762448,3182)]⟩,
    ⟨true,[(12851664,2953),(4470640,2443),(4507459,2488),(8919952,1741),(10034068,717)]⟩,
    ⟨true,[(6564432,3534),(7088848,1862),(1266959,2233),(4472656,395),(6569808,3467)]⟩,
    ⟨true,[(8804291,3309),(12065232,2953),(1062268,331),(6772284,1649),(8929104,2187),(2577980,3697)]⟩,
    ⟨true,[(4467280,3534),(12851664,2953),(4472656,2443),(1266959,1209),(4674620,305)]⟩,
    ⟨true,[(2442947,3804),(7510228,2953),(9247956,1209),(1062268,395),(1586556,3371),(2992848,1654)]⟩,
    ⟨false,[(8923984,1582),(14957904,987),(9968080,1769),(8919504,3625),(8923472,3630),(12860752,2843),(2992848,2166)]⟩,
    ⟨true,[(6374607,3564),(12851664,2953),(3578320,2233),(4472656,2379),(4729680,2510)]⟩,
    ⟨true,[(2202132,3294),(2988756,786),(1267004,2233),(1171220,1179),(6676240,3483)]⟩,
    ⟨true,[(8804336,3309),(12130516,2968),(1099087,331),(6772239,1649),(10084116,2459),(2577935,3697)]⟩,
    ⟨true,[(1153556,3294),(13703380,2968),(1171220,2203),(1267004,1209),(4674620,313)]⟩,
    ⟨true,[(2430704,3804),(3549648,2968),(10231248,440),(1099087,395),(1623375,3371),(9968080,2536)]⟩,
    ⟨false,[(9083664,1582),(10131920,1762),(14801940,1995),(10033364,3688),(9035540,1771),(13753364,2891),(2955984,2168)]⟩,
    ⟨true,[(6362364,3564),(13703380,2968),(7481556,2488),(4579088,2379),(4823824,2510)]⟩,
    ⟨true,[(4791248,3117),(11803088,920),(7084752,628),(9655612,3467),(9328432,1078),(4674620,1171),(9968080,2536)]⟩,
    ⟨false,[(9083856,1582),(6771772,3347),(3102000,3195),(9968080,1768),(9083344,3618),(14374192,2027),(9328432,1590)]⟩,
    ⟨false,[(9083856,1678),(12229072,690),(9083344,3714),(3840976,3198),(7936976,3389),(7871440,3388),(9065776,3726),(8804144,1734),(12851664,2952)]⟩,
    ⟨true,[(2529744,3309),(3578320,2233),(1988400,2203),(13784124,2968)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specD5 : Certified specD5 := by
  refine ⟨⟨[6,7,8,9,10,11,12,13],[⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,13⟩]⟩, ?_, ?_, [⟨false,[(159951312,3622),(143174480,622),(80019280,891),(17847804,1241),(163846608,2953),(143141712,590)]⟩,
    ⟨false,[(160049616,3622),(161098580,1582),(80952404,3003),(163846608,2953),(17899476,1241),(143137744,713)]⟩,
    ⟨false,[(143272148,742),(159918544,3622),(72185648,307),(143141712,558),(148001807,2953),(160185680,3643)]⟩,
    ⟨true,[(40191683,3804),(185739476,1862),(143465684,2233),(17839484,395),(76037968,3115)]⟩,
    ⟨true,[(105392976,3534),(163846608,2953),(20355536,2233),(71581520,331),(143146832,651),(163850576,2958),(20326736,2238)]⟩,
    ⟨false,[(71648463,1100),(143021872,2241),(141836112,3195),(138827568,3137),(75842767,3276),(193215824,3019),(36809428,566),(189158460,833)]⟩,
    ⟨true,[(107037903,3564),(210246096,2953),(20589008,1142),(71581520,2379),(71838544,2510)]⟩,
    ⟨true,[(38094531,3804),(118659284,2953),(80910548,2233),(71581520,1051),(143146832,2091),(189016400,926),(163850576,446)]⟩,
    ⟨false,[(143141328,3622),(143141712,1582),(239353168,987),(159914448,1769),(210250064,2862),(147073360,3646),(205935631,793),(105203407,2524)]⟩,
    ⟨false,[(143301392,622),(144349396,3682),(115072532,891),(147921108,2968),(71573456,456),(161029076,1752)]⟩,
    ⟨false,[(161126864,1762),(144283860,3682),(72210179,307),(143301392,558),(148001852,2953),(144563220,3707)]⟩,
    ⟨true,[(40179440,3804),(189176272,786),(161226192,2488),(17876303,395),(76144400,3115)]⟩,
    ⟨true,[(105487120,3534),(147921108,2968),(74590420,2488),(71687952,331),(161079060,1691),(162798032,568),(29792720,2946)]⟩,
    ⟨false,[(71636220,1100),(143021827,2241),(28696336,3387),(138827523,3137),(75830524,3276),(20307728,443),(193468880,2952)]⟩,
    ⟨true,[(107025660,3564),(228137172,2968),(75143380,306),(71687952,2379),(71932688,2510)]⟩,
    ⟨true,[(38082288,3804),(54929872,2968),(29764048,2488),(71687952,1051),(161079060,2411),(189012432,920),(29792720,2482)]⟩,
    ⟨false,[(143301392,1582),(160078288,1762),(236051476,1995),(161028308,3688),(144301844,1771),(80076560,2363),(205789648,2840)]⟩,
    ⟨false,[(161109308,1582),(143137744,556),(19879216,3195),(160963024,1768),(160078288,3618),(31151408,2027),(149050383,1858),(18830595,1211)]⟩,
    ⟨true,[(189176272,786),(107748048,1652),(18044220,395),(152196412,3470),(76094416,3117)]⟩,
    ⟨false,[(160078288,3714),(71834576,460),(46880304,1863),(163224016,690),(143137744,652),(143021872,710),(80172092,899),(80223184,844),(159652304,3784)]⟩,
    ⟨false,[(143137744,2188),(138826812,3138),(55268912,3015),(143021116,2242),(71834576,1228),(55268656,3019),(191255567,866),(162944771,2358)]⟩,
    ⟨false,[(143301584,1678),(146446800,3762),(213603632,3003),(143301072,3714),(162961872,1586),(143283504,3726),(143021872,1734),(205789648,2888)]⟩,
    ⟨true,[(153244988,3534),(191255612,786),(163846608,440),(18044220,331),(159914448,2536),(26957116,3435),(164010448,434)]⟩,
    ⟨false,[(160078288,1762),(143301584,1582),(46880048,3195),(143137232,3624),(80223184,2364),(220353596,3010),(71783484,275)]⟩,
    ⟨true,[(19306960,3309),(20355536,2233),(148001852,2968),(36510416,2151),(105650896,3459)]⟩,
    ⟨false,[(143021872,2241),(139351856,3203),(138827568,3137),(119282384,2971),(36510416,615),(126622416,835),(152574416,3550),(160963024,2462),(193206736,3009)]⟩,
    ⟨true,[(36084176,3309),(20617680,1142),(18765616,2203),(219305020,2840),(142875088,3777)]⟩,
    ⟨false,[(159914448,2530),(193468880,2914),(160963024,2414),(124525264,1815),(138827568,3089),(119282384,2955),(194517456,2862),(140924720,3293),(163846608,433)]⟩,
    ⟨false,[(159914448,1762),(143137232,3618),(239868624,3027),(161371952,619),(239344080,977),(160963024,1646),(147331536,3634),(144185808,3822),(36510416,2183)]⟩,
    ⟨true,[(40278480,3309),(189012432,561),(219305020,2968),(18765616,2075),(26909136,1246)]⟩,
    ⟨true,[(25598416,3564),(29792720,2488),(162798032,2339),(189012432,916),(154409424,3467),(193468880,2920)]⟩,
    ⟨false,[(159914448,1768),(146282960,3691),(143137232,3624),(242751952,787),(162798032,1571),(213391824,2923),(143021872,1580),(159799088,748),(205789648,2836)]⟩,
    ⟨false,[(138826812,708),(205935676,900),(143021116,652),(242751952,803),(221780432,1943),(138942928,3788),(143137232,3720),(210129980,844),(54958544,2228)]⟩,
    ⟨true,[(38181328,3309),(54958544,2233),(29775664,2203),(205789648,2945),(239344080,813)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specD7 : Certified specD7 := by
  refine ⟨⟨[6,7,8,9,10,11,12,13,14,15],[⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,13⟩,⟨12,13,14⟩,⟨13,14,15⟩]⟩, ?_, ?_, [⟨true,[(1682451280,3534),(2626165200,2953),(289024464,1142),(1145323344,331),(2290630480,651),(2621712720,2894),(288762192,1214)]⟩,
    ⟨false,[(1178877776,3547),(2291804372,742),(2655272272,987),(2290625360,558),(2559056336,3625),(2294562640,571),(2621708752,2841)]⟩,
    ⟨true,[(642074307,3804),(2295404756,2233),(2970757332,1862),(1145323344,1051),(2290630480,2091),(3024365904,798),(2579769680,2494)]⟩,
    ⟨true,[(1682545424,3534),(2375620820,2968),(1148885204,306),(1145429776,331),(2576998164,1691),(2578717136,1592),(474388944,2882)]⟩,
    ⟨false,[(2308544724,3682),(2575997392,1762),(1279645443,787),(2290785040,558),(2294699779,561),(495574800,2027)]⟩,
    ⟨true,[(642062064,3804),(2579765712,2488),(3024525776,786),(1145429776,1051),(2576998164,2411),(3024361936,792),(298228176,434)]⟩,
    ⟨false,[(2559220176,3714),(1145576400,460),(1295522768,2940),(2290621392,652),(2579143120,1714),(478845904,2958),(2290505520,710),(2621708752,2888)]⟩,
    ⟨false,[(2575833552,1768),(315315504,3195),(2559056336,3624),(495670576,2027),(2290785232,558),(2307562448,3822),(2353419279,786),(1725650447,2359)]⟩,
    ⟨true,[(2434946364,3534),(2579765712,2488),(3024525776,786),(286479676,331),(1145525308,1043),(3024361936,792),(298228176,434)]⟩,
    ⟨true,[(304519632,3309),(289053136,1142),(2366788668,2840),(573381328,2151),(555555536,3227),(2558794192,3777)]⟩,
    ⟨false,[(2575833552,1762),(2559056336,3618),(1837898448,995),(2576882128,1646),(2560104912,3822),(2375964464,2923),(2294699824,561)]⟩,
    ⟨false,[(2575833552,2530),(3113753040,2926),(3118733776,2877),(2576882128,2414),(3024361936,785),(2219202352,3089),(2221299504,3293),(2982418896,1969),(2579765712,2481)]⟩,
    ⟨true,[(308713936,3309),(2604931536,561),(2366788668,2968),(573381328,2087),(1718360784,2407),(2621708752,2945),(2607028688,573)]⟩,
    ⟨false,[(2286311216,2241),(2219726640,3139),(1670126288,3699),(2219202352,3137),(1718360784,1639),(2442664400,3550),(2576882128,2462),(1951144656,1859),(3091470800,3009)]⟩,
    ⟨true,[(577149392,3309),(2605078320,561),(287201072,2075),(3507639356,2840),(2568902448,731),(2286164432,3777)]⟩,
    ⟨false,[(2575833552,1768),(2562202064,3691),(2559056336,3624),(2658671056,787),(2578717136,1571),(2629310928,2923),(2290505520,556),(2307282736,3820),(2621708752,2836)]⟩,
    ⟨true,[(428251600,3564),(2579765712,2488),(2578717136,2339),(3024361936,788),(2436110800,3467),(3095927248,2856),(3057916368,980)]⟩,
    ⟨false,[(2286311216,708),(2353420080,900),(2290505520,652),(2658671056,803),(2637699536,1943),(2554862032,3788),(2559056336,3720),(2357614384,844),(323394000,2228)]⟩,
    ⟨false,[(2286311216,2244),(3094616528,3015),(2219202352,3140),(2290505520,2188),(2973243856,1815),(2609387984,2488),(2223396656,3276)]⟩,
    ⟨false,[(2286310460,708),(3364246588,908),(3682867664,1980),(2290504764,652),(3364362704,2952),(2286426576,3788),(2290620880,3720),(3812891088,948),(2609125840,1724)]⟩,
    ⟨true,[(411474384,3564),(478845392,2488),(877042128,2964),(289053136,327),(948345296,1900),(2578717136,2403),(2621708752,436)]⟩,
    ⟨false,[(2559056336,1768),(2293766608,3627),(3526629840,1995),(2290620880,3624),(2578979280,1643),(2290505520,1580),(2558940976,748),(3778288080,971),(3292797392,2836)]⟩,
    ⟨true,[(306616784,3309),(323394000,2233),(2621708752,2945),(2579765712,1563),(2655263184,813),(298228176,1179)]⟩,
    ⟨false,[(2286311216,2241),(2227590960,3203),(2219202352,3137),(2999196112,1895),(298228176,411),(3032750544,899),(2441615824,3550),(2575833552,2462),(3091470800,3009)]⟩,
    ⟨true,[(575052240,3309),(327850448,1142),(298211120,2203),(3364362704,2946),(2286164432,3777),(3863222736,877)]⟩,
    ⟨false,[(2559056336,2530),(3095927248,2914),(2575833552,2414),(3116636624,2859),(2219202352,3089),(2999196112,1863),(3112704464,2862),(2252756784,3293),(2621708752,433)]⟩,
    ⟨false,[(2559056336,1762),(3636730320,2019),(2290620880,3618),(2575833552,1646),(2307398096,3822),(3653653564,2923),(2353419324,561)]⟩,
    ⟨true,[(642161104,3309),(3024361936,561),(298211120,2075),(3292797392,2945),(3863222736,813),(2445547984,1755)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specD9 : Certified specD9 := by
  refine ⟨⟨[6,7,8,9,10,11,12,13,14,15,16,17],[⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,13⟩,⟨12,13,14⟩,⟨13,14,15⟩,⟨14,15,16⟩,⟨15,16,17⟩]⟩, ?_, ?_, [⟨true,[(4872116688,3309),(36696381232,561),(37867377724,2840),(9163315920,2087),(38001595452,3032),(27488164560,2407),(41947503056,2881),(41261734352,1597)]⟩,
    ⟨false,[(36646049584,708),(37723985712,908),(42337573328,1980),(36650243888,652),(42019068368,2952),(40941132240,3788),(40945326544,3720),(42467596752,948),(41263831504,1724)]⟩,
    ⟨false,[(41213762000,1768),(40948472272,3627),(42181335504,1995),(40945326544,3624),(41233684944,1643),(36650243888,556),(36918679344,3820),(42432993744,971),(38153638927,1922),(9346067156,2097)]⟩,
    ⟨true,[(6853925328,3564),(41280870864,2488),(48389954000,788),(41233422800,2403),(47533529552,1863),(49535261136,2856),(41233684944,2411),(4769356240,436)]⟩,
    ⟨true,[(4870019536,3309),(4622817744,1142),(4593195472,1179),(42019068368,2946),(4878408144,3175),(41947503056,2881),(40940870096,3777)]⟩,
    ⟨false,[(41213762000,1762),(42291435984,2019),(40945326544,3618),(41230539216,1646),(40962103760,3822),(38013392688,2923),(36713158448,561)]⟩,
    ⟨false,[(41213762000,2530),(49820473808,2926),(49899903440,2877),(41230539216,2414),(48389954000,785),(35505198896,3089),(35538753328,3293),(47718865360,1969),(41276414416,2481)]⟩,
    ⟨true,[(4937128400,3309),(41679067600,561),(41947503056,2945),(41234471376,1691),(42517928400,813),(4593195472,1051),(41712622032,573)]⟩,
    ⟨false,[(36578940720,2241),(35513587504,3139),(39539972560,3507),(35505198896,3137),(41234471376,2459),(39083055568,3550),(41230539216,2462),(49472084432,3011),(49463695824,3009)]⟩,
    ⟨true,[(9232095696,3309),(41679214384,561),(4593178416,2075),(41100400432,731),(53830228432,2946),(36578793936,3777),(61845281232,877)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

theorem dual_specD11 : Certified specD11 := by
  refine ⟨⟨[6,7,8,9,10,11,12,13,14,15,16,17,18,19],[⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,13⟩,⟨12,13,14⟩,⟨13,14,15⟩,⟨14,15,16⟩,⟨15,16,17⟩,⟨16,17,18⟩,⟨17,18,19⟩]⟩, ?_, ?_, [⟨true,[(77951572432,3309),(587140060976,561),(659709762000,1691),(671160211920,2881),(608170301232,2971),(672305519056,2946),(73312672208,1051),(73891486160,1201)]⟩], ?_⟩
  · unfold WellFormed; decide +kernel
  · unfold Grid.Valid; decide +kernel
  · decide +kernel

end Chroma.Slots
end

/- SlotTotal -/
section
namespace Chroma.Slots

theorem total : ∀ s ∈ specialTables, Certified s := by
  intro s hs
  simp only [specialTables,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dual_specT2x2
  · exact dual_specT2x4
  · exact dual_specT2x6
  · exact dual_specT2x8
  · exact dual_specT2x10
  · exact dual_specT4x4
  · exact dual_specT4x6
  · exact dual_specT4x8
  · exact dual_specT4x10
  · exact dual_specT6x6
  · exact dual_specT6x8
  · exact dual_specT6x10
  · exact dual_specT8x8
  · exact dual_specT8x10
  · exact dual_specT10x10
  · exact dual_specQ
  · exact dual_specB2
  · exact dual_specB4
  · exact dual_specB6
  · exact dual_specB8
  · exact dual_specB10
  · exact dual_specD1
  · exact dual_specD3
  · exact dual_specD5
  · exact dual_specD7
  · exact dual_specD9
  · exact dual_specD11

end Chroma.Slots
end

/- QuadColour -/
section
/-! From fixed colour strings to the boundary they offer. -/
namespace Chroma.QuadSheet
open Finset

def atPair (t c i : ℕ) : ℕ :=
  let x := bitPair c i
  let a := bitPair c (digit t (3*i))
  let d := bitPair c (digit t (3*i+1))
  x + 4 * (bif a == d then a else 6 - x - a - d)

def word (t : ℕ) (b : Fin 4 → ℕ) (c : ℕ) : ℕ :=
  atPair t c (b 0) + 16 * atPair t c (b 1) +
    256 * atPair t c (b 2) + 4096 * atPair t c (b 3)

def portTest (t : ℕ) (b : Fin 4 → ℕ) (c w : ℕ) (j : Fin 4) : Bool :=
  OfferTest.port (bitPair c) (b j) (bitPair w (2*j.val)) (bitPair w (2*j.val+1))
    (row t (b j))

def painted (n t : ℕ) (b : Fin 4 → ℕ) (c w : ℕ) : Bool :=
  let q := portTest t b c w
  q 0 && q 1 && q 2 && q 3 &&
    everyIndex (fun i => PaintTest.row (pickHue c) i (row t i)) n

def pigments (n x : ℕ) : List ℕ :=
  let y := x >>> (12*n+16)
  (List.range (y % 16)).map fun i => (y >>> (4 + 2*n*i)) % 2^(2*n)

def colourCheck (n x : ℕ) : Bool :=
  let t := number n x
  let b := ports n x
  (pigments n x).all fun c => painted n t b c (word t b c)

namespace Ready
variable {V : Type} [DecidableEq V] {G : Frame V} {f : ℕ → V}
    {n t c w : ℕ} {b : Fin 4 → ℕ}

theorem named (r : Ready n t b) (h : G.Models (table n t) f) :
    Function.Injective (f ∘ b) ∧ ∀ i, f (b i) ∈ G.verts := by
  have hb (i : Fin 4) : b i ∈ range (table n t).length :=
    mem_range.mpr (by rw [length]; exact r.bound i)
  exact ⟨fun i j e => r.inj (h.inj (hb i) (hb j) e),fun i =>
    h.verts ▸ mem_image_of_mem f (hb i)⟩

theorem double (r : Ready n t b) (h : G.Models (table n t) f) (i : Fin 4) :
    (G.nb ((f ∘ b) i)).card = 2 := by
  have hi : b i < (table n t).length := by rw [length]; exact r.bound i
  rw [Function.comp_apply,h.nb _ hi,h.copy.card hi r.wf,r.two]

theorem full (r : Ready n t b) (h : G.Models (table n t) f) (x : V) (hx : x ∈ G.verts)
    (hn : ∀ i, x ≠ (f ∘ b) i) : (G.nb x).card = 3 := by
  rw [h.verts] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hl := mem_range.mp hi
  rw [h.nb i hl,h.copy.card hl r.wf]
  rw [length] at hl
  exact r.three i hl fun j e => hn j (congrArg f e)

theorem offer (r : Ready n t b) (h : G.Models (table n t) f)
    (hc : painted n t b c w = true) : G.Offers (f ∘ b) (Border.Quad.read w) := by
  classical
  simp only [painted,Bool.and_eq_true,everyIndex_iff] at hc
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,hr⟩ := hc
  have hp (j : Fin 4) : portTest t b c w j = true := by
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  let C := pickHue c ∘ Function.invFunOn f (↑(range (table n t).length) : Set ℕ)
  have col (i : ℕ) (hi : i < (table n t).length) : C (f i) = pickHue c i :=
    congrArg (pickHue c) (h.inj.leftInvOn_invFunOn (mem_range.mpr hi))
  have seen (i : ℕ) (hi : i < (table n t).length) :
      (typed (table n t) i).image (C ∘ f) = (row t i).toFinset.image (pickHue c) := by
    rw [← at_row (show i < n by rwa [length] at hi)]
    exact image_congr fun j hj => col j (mem_range.mp (r.wf i hi hj))
  have hv : G.Valid C := by
    apply h.valid r.wf
    intro i hi
    have hl : i < n := by rwa [length] at hi
    rw [seen i hi,Function.comp_apply,col i hi,at_row hl]
    exact PaintTest.row_sound (hr i hl)
  obtain ⟨p,hp'⟩ := Frame.exists_realizes (a := f ∘ b) hv.1 (by
    intro x hx hn
    have hd := r.full h x hx hn
    rw [Frame.Local,ite_eq_left hd]
    exact hv.2 x hx hd) (r.double h)
  have he : p = Border.Quad.read w := by
    funext j
    have hl : b j < (table n t).length := by rw [length]; exact r.bound j
    obtain ⟨_,_,hu,hn,ht⟩ := OfferTest.port_sound (v := pickHue c)
      (p := (Border.Quad.read w j).1) (q := (Border.Quad.read w j).2)
      (i := b j) (r := row t (b j)) (hp j)
    apply Prod.ext
    · exact (hp'.hue j).symm.trans ((col _ hl).trans hu)
    · by_contra hq
      have ha : (p j).1 ≠ (Border.Quad.read w j).2 :=
        (hp'.hue j) ▸ ((col _ hl) ▸ hn)
      have hf := (hp'.test j ((Border.Quad.read w j).2)).mpr ⟨ha.symm,Ne.symm hq⟩
      rw [Frame.Front,ite_eq_left (r.double h j),Function.comp_apply,h.nb _ hl,
        image_image,seen _ hl] at hf
      exact ht hf.2
  exact ⟨C,he ▸ hp'⟩

end Ready
end Chroma.QuadSheet
end

/- QuadAttach -/
section
/-! A table for the opposite shore can have repeated attachment vertices.
The two outside colours at a repeated vertex are tested together. -/
namespace Chroma.QuadSheet
open Finset

def Attached (t : Table) (b : Fin 4 → ℕ) (p : Border 4) (c : ℕ → Hue) : Prop :=
  (∀ i, p.Accepts i (c (b i))) ∧
    ∀ j < t.length, c j ∉ (typed t j).image c ∧
      ((typed t j).image c ∪
        (univ.filter fun i => b i = j).image (fun i => (p i).1)).card = 2

def pairTips : Fin 4 → ℕ := ![0,0,1,1]

def pairExtra (n : ℕ) (a : Fin 4 → ℕ) (i : ℕ) :=
  House.pin i (a 0) n ++ House.pin i (a 1) n ++
    House.pin i (a 2) (n+1) ++ House.pin i (a 3) (n+1)

def pairRest (n : ℕ) (a : Fin 4 → ℕ) : Table := [[n+1,a 0,a 1],[n,a 2,a 3]]

def pairWhole (s : Table) (a : Fin 4 → ℕ) : Table :=
  House.patch s (pairExtra s.length a) (pairRest s.length a)

end Chroma.QuadSheet
end

/- QuadAnswer -/
section
/-! A small shore gives one colouring and four sets of permitted outer
colours. At a vertex with two outer edges the two sets are checked
jointly against the single internal colour. -/
namespace Chroma.QuadSheet.Join
open Finset

def allows (w : ℕ) (i : Fin 4) (a : ℕ) : Bool :=
  (w >>> (12 + 4*i.val + a)) % 2 == 1

def each (w : ℕ) (i : Fin 4) (f : ℕ → Bool) :=
  everyIndex (fun a => !allows w i a || f a) 4

private theorem each_ok {w : ℕ} {i : Fin 4} {f : ℕ → Bool} (h : each w i f = true)
    {a : Hue} (ha : allows w i a.val = true) : f a.val = true := by
  have hr := (everyIndex_iff _ _).mp h a.val a.isLt
  simpa only [ha,Bool.not_true,Bool.false_or] using hr

def incident (b : Fin 4 → ℕ) (j : ℕ) :=
  ([0,1,2,3] : List (Fin 4)).filter fun i => b i == j

private theorem incident_eq (b : Fin 4 → ℕ) (j : ℕ) :
    (incident b j).toFinset = univ.filter fun i => b i = j := by
  ext i
  fin_cases i <;> simp [incident]

def checkRow (w : ℕ) (j : ℕ) : List ℕ → List (Fin 4) → Bool
  | [a,b,d], [] =>
      bitPair w j != bitPair w a && bitPair w j != bitPair w b &&
        bitPair w j != bitPair w d && mixB (bitPair w a) (bitPair w b) (bitPair w d)
  | [a,b], [i] =>
      bitPair w j != bitPair w a && bitPair w j != bitPair w b &&
        each w i (mixB (bitPair w a) (bitPair w b))
  | [a], [i,k] =>
      bitPair w j != bitPair w a && each w i (fun u => each w k (mixB (bitPair w a) u))
  | _, _ => false

private theorem row_ok {w j : ℕ} {r : List ℕ} {s : List (Fin 4)}
    {p : Border 4} (hp : ∀ i, allows w i (p i).1.val = true)
    (h : checkRow w j r s = true) :
    pickHue w j ∉ r.toFinset.image (pickHue w) ∧
    (r.toFinset.image (pickHue w) ∪ s.toFinset.image (fun i => (p i).1)).card = 2 := by
  have ne {x : ℕ} (ha : bitPair w j ≠ bitPair w x) :
      pickHue w j ≠ pickHue w x := fun he => ha (congrArg Fin.val he)
  match r, s with
  | [a,b,d], [] =>
    simp only [checkRow,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨⟨⟨ha,hb⟩,hd⟩,ht⟩ := h
    exact ⟨by simp [ne ha,ne hb,ne hd],by simpa using
      (mixB_iff (pickHue w a) (pickHue w b) (pickHue w d)).mp ht⟩
  | [a,b], [i] =>
    simp only [checkRow,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨⟨ha,hb⟩,ht⟩ := h
    exact ⟨by simp [ne ha,ne hb],by simpa using
      (mixB_iff (pickHue w a) (pickHue w b) (p i).1).mp (each_ok ht (hp i))⟩
  | [a], [i,k] =>
    simp only [checkRow,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨ha,ht⟩ := h
    exact ⟨by simp [ne ha],by simpa [insert_comm] using
      (mixB_iff (pickHue w a) (p i).1 (p k).1).mp (each_ok (each_ok ht (hp i)) (hp k))⟩
  | [], _ | _ :: _ :: _ :: _ :: _, _ | [_,_,_], _ :: _ | [_,_], [] | [_,_], _ :: _ :: _
  | [_], [] | [_], [_] | [_], _ :: _ :: _ :: _ => simp [checkRow] at h

structure Source where
  s : Table
  b : Fin 4 → ℕ
  answers : List ℕ

def Source.valid (t : Source) : Bool :=
  t.answers.all fun w => PaintTest.rows (fun j r => checkRow w j r (incident t.b j)) 0 t.s

def Source.accept (t : Source) (i : Fin 4) (x w : ℕ) : Bool :=
  let a := bitPair w (t.b i)
  a != x % 4 && a != x/4 && allows w i (x % 4)

def value (u : Hue × Hue) : ℕ := u.1.val + 4*u.2.val

theorem Source.attached {t : Source} {p : Border 4} {w : ℕ}
    (ht : t.valid = true) (hw : w ∈ t.answers)
    (hp : ∀ i, t.accept i (value (p i)) w = true) : Attached t.s t.b p (pickHue w) := by
  have ok (i : Fin 4) : p.Accepts i (pickHue w (t.b i)) ∧ allows w i (p i).1.val = true := by
    have ha := hp i
    simp only [accept,value,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (p i).1.isLt,
      Nat.add_mul_div_left _ _ (show 0 < 4 by decide),Nat.div_eq_of_lt (p i).1.isLt,
      zero_add,Bool.and_eq_true,bne_iff_ne] at ha
    exact ⟨⟨fun e => ha.1.1 (congrArg Fin.val e),fun e => ha.1.2 (congrArg Fin.val e)⟩,ha.2⟩
  refine ⟨fun i => (ok i).1,fun j hj => ?_⟩
  have hr := PaintTest.rows_sound (s := t.s) (p := fun k r => checkRow w k r (incident t.b k))
    (k := 0) (List.all_eq_true.mp ht w hw) j hj
  rw [Nat.zero_add] at hr
  rw [← incident_eq]
  exact row_ok (fun i => (ok i).2) hr

end Chroma.QuadSheet.Join
end

/- QuadAnswers -/
section
/-! Small shores in the order edge, square, triangle with pendant edge,
then the four six-vertex rows. A response uses the low 12 bits for
colours and the next four nibbles for permitted outer colours. -/
namespace Chroma.QuadSheet.Join

def source : ℕ → Source
  | 0 => ⟨House.pp, pairTips, [
      79974403, 22614030, 147361794, 205803523, 39989250, 26415111, 26546187,
      40439822, 44183555, 44371979, 22220806, 79835139, 44322819, 40407042,
      209915910, 79892487, 210276354, 103354382, 102903810, 147001350, 205721607,
      209858562, 85528590, 170151939, 205664259, 170201099, 152129547, 170012675,
      103321602]⟩
  | 1 => ⟨House.square, squareTips, [
      211570791, 163954845, 207392886, 97108185, 106123323, 55988403, 90517710,
      87384300, 205271079, 63160461, 164188231, 211128349, 94146769, 156876916,
      205271154, 63160536, 104149047, 56840397, 87437427, 55795932, 96833606,
      207179801, 157044881, 93700196, 90398843, 56975543, 106311902, 104222957,
      205271139, 205271094, 63160521, 63160476, 171520038, 61051017, 154808418,
      60006552, 162082955, 177442862, 60461282, 154771640, 177877147, 161718382,
      61448422, 171610297]⟩
  | 2 => ⟨House.pt, ptTips, [
      206655547, 96800971, 163889292, 211566636, 96555211, 206901307, 97042632,
      207388728, 156520627, 60113107, 154484851, 59912403, 171327540, 60895431,
      171118647, 61104324, 93606115, 154345587, 57188484, 104497188, 210866222,
      164171918, 87654497, 56197265, 57032836, 171483188, 61505732, 104095780,
      207949947, 113578203, 163680398, 211357742, 156582067, 154701937, 210935852,
      164241548, 111227110, 60330193, 174264502, 113332443, 156381362, 174141623,
      61018311, 93466850, 174141622, 212406382, 154763377, 60391633, 87314529,
      55857297, 87375969, 55918737, 56909956, 170995767, 111349990, 206725176]⟩
  | 3 => ⟨(table 6 (number 6 736407993895854261762807337472138274934577)), (ports 6 736407993895854261762807337472138274934577), [
      63725127, 206815677, 211169467, 104635918, 163801651, 57265324, 205149963,
      157652286, 87410168, 156670269, 110713959, 97271379, 211574875, 157718846,
      207865020, 63729171, 114048519, 110718059, 104251641, 63285492, 57424707,
      63323970, 204693996, 110705819, 204903950, 61038497, 63740742, 210997689,
      156654029, 106517351, 171287166, 154954587, 113480177, 174674851, 56384327,
      173449342, 93940827, 61496739, 208221011]⟩
  | 4 => ⟨(table 6 (number 6 14717039884010874166982370070353)), (ports 6 14717039884010874166982370070353), [
      207180347, 157046963, 163957644, 211129134, 97111752, 94149858, 171520311,
      154809459, 204711036, 54308148, 212243278, 63741634, 106155577, 214127307,
      89550396, 104149286, 63724419, 214143886, 56019133, 97277847, 177443629,
      60464353, 111975874, 87467134, 93935383, 53828733, 104033404, 174862727,
      208287299, 207181335, 178598343, 95041347, 106140221, 54303857]⟩
  | 5 => ⟨(table 6 (number 6 881788832343580120084716365403523929225768770)), (ports 6 881788832343580120084716365403523929225768770), [
      89734542, 89366061, 89574541, 214119139, 171724975, 61198240, 97139795,
      206807900, 89943340, 214275846, 171295660, 61627555, 214119346, 214521351,
      207237215, 96710480, 89537630, 178479827, 178664306, 89353820, 160852171,
      54316316, 89376557, 89378597, 107630703, 54091341, 89931143, 174430990,
      160652089, 111762955, 107327376, 89929103, 163801680, 211169370, 53894317,
      89732647, 53914702, 53833132, 54159435, 179081682, 57448690, 178897521,
      107204448, 107623011, 163985490, 87738105, 212030985, 154953135, 107633763,
      107193234, 212153610, 180697350, 60215205, 160679481, 180574725]⟩
  | _ => ⟨(table 6 (number 6 237631887946919436795446829380130914114)), (ports 6 237631887946919436795446829380130914114), [
      207180431, 157046831, 96837506, 93703976, 97083011, 94133291, 206934926,
      156617516, 171520335, 61054785, 60439575, 154380060, 57436515, 208024734,
      104252265, 113471124, 162092739, 164182467, 154965054, 60595254, 104149322,
      56842817, 207209148, 177811911, 164023265]⟩

theorem valid : ∀ j : Fin 7, (source j.val).valid = true := by decide +kernel

theorem of_six {ys : List ℕ} {y : ℕ} (hs : ys ∈ blocks 6) (hy : y ∈ ys) :
    ∃ j < 7, 3 ≤ j ∧ (source j).s = table 6 (number 6 y) ∧ (source j).b = ports 6 y := by
  simp only [blocks,List.mem_singleton] at hs
  subst ys
  simp only [b6x0,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl
  · exact ⟨3,by decide,by decide,rfl,rfl⟩
  · exact ⟨4,by decide,by decide,rfl,rfl⟩
  · exact ⟨5,by decide,by decide,rfl,rfl⟩
  · exact ⟨6,by decide,by decide,rfl,rfl⟩

end Chroma.QuadSheet.Join
end

/- QuadInstall -/
section
/-! The left shore has four distinct ports, each losing one neighbour.
The four endpoints on the right need not be distinct. -/
namespace Chroma
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {f g : ℕ → V} {a b : Fin 4 → ℕ} {s t : Table}

theorem QuadSheet.Ready.shore {n k : ℕ} (r : Ready n k a)
    (h : (G.restrict S).Models (table n k) f) (σ : Equiv.Perm (Fin 4))
    {d : Fin 4 → V} (hd : ∀ i, d i ∉ S) (he : ∀ i, d i ∈ G.nb (f (a (σ i)))) :
    G.Shore (G.restrict S) ((f ∘ a) ∘ σ) d := by
  refine ⟨inter_subset_left,fun i => (r.named h).2 (σ i),
    fun i hi => hd i (mem_inter.mp hi).2,fun i => r.double h (σ i),?_,?_⟩
  · intro i
    have hn : d i ∉ (G.restrict S).nb ((f ∘ a) (σ i)) :=
      fun e => hd i (G.restrict_mem.mp e).2.2
    symm
    refine eq_of_subset_of_card_le
      (insert_subset (he i) (G.restrict_sub S _)) ?_
    rw [Function.comp_apply,card_insert_of_notMem hn,r.double h]
    exact G.bound _
  · intro x hx hn
    refine (G.restrict_full (r.full h x hx ?_)).symm
    intro i
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hn (σ.symm i)

namespace Frame.Shore
variable {u d : Fin 4 → V}

theorem across (h : G.Shore (G.restrict S) u d)
    {x y : V} (hx : x ∈ (G.restrict S).verts) (he : y ∈ G.nb x) (hy : y ∉ S) :
    ∃ i, x = u i ∧ y = d i := by
  have hn : y ∉ (G.restrict S).nb x := fun e => hy (G.restrict_mem.mp e).2.2
  by_cases hm : ∃ i, x = u i
  · obtain ⟨i,rfl⟩ := hm
    rw [h.port_nb,mem_insert] at he
    exact ⟨i,rfl,he.resolve_right hn⟩
  rw [h.nb_else hx (not_exists.mp hm)] at he
  exact (hn he).elim

theorem attached_nb (h : G.Shore (G.restrict S) u (g ∘ b))
    (m : (G.restrict (G.verts \ S)).Models t g) (hb : ∀ i, b i < t.length)
    (j : ℕ) (hj : j < t.length) :
    G.nb (g j) = (typed t j).image g ∪ (univ.filter fun i => b i = j).image u := by
  have hjv : g j ∈ (G.restrict (G.verts \ S)).verts := by
    rw [m.verts]
    exact mem_image_of_mem g (mem_range.mpr hj)
  obtain ⟨hjg,hjn⟩ := mem_inter.mp hjv
  rw [← m.nb j hj,G.restrict_nb hjn]
  ext x
  rw [mem_union,mem_inter,mem_image]
  constructor
  · intro he
    by_cases hx : x ∈ S
    · obtain ⟨i,rfl,hi⟩ := h.across (mem_inter.mpr ⟨G.sub he,hx⟩)
        (G.symm he) (mem_sdiff.mp hjn).2
      have hbi : b i = j := m.inj (mem_range.mpr (hb i)) (mem_range.mpr hj) hi.symm
      exact .inr ⟨i,mem_filter.mpr ⟨mem_univ _,hbi⟩, rfl⟩
    exact .inl ⟨he,mem_sdiff.mpr ⟨G.sub he,hx⟩⟩
  · rintro (⟨he,_⟩ | ⟨i,hi,rfl⟩)
    · exact he
    rw [← (mem_filter.mp hi).2]
    apply G.symm
    rw [h.port_nb]
    exact mem_insert_self _ _

theorem paint_of_attached (h : G.Shore (G.restrict S) u (g ∘ b))
    (m : (G.restrict (G.verts \ S)).Models t g) (hw : WellFormed t)
    (hb : ∀ i, b i < t.length) {p : Border 4} {c : ℕ → Hue}
    (ho : (G.restrict S).Offers u p) (ha : QuadSheet.Attached t b p c) :
    G.Paint := by
  classical
  obtain ⟨l,hl⟩ := ho
  let r := Function.invFunOn g (↑(range t.length) : Set ℕ)
  let k := fun x => if x ∈ S then l x else c (r x)
  have left (x : V) (hx : x ∈ (G.restrict S).verts) : k x = l x :=
    ite_eq_left (mem_inter.mp hx).2
  have right (j : ℕ) (hj : j < t.length) : k (g j) = c j := by
    have hv : g j ∈ (G.restrict (G.verts \ S)).verts := by
      rw [m.verts]
      exact mem_image_of_mem g (mem_range.mpr hj)
    exact (ite_eq_right (mem_sdiff.mp (mem_inter.mp hv).2).2).trans
      (congrArg c (m.inj.leftInvOn_invFunOn (mem_range.mpr hj)))
  have good := h.install hl left (fun i => by
    rw [Function.comp_apply,right _ (hb i)]
    exact ha.1 i)
  have outside (j : ℕ) (hj : j < t.length) :
      k (g j) ∉ (G.nb (g j)).image k ∧ ((G.nb (g j)).image k).card = 2 := by
    have old : (typed t j).image (k ∘ g) = (typed t j).image c :=
      image_congr fun i hi => right i (mem_range.mp (hw j hj hi))
    have hp : k ∘ u = fun i => (p i).1 :=
      funext fun i => (left _ (h.left i)).trans (hl.hue i)
    rw [h.attached_nb m hb j hj,image_union,image_image,image_image,old,hp,right _ hj]
    refine ⟨?_,(ha.2 j hj).2⟩
    rw [mem_union,mem_image (f := fun i => (p i).1)]
    rintro (he | ⟨i,hi,he⟩)
    · exact (ha.2 j hj).1 he
    rw [← (mem_filter.mp hi).2] at he
    exact (ha.1 i).1 he.symm
  have out (x : V) (hx : x ∈ G.verts) (hn : x ∉ S) :
      k x ∉ (G.nb x).image k ∧ ((G.nb x).image k).card = 2 := by
    have hv : x ∈ (G.restrict (G.verts \ S)).verts :=
      mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hx,hn⟩⟩
    rw [m.verts] at hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact outside _ (mem_range.mp hj)
  refine ⟨k,?_,?_⟩
  · intro x y he
    by_cases hx : x ∈ S
    · exact (good x (mem_inter.mpr ⟨G.src he,hx⟩)).2 y he
    exact fun e => (out _ (G.src he) hx).1 (mem_image.mpr ⟨y,he,e.symm⟩)
  · intro x hx hd
    by_cases hs : x ∈ S
    · have hlc := (good x (mem_inter.mpr ⟨hx,hs⟩)).1
      rwa [Local,ite_eq_left hd] at hlc
    exact (out _ hx hs).2

end Frame.Shore
end Chroma
end

/- QuadPairPatch -/
section
/-! Recover the original graph table for the exceptional edge attachments. -/
namespace Chroma
open Finset House QuadSheet
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {s : Table} {f g : ℕ → V} {a : Fin 4 → ℕ}

private theorem pair_mem {n i : ℕ} {z : V} :
    z ∈ (pairExtra n a i).toFinset.image (joined n f g) ↔
      ∃ j, i = a j ∧ z = (g ∘ pairTips) j := by
  simp only [pairExtra,List.toFinset_append,image_union,mem_union,mem_pin,
    joined_at,joined_new]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨j,hj⟩
    fin_cases j
    · exact .inl (.inl (.inl hj))
    · exact .inl (.inl (.inr hj))
    · exact .inl (.inr hj)
    · exact .inr hj

namespace Frame.Shore

private theorem pair_old (h : G.Shore (G.restrict S) (f ∘ a) (g ∘ pairTips))
    (m : (G.restrict S).Models s f) (ha : ∀ i, a i < s.length)
    (i : ℕ) (hi : i < s.length) :
    G.nb (f i) = (G.restrict S).nb (f i) ∪
      (pairExtra s.length a i).toFinset.image (joined s.length f g) := by
  have hv : f i ∈ (G.restrict S).verts := by
    rw [m.verts]
    exact mem_image_of_mem _ (mem_range.mpr hi)
  ext z
  rw [mem_union,pair_mem]
  constructor
  · intro he
    by_cases hz : z ∈ S
    · exact .inl (G.restrict_mem.mpr ⟨(mem_inter.mp hv).2,he,hz⟩)
    obtain ⟨j,hj,he'⟩ := h.across hv he hz
    exact .inr ⟨j,m.inj (mem_range.mpr hi) (mem_range.mpr (ha j)) hj,he'⟩
  · rintro (he | ⟨j,rfl,rfl⟩)
    · exact G.restrict_sub _ _ he
    change _ ∈ G.nb ((f ∘ a) j)
    rw [h.port_nb]
    exact mem_insert_self _ _

theorem pair_whole (h : G.Shore (G.restrict S) (f ∘ a) (g ∘ pairTips))
    (hs : S ⊆ G.verts) (m : (G.restrict S).Models s f)
    (mw : WellFormed s) (ha : ∀ i, a i < s.length)
    (m' : (G.restrict (G.verts \ S)).Models pp g)
    (hx : G.nb (g 0) = {g 1,f (a 0),f (a 1)})
    (hy : G.nb (g 1) = {g 0,f (a 2),f (a 3)}) :
    G.Has (pairWhole s a) := by
  have hr : (range pp.length).image g = G.verts \ S :=
    m'.verts.symm.trans (G.restrict_verts sdiff_subset)
  have hn : (G.verts \ S).card = 2 := by
    rw [← hr,card_image_of_injOn m'.inj,card_range]
    rfl
  have hl : S.card = s.length := by
    rw [← G.restrict_verts hs]
    exact Has.verts_card ⟨f,m⟩
  refine ⟨_,patch_model m mw ?_ ?_ (h.pair_old m ha) ?_⟩
  · rw [G.restrict_verts hs,show (pairRest s.length a).length = pp.length by rfl,
      hr,union_sdiff_of_subset hs]
  · change G.verts.card = s.length + 2
    have := card_sdiff_add_card_eq_card hs
    omega
  intro j hj
  change j < 2 at hj
  interval_cases j
  · rw [hx]
    simp [typed,pairRest,joined_new,joined_old (ha _)]
  · rw [hy]
    simp [typed,pairRest,joined_at,joined_old (ha _)]

end Frame.Shore
end Chroma
end

/- QuadIso -/
section
/-! Exceptional two-vertex attachments. The four ports are in the book's
order. A hexadecimal digit maps a vertex of the obstruction to its label
in the completed shore, with the first vertex in the low digit. -/
namespace Chroma.QuadSheet
open Finset

private def pairOrder (i : ℕ) : Fin 4 → Fin 4 :=
  ![0,⟨i % 4,Nat.mod_lt _ (by decide)⟩,if i = 1 then 2 else 1,if i = 3 then 2 else 3]

private theorem pairOrder_eq (σ : Equiv.Perm (Fin 4)) (h0 : σ 0 = 0) (hlt : σ 2 < σ 3) :
    ⇑σ = pairOrder (σ 1).val := by
  have order : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b < c →
      a = pairOrder a.val 1 ∧ b = pairOrder a.val 2 ∧ c = pairOrder a.val 3 := by
    decide +kernel
  have ne (i : Fin 4) (hi : i ≠ 0) : σ i ≠ 0 :=
    fun h => hi (σ.injective (h.trans h0.symm))
  obtain ⟨ha,hb,hc⟩ := order (σ 1) (σ 2) (σ 3)
    (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) hlt
  funext i
  fin_cases i
  · exact h0
  · exact ha
  · exact hb
  · exact hc

private def pairTable (n x i : ℕ) : Table :=
  pairWhole (table n (number n x)) (ports n x ∘ pairOrder i)

private abbrev PairIso (s t : Table) (p : ℕ → ℕ) : Prop :=
  s.length = t.length ∧ (range t.length).image p = range s.length ∧
    ∀ j < t.length, p j < s.length ∧ typed s (p j) = (typed t j).image p

private theorem pairIso_has {V : Type} [DecidableEq V] {G : Frame V} {s t : Table}
    {p : ℕ → ℕ} (hp : PairIso s t p) (h : G.Has s) : G.Has t := by
  obtain ⟨f,hf⟩ := h
  have hv : G.verts = (range t.length).image (f ∘ p) := by
    rw [← image_image,hp.2.1,hf.verts]
  refine ⟨_,hv,card_image_iff.mp ?_,?_⟩
  · rw [← hv,hf.verts,card_image_of_injOn hf.inj,card_range,card_range,hp.1]
  · intro j hj
    obtain ⟨hb,he⟩ := hp.2.2 j hj
    rw [Function.comp_apply,hf.nb _ hb,he,image_image]

private theorem pairEx_iso {n x i : ℕ} (he : pairEx n x i = true) :
    ∃ t ∈ badEight, ∃ z : ℕ, PairIso (pairTable n x i) t (digit z) := by
  simp only [pairEx,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at he
  rcases he with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h) <;> rcases h with ⟨⟨rfl,rfl⟩,rfl⟩
  · exact ⟨tenB,by decide,0x4618597023,by decide +kernel⟩
  · exact ⟨tenA,by decide,0x7256389401,by decide +kernel⟩
  · exact ⟨tenA,by decide,0x8253904716,by decide +kernel⟩
  · exact ⟨tenB,by decide,0x9687135042,by decide +kernel⟩
  · exact ⟨tenA,by decide,0x2478956013,by decide +kernel⟩
  · exact ⟨tenB,by decide,0x6451297380,by decide +kernel⟩
  · exact ⟨petersenSeven,by decide,0x8129dac4675b30,by decide +kernel⟩
  · exact ⟨petersenSeven,by decide,0x45963b027a81dc,by decide +kernel⟩
  · exact ⟨petersenSeven,by decide,0xc628715db4a930,by decide +kernel⟩

theorem pairEx_sound {V : Type} [DecidableEq V] {n x : ℕ}
    (σ : Equiv.Perm (Fin 4)) (h0 : σ 0 = 0) (hlt : σ 2 < σ 3)
    (he : pairEx n x (σ 1).val = true) (G : Frame V)
    (h : G.Has (pairWhole (table n (number n x)) (ports n x ∘ σ))) : G.Exceptional := by
  obtain ⟨t,ht,z,hz⟩ := pairEx_iso he
  rw [pairOrder_eq σ h0 hlt] at h
  exact ⟨t,ht,pairIso_has hz h⟩

end Chroma.QuadSheet
end
