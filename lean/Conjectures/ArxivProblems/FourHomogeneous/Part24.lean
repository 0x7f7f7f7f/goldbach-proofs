import Conjectures.ArxivProblems.FourHomogeneous.Part03
import Conjectures.ArxivProblems.FourHomogeneous.Part05
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part08
import Conjectures.ArxivProblems.FourHomogeneous.Part09
import Conjectures.ArxivProblems.FourHomogeneous.Part11
import Conjectures.ArxivProblems.FourHomogeneous.Part13
import Conjectures.ArxivProblems.FourHomogeneous.Part15
import Conjectures.ArxivProblems.FourHomogeneous.Part16
import Conjectures.ArxivProblems.FourHomogeneous.Part17
import Conjectures.ArxivProblems.FourHomogeneous.Part19
import Conjectures.ArxivProblems.FourHomogeneous.Part21

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- ChannelEnds -/
section
/-! The two channels have different outgoing edges at the deleted
port. On a nonsingleton root their inner endpoints are also distinct. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S U D E : Finset V} {x y a b i j u v c d : V}

namespace Routes.Tagged
variable (ht : R.Tagged S U x y i u D)
include ht

theorem bare_head (hx : x ∈ G.joints) (hi : i ∈ G.nb x) (hd : D = ∅)
    (hr : G.DirectTo u x D) : i = u := by
  have he := (ht.target.resolve_right (fun e => notMem_empty _ (hd ▸ e.1))).2
  have p := R.arm hx hi
  rw [he] at p
  have hl := List.reverse_eq_nil_iff.mp (hr (mem_insert_self x D) p.reverse)
  have hh := R.head hx hi
  rw [hl,List.headD_nil,he] at hh
  exact hh.symm

private theorem label (hx : x ∈ G.joints) (hi : i ∈ G.nb x) :
    ∃ c ∈ G.nb u, (R.dst u c = x ∧ R.back u c = i) ∨ R.dst u c ∈ D := by
  rcases ht.channel with ⟨hd,_⟩|⟨p,q,L,M,hc,_,hq,_⟩
  · have he := (ht.target.resolve_right (fun e => notMem_empty _ (hd ▸ e.1))).2
    rw [← he]
    exact ⟨_,R.back_mem hx hi,.inl ⟨(R.undo hx hi).1,R.back_back hx hi⟩⟩
  · exact ⟨_,hq.reverse.head_mem,.inr (by rw [(R.of_arm hq.reverse).1]; exact hc.right)⟩

theorem exit (hc : R.TwoCut S x y a b) (hi : i ∈ G.nb x) (hu : x ∉ U)
    (hd : Disjoint U D) (he : R.zone (U ∩ S) = U) :
    ∃ c ∈ (G.restrict (R.zone S)).nb u, c ∉ U ∧
      ((R.dst u c = x ∧ R.back u c = i) ∨ R.dst u c ∈ D) := by
  obtain ⟨c,hc',h⟩ := ht.label (hc.sub hc.left) hi
  have hm := (mem_inter.mp ht.port).2
  have hz : R.dst u c ∈ S := h.elim (fun e => e.1.symm ▸ hc.left) (fun e => ht.sub e)
  have hn : R.dst u c ∉ U := h.elim (fun e ha => hu (e.1 ▸ ha))
    (fun e ha => disjoint_left.mp hd ha e)
  refine ⟨c,G.restrict_mem.mpr ⟨R.zone_in hm,hc',(R.zone_touch hc.sub hm hc').mpr hz⟩,?_,h⟩
  intro hcu
  have hz' := (R.zone_touch (inter_subset_right.trans hc.sub) ht.port hc').mp
    (by rwa [he])
  exact hn (mem_inter.mp hz').1

end Routes.Tagged

private theorem one_exit (hu : u ∈ U)
    (hdeg : 2 ≤ ((G.restrict U).nb u).card)
    (hc : c ∈ G.nb u) (hd : d ∈ G.nb u) (hc' : c ∉ U) (hd' : d ∉ U) : c = d := by
  by_contra h
  have hs : ({c,d} : Finset V) ⊆ G.nb u \ U :=
    insert_subset (mem_sdiff.mpr ⟨hc,hc'⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hd,hd'⟩))
  have hle := card_le_card hs
  rw [card_pair h] at hle
  have := card_sdiff_add_card_inter (G.nb u) U
  have := G.bound u
  rw [G.restrict_nb hu] at hdeg
  omega

namespace Routes.TwoCut
variable (hc : R.TwoCut S x y a b)
include hc

private theorem distinct_from_port (hu : (G.restrict ((R.zone S).erase x)).Block U)
    (hn : 1 < U.card) (hy : y ∈ U)
    (h : c ∈ (G.restrict (R.zone S)).nb u) (he : c ∉ U) : u ≠ y := by
  rintro rfl
  have hs : U ⊆ R.zone S := (hu.2.1.trans inter_subset_right).trans (erase_subset _ _)
  have hd := hu.inside_degree hn hy
  rw [← G.restrict_restrict hs] at hd
  have eq := eq_of_subset_of_card_le ((G.restrict (R.zone S)).restrict_sub U u)
    (hc.swap.port_card.le.trans hd)
  exact he ((G.restrict (R.zone S)).restrict_mem.mp (eq.symm ▸ h)).2.2

theorem distinct_roots (hu : (G.restrict ((R.zone S).erase x)).Block U) (hn : 1 < U.card)
    (hy : y ∈ U) (he : R.zone (U ∩ S) = U)
    (hi : i ∈ G.nb x) (hj : j ∈ G.nb x) (hne : i ≠ j)
    (hp : R.Tagged S U x y i u D) (hq : R.Tagged S U x y j v E) : [u,v,y].Nodup := by
  have hd := hp.disjoint hu hy
  have hd' := hq.disjoint hu hy
  obtain ⟨c,hc',hco,hce⟩ := hp.exit hc hi (hc.block_not_first hu) hd he
  obtain ⟨d,hd'',hdo,hde⟩ := hq.exit hc hj (hc.block_not_first hu) hd' he
  have huy := hc.distinct_from_port hu hn hy hc' hco
  have hvy := hc.distinct_from_port hu hn hy hd'' hdo
  have huv : u ≠ v := by
    rintro rfl
    have hs : U ⊆ R.zone S := (hu.2.1.trans inter_subset_right).trans (erase_subset _ _)
    have hm := hu.inside_degree hn (mem_inter.mp hp.port).1
    rw [← G.restrict_restrict hs] at hm
    obtain rfl := one_exit (mem_inter.mp hp.port).1 hm hc' hd'' hco hdo
    rcases hce with ⟨e,h₁⟩|h₁ <;> rcases hde with ⟨f,h₂⟩|h₂
    · exact hne (h₁.symm.trans h₂)
    · exact hq.outside (e ▸ h₂)
    · exact hp.outside (f ▸ h₁)
    · exact disjoint_left.mp (hp.apart hq (hc.sub hc.left) hi hj hne) h₁ h₂
  simp [huv,huy,hvy]

end Routes.TwoCut
end Chroma.Frame
end

/- ChannelUnion -/
section
/-! The two internal neighbours of the first port select all remaining
joints outside the root block. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S U D E : Finset V} {x y a b i j u v : V}

namespace CutBad

variable (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
include h kc hc

theorem channel_cover (hu : (G.restrict ((R.zone S).erase x)).Block U) (hy : y ∈ U)
    (he : (G.restrict (R.zone S)).nb x = {i,j})
    (hp : R.Tagged S U x y i u D) (hq : R.Tagged S U x y j v E) :
    S = insert x ((U ∩ S) ∪ D ∪ E) := by
  refine Subset.antisymm ?_ (insert_subset hc.left
    (union_subset (union_subset inter_subset_right hp.sub) hq.sub))
  intro z hz
  rw [mem_insert,mem_union,mem_union]
  by_cases hzx : z = x
  · exact .inl hzx
  by_cases hzu : z ∈ U
  · exact .inr (.inl (.inl (mem_inter.mpr ⟨hzu,hz⟩)))
  have hm : z ∈ (G.restrict ((R.zone S).erase x)).verts :=
    mem_inter.mpr ⟨(mem_filter.mp (hc.sub hz)).1,mem_erase.mpr ⟨hzx,R.zone_in hz⟩⟩
  obtain ⟨T,⟨ht,hzt⟩,_⟩ := (G.restrict ((R.zone S).erase x)).unique_block hm
  have hty : y ∉ T := fun e => hzu (ht.eq_of_mem hu e hy ▸ hzt)
  have hm' := mem_inter.mpr ⟨hzt,hz⟩
  obtain ⟨p,q,c,d,hd,hx,_⟩ := h.block_links kc hc hu hy ht hty ⟨z,hm'⟩
  have ht' := R.back_mem (hd.sub hd.left) hd.first
  have hd' := (R.undo (hd.sub hd.left) hd.first).1
  rw [hx] at ht' hd'
  have hb : R.back p c ∈ (G.restrict (R.zone S)).nb x :=
    G.restrict_mem.mpr ⟨R.zone_in hc.left,ht',(R.zone_touch hc.sub hc.left ht').mpr
      (by rw [hd']; exact (mem_inter.mp hd.left).2)⟩
  have hpT : R.dst x (R.back p c) ∈ T := by rw [hd']; exact (mem_inter.mp hd.left).1
  rw [he,mem_insert,mem_singleton] at hb
  rcases hb with e|e
  · rw [e] at hpT
    exact .inr (.inl (.inr (hp.contains hu hy ht hty hpT hm')))
  · rw [e] at hpT
    exact .inr (.inr (hq.contains hu hy ht hty hpT hm'))

variable (hf : (G.restrict (R.zone S)).Filled)
include hf

theorem bridges_at (hu : (G.restrict ((R.zone S).erase x)).Block U) (hy : y ∈ U) :
    ∃ u v D E, R.BridgesAt S U x y u v D E := by
  obtain ⟨i,j,hne,he⟩ := card_eq_two.mp hc.port_card
  have hi : i ∈ (G.restrict (R.zone S)).nb x := by rw [he]; simp
  have hj : j ∈ (G.restrict (R.zone S)).nb x := by rw [he]; simp
  obtain ⟨u,D,hp⟩ := h.channel_at kc hc hf hu hy hi
  obtain ⟨v,E,hq⟩ := h.channel_at kc hc hf hu hy hj
  have hi' := G.restrict_sub _ _ hi
  have hj' := G.restrict_sub _ _ hj
  have hy' := mem_inter.mpr ⟨hy,hc.right⟩
  have hzone := hc.block_zone h.linked (h.shore_linked kc hc) hu ⟨y,hy'⟩
  have hd := hp.disjoint hu hy
  have hd' := hq.disjoint hu hy
  have direct (hn : ¬ (G.restrict U).OddRing) : G.DirectTo u x D ∧ G.DirectTo v x E :=
    ⟨h.direct_to kc hc hf hu hp.port hp.sub hd hn,
      h.direct_to kc hc hf hu hq.port hq.sub hd' hn⟩
  have ends (e : U = {y}) : u = y ∧ v = y :=
    ⟨mem_singleton.mp (e ▸ (mem_inter.mp hp.port).1),
      mem_singleton.mp (e ▸ (mem_inter.mp hq.port).1)⟩
  refine ⟨u,v,D,E,hp.channel,hq.channel,h.channel_cover kc hc hu hy he hp hq,
    hzone,hp.port,hq.port,hy',?_,⟨hd,hd',hp.apart hq (hc.sub hc.left) hi' hj' hne⟩,?_,direct,?_⟩
  · simp only [mem_union,not_or]
    exact ⟨⟨hc.block_not_first hu,hp.outside⟩,hq.outside⟩
  · by_cases hn : 1 < U.card
    · exact .inr (hc.distinct_roots hu hn hy hzone hi' hj' hne hp hq)
    have hu' : U = {y} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hy)
      (by rw [card_singleton]; omega)).symm
    obtain ⟨huy,hvy⟩ := ends hu'
    refine .inl ⟨hu',huy,hvy,?_⟩
    by_contra! h'
    obtain ⟨dp,dq⟩ := direct (by rw [hu']; exact no_single_ring G y)
    have e := hp.bare_head (hc.sub hc.left) hi' h'.1 dp
    have f := hq.bare_head (hc.sub hc.left) hj' h'.2 dq
    exact hne ((e.trans huy).trans (f.trans hvy).symm)
  · intro e
    obtain ⟨huy,hvy⟩ := ends e
    rw [huy,hvy]
    have hx := (h.singleton_swap kc hc hf).mp (e ▸ hu)
    have hm := mem_inter.mpr ⟨mem_singleton_self x,hc.left⟩
    exact ⟨h.direct_to kc hc.swap hf hx hm hp.sub (disjoint_singleton_left.mpr hp.outside)
        (no_single_ring G x),
      h.direct_to kc hc.swap hf hx hm hq.sub (disjoint_singleton_left.mpr hq.outside)
        (no_single_ring G x)⟩

end CutBad
end Chroma.Frame
end

/- OSMergeDef -/
section
namespace Chroma.OS
open Finset

structure Merge where
  l : Tile
  r : Tile
  i : ℕ
  j : ℕ

namespace Merge

def count (a : Merge) := a.l.table.length + a.r.table.length

def row (a : Merge) (k : ℕ) : Finset ℕ :=
  let n := a.l.table.length
  if k < n then
    let s := typed a.l.table k
    if k = a.i then insert (n + a.j) s else s
  else
    let s := (typed a.r.table (k-n)).image (n+·)
    if k-n = a.j then insert a.i s else s

def marked (a : Merge) (k : ℕ) : Prop :=
  if k < a.l.table.length then k ∈ a.l.single else k-a.l.table.length ∈ a.r.single

instance (a : Merge) (k : ℕ) : Decidable (a.marked k) := by
  unfold marked
  infer_instance

def IsCopy (a : Merge) (t : Tile) (p : ℕ → ℕ) : Prop :=
  a.count = t.table.length ∧ perm a.count p ∧
  (∀ i < t.table.length, a.row (p i) = (typed t.table i).image p) ∧
  ∀ i ∈ t.single, a.marked (p i)

instance (a : Merge) (t : Tile) (p : ℕ → ℕ) : Decidable (a.IsCopy t p) := by
  unfold IsCopy
  infer_instance

def fits (a : Merge) (b : ℕ) : Prop := ∃ t ∈ tiles b, ∃ p, a.IsCopy t p

def free (t : Tile) := (List.range t.table.length).filter fun i => (typed t.table i).card < 3

def joins (l r : Tile) : List Merge :=
  (free l).flatMap fun i => ((free r).filter fun j =>
    ¬ (i ∈ l.single ∧ j ∈ r.single)).map fun j => ⟨l,r,i,j⟩

def work (b c : ℕ) : List Merge :=
  (tiles b).flatMap fun l => (tiles c).flatMap (joins l)

def ticket (a : Merge) (b x : ℕ) : Bool :=
  match (tiles b)[x % 32]? with
  | none => false
  | some t => decide (a.IsCopy t (at4 (x / 32)))

def audit (b : ℕ) : List Merge → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | h::t, x::xs => h.ticket b x && audit b t xs

theorem audit_sound {a : Merge} {b : ℕ} {ms : List Merge} {xs : List ℕ}
    (h : audit b ms xs = true) (ha : a ∈ ms) : a.fits b := by
  induction ms generalizing xs with
  | nil => contradiction
  | cons y ys ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [audit,Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl|e
      · have hh := h.1
        unfold ticket at hh
        split at hh
        next => contradiction
        next he => exact ⟨_,List.mem_of_getElem? he,_,of_decide_eq_true hh⟩
      · exact ih h.2 e

end Merge
end Chroma.OS
end

/- OSMergeBook -/
section
namespace Chroma.OS.Merge

private theorem table33 : ∃ xs, audit 4 (work 3 3) xs = true := by
  exact ⟨[
    410113,402433,271873,270433,262753,132193,176570882,174604802,
    141181442,176570402,174604322,141180962,176562242,174596162,141172802],by decide +kernel⟩

private theorem table34 : ∃ xs, audit 5 (work 3 4) xs = true := by
  exact ⟨[
    8798721,6824961,8537601,6563841,2639363,2508803,3397788676,3397658116,
    1680640516,1680509956,3397796354,2892513794,3330949634,2825667074,3397795874,2892513314,
    3330949154,2825666594,3397787714,2892505154,3330940994,2825658434,3397796357,1108125796,
    1108002916,3397795877,1076668516,1076545636,3397787717,541894756,541771876,1163037000198,
    1163003576838,723447071238,723413647878,1163036999718,1163003576358,723447070758,723413647398,1163036991558,
    1163003568198,723447062598,723413639238],by decide +kernel⟩

private theorem table35 : ∃ xs, audit 6 (work 3 5) xs = true := by
  exact ⟨[
    176570881,109716481,144852481,170158081,140782081,42616327,44328968,42355207,
    63527330820,63527200260,26890635785,26892348426,26890374665,10651219,63518697556,10811780110,
    10811649550,63527330829,63527200269,26886450189,26886319629,20954248258575,20954248128015,20952530331861,
    6883904778255,6883904647695,63527338498,46412612098,55407428098,61885661698,54365405698,63527338018,
    46412611618,55407427618,61885661218,54365405218,63527329858,46412603458,55407419458,61885653058,
    54365397058,63527338501,17732249705,17732249706,17728071785,63527338021,17228933225,17228933226,
    17224755305,63527329861,8672553065,8672553066,8668375145,20954246300166,20954212876806,11575252369931,
    11575690805772,11575185523211,20954246299686,20954212876326,11575252369451,11575690805292,11575185522731,20954246291526,
    20954212868166,11575252361291,11575690797132,11575185514571,17723853549,17731865236,17732249709,17220537069,
    17228548756,17228933229,8664156909,8672168596,8672553069,20954248266256,4540600863381,4540601247855,
    4540097931375,20954248265776,4411751844501,4411752228975,4411248912495,20954248257616,2221318523541,2221318908015,
    2220815591535,4538311192816,4537807876336,20953675604178,4540601247856,4540097931376,4409462173936,4408958857456,
    20953675596498,4411752228976,4411248912496,2219028852976,2218525536496,20953675465938,2221318908016,2220815591536,
    6565247454822929,6565247421399569,1162687015227094,2963239523861009,2963239490437649,6565247454822449,6565247421399089,1129701666393814,
    2963239523860529,2963239490437169,6565247454814289,6565247421390929,568950736228054,2963239523852369,2963239490429009],by decide +kernel⟩

private theorem table43 : ∃ xs, audit 5 (work 4 3) xs = true := by
  exact ⟨[
    6561921,4588161,6300801,4327041,1679870594,1679870114,1679861954,1174588034,
    1174587554,1174579394,1613023874,1613023394,1613015234,1107741314,1107740834,1107732674,
    8798723,8675843,3397411877,3365954597,2831180837,3397796356,3366339076,2831565316,
    3397673476,3366216196,2831442436,2825126596,2824996036,1107978436,1107847876,1162931644518,
    1154878580838,1017976498278,1162900187238,1154847123558,1017945040998,1163038966278,1154985902598,1018083820038,
    1163007508998,1154954445318,1018052362758],by decide +kernel⟩

private theorem table44 : ∃ xs, audit 6 (work 4 4) xs = true := by
  exact ⟨[
    63527338499,55442817539,62457790979,54373270019,63527215139,55442694179,62457667619,54373146659,
    63527322179,55442801219,62457774659,54373253699,63527198819,55442677859,62457651299,54373130339,
    26877684901,26878069380,26877946500,18793163941,18793548420,18793425540,25808137381,25808521860,
    25808398980,17723616421,17724000900,17723878020,6880750022886,6880718565606,6880857344646,6880825887366,
    4811112657126,4811081199846,4811219978886,4811188521606,6606945857766,6606914400486,6607053179526,6607021722246,
    4537308492006,4537277034726,4537415813766,4537384356486,63526954021,55442433061,62457406501,54372885541,
    63527338500,55442817540,62457790980,54373270020,63527215620,55442694660,62457668100,54373147140,
    26878069389,26877946509,63527338509,38298599950,37763826190,63527215629,38298477070,37763703310,
    20954216424496,20953681650736,13920777561136,13920242787376,20954216808975,20953682035215,13920777945615,13920243171855,
    20954216686095,20953681912335,13920777822735,13920243048975,20954140944486,18884503578726,20680336779366,18610699413606,
    20954109487206,18884472121446,20680305322086,18610667956326,20954248266246,18884610900486,20680444101126,18610806735366,
    20954216808966,18884579443206,20680412643846,18610775278086,11571718598896,11571718983375,11571718860495,11571183825136,
    11571184209615,11571184086735,4538279735536,4538280120015,4538279997135,4537744961776,4537745346255,4537745223375,
    6565239296403569,6565102394321009,4764678947383409,4764542045300849,6565239264946289,6565102362863729,4764678915926129,4764542013843569,
    6565239403725329,6565102501642769,4764679054705169,4764542152622609,6565239372268049,6565102470185489,4764679023247889,4764542121165329],by decide +kernel⟩

private theorem table53 : ∃ xs, audit 6 (work 5 3) xs = true := by
  exact ⟨[
    140779681,73925281,109061281,134366881,104990881,36039617698,36039617218,36039609058,
    18924891298,18924890818,18924882658,27919707298,27919706818,27919698658,34397940898,34397940418,
    34397932258,26877684898,26877684418,26877676258,176570887,176570888,172392967,36039617701,
    36039617221,36039609061,63527338505,63024022025,54467641865,63527338506,63024022026,54467641866,
    63523160585,63019844105,54463463945,54364734180,54364603620,17728039145,17729751786,17727778025,
    13917371969766,13917371969286,13917371961126,13917338546406,13917338545926,13917338537766,20954248266251,20825399247371,
    18634965926411,20954248266252,20825399247372,18634965926412,20953178718731,20824329699851,18633896378891,176186419,
    63518942349,63015625869,54459245709,63526954036,63023637556,54467257396,63527338509,63024022029,
    54467641869,54372877876,63527338510,63024022030,13917373935856,13917373935376,13917373927216,20954247881781,
    20825398862901,18634965541941,20954248266255,20825399247375,18634965926415,20953744949775,20824895930895,18634462609935,
    54364734189,54364603629,17723853549,17723722989,20951958211216,20823109192336,18632675871376,20951454894736,
    20822605875856,18632172554896,20954248126578,20825399107698,18634965786738,20954248266256,20825399247376,18634965926416,
    20953744949776,20824895930896,18634462609936,18608623452975,18608623322415,18606906836661,4538279972655,4538279842095,
    6564368060321489,6531382711488209,5970631781322449,6564239211302609,6531253862469329,5970502932303569,6565247349467254,6532262000633974,
    5971511070468214,6565247456789009,6532262107955729,5971511177789969,6565118607770129,6532133258936849,5971382328771089],by decide +kernel⟩

theorem complete {b c : ℕ} (hb : 3 ≤ b) (hc : 3 ≤ c) (hu : b+c ≤ 8)
    {a : Merge} (ha : a ∈ work b c) : a.fits (b+c-2) := by
  have h : ∃ xs, audit (b+c-2) (work b c) xs = true := by
    have h : (b = 3 ∧ c = 3) ∨
        (b = 3 ∧ c = 4) ∨
        (b = 3 ∧ c = 5) ∨
        (b = 4 ∧ c = 3) ∨
        (b = 4 ∧ c = 4) ∨
        (b = 5 ∧ c = 3) := by omega
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact table33
    · exact table34
    · exact table35
    · exact table43
    · exact table44
    · exact table53
  obtain ⟨_,he⟩ := h
  exact audit_sound he ha

end Chroma.OS.Merge
end

/- OSMerge -/
section
namespace Chroma.OS.Merge
open Finset

variable {V : Type} [DecidableEq V] {H : Frame V} {X : Finset V} {x y : V}
  {f g : ℕ → V} {i j k b c : ℕ} {l r : Tile}

private theorem endpoint (h : H.Bridge X x y) (m : (H.restrict X).Models l.table f)
    (hw : WellFormed l.table) :
    ∃ i ∈ free l, i < l.table.length ∧ f i = x := by
  have hx : x ∈ (H.restrict X).verts := by rw [H.restrict_verts h.sub]; exact h.src
  rw [m.verts] at hx
  obtain ⟨i,hi,e⟩ := mem_image.mp hx
  replace hi := mem_range.mp hi
  refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,decide_eq_true ?_⟩,hi,e⟩
  have := h.port
  rw [← e,m.nb _ hi,card_image_of_injOn (m.inj.mono (coe_subset.mpr (hw i hi)))] at this
  exact Nat.lt_succ_of_le this

private theorem left_row (h : H.Bridge X (f i) (g j))
    (m : (H.restrict X).Models l.table f) (hw : WellFormed l.table)
    (hi : i < l.table.length) (hk : k < l.table.length) :
    H.nb (link l.table.length f g k) =
      ((Merge.mk l r i j).row k).image (link l.table.length f g) := by
  rw [link_left hk]
  simp only [row,hk,ite_true]
  by_cases ek : k = i
  · subst k
    rw [h.nb_eq,m.nb _ hi,ite_eq_left rfl,image_insert,link_image_left hw hi,link_right]
  · have hm : f k ∈ X := by
      rw [← H.restrict_verts h.sub,m.verts]
      exact mem_image_of_mem _ (mem_range.mpr hk)
    have hn : f k ≠ f i := fun e => ek (m.inj (mem_range.mpr hk) (mem_range.mpr hi) e)
    rw [h.nb_else hm hn,m.nb _ hk,ite_eq_right ek,link_image_left hw hk]

private theorem right_row (h : H.Bridge X (f i) (g j))
    (m : (H.restrict (H.verts \ X)).Models r.table g)
    (hi : i < l.table.length) (hj : j < r.table.length) (hk : k < r.table.length) :
    H.nb (link l.table.length f g (l.table.length+k)) =
      ((Merge.mk l r i j).row (l.table.length+k)).image (link l.table.length f g) := by
  rw [link_right]
  simp only [row,Nat.not_lt.mpr (Nat.le_add_right l.table.length k),ite_false,
    Nat.add_sub_cancel_left]
  by_cases ek : k = j
  · subst k
    rw [h.swap.nb_eq,m.nb _ hj,ite_eq_left rfl,image_insert,link_image_right,link_left hi]
  · have hm : g k ∈ H.verts \ X := by
      rw [← H.restrict_verts h.swap.sub,m.verts]
      exact mem_image_of_mem _ (mem_range.mpr hk)
    have hn : g k ≠ g j := fun e => ek (m.inj (mem_range.mpr hk) (mem_range.mpr hj) e)
    rw [h.swap.nb_else hm hn,m.nb _ hk,ite_eq_right ek,link_image_right]

theorem realize (h : H.Bridge X x y) (no : H.NoAdjacentSingletons)
    (hb : 3 ≤ b) (hc : 3 ≤ c) (hu : b+c ≤ 8)
    (hl : ∃ t ∈ tiles b, Realized (H.restrict X) t)
    (hr : ∃ t ∈ tiles c, Realized (H.restrict (H.verts \ X)) t) :
    ∃ t ∈ tiles (b+c-2), Realized H t := by
  obtain ⟨L,hL,f,mf,sf⟩ := hl
  obtain ⟨U,hU,g,mg,sg⟩ := hr
  have wf := (tile_ok (by omega) hL).1
  have wg := (tile_ok (by omega) hU).1
  obtain ⟨i,ei,hi,rfl⟩ := endpoint h mf wf
  obtain ⟨j,ej,hj,rfl⟩ := endpoint h.swap mg wg
  let a : Merge := ⟨L,U,i,j⟩
  let F := link L.table.length f g
  have hwork : a ∈ work b c := by
    refine List.mem_flatMap.mpr ⟨L,hL,List.mem_flatMap.mpr ⟨U,hU,List.mem_flatMap.mpr
      ⟨i,ei,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨ej,decide_eq_true ?_⟩,rfl⟩⟩⟩⟩
    exact fun e => no (h.block_of_left (sf _ e.1)) (h.swap.block_of_left (sg _ e.2)) h.edge
  obtain ⟨t,ht,p,hn,hp,hrow,hs⟩ := complete hb hc hu hwork
  have hf : Listing H a.count F := link_list h.sub mf mg
  have hf' : Listing H t.table.length (F ∘ p) := hn ▸ hf.reindex hp
  have adj (k : ℕ) (hk : k < a.count) : H.nb (F k) = (a.row k).image F := by
    by_cases e : k < L.table.length
    · exact left_row h mf wf hi e
    · change k < L.table.length + U.table.length at hk
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp e)
      exact right_row h mg hi hj (Nat.lt_of_add_lt_add_left hk)
  refine ⟨t,ht,F ∘ p,⟨hf'.verts,hf'.inj,fun k hk => ?_⟩,fun k hk => ?_⟩
  · rw [Function.comp_apply,adj _ (hp k (hn.symm ▸ hk)).1,hrow k hk,image_image]
  · have he := hs k hk
    change if p k < L.table.length then p k ∈ L.single else p k-L.table.length ∈ U.single at he
    change H.Block {link L.table.length f g (p k)}
    split at he
    next hlt =>
      rw [link_left hlt]
      exact h.block_of_left (sf _ he)
    next hlt =>
      rw [link,ite_eq_right hlt]
      exact h.swap.block_of_left (sg _ he)

end Chroma.OS.Merge
end

/- OSResidue -/
section
namespace Chroma
open Finset

namespace OS
variable {V : Type} [DecidableEq V] {H : Frame V}

/-- Cutting one bridge consumes two free ends. Each smaller side
still has at least three free ends. -/
theorem decompose (hl : H.Linked 1) (hp : H.P3) (hn : H.verts.Nonempty)
    (hu : H.holes ≤ 6) (p : PureBlocks H) : ∃ t ∈ tiles H.holes, Realized H t := by
  revert hp hn hu p
  refine hl.bridge_induction (P := fun M => M.P3 → M.verts.Nonempty → M.holes ≤ 6 →
    PureBlocks M → ∃ t ∈ tiles M.holes, Realized M t) ?_ ?_
  · exact fun _ h _ hn hu p => leaf p h hn hu
  intro M X x y _ h ih jh hp _ hu p
  have hs := M.boundary_compl h.sub
  rw [h.cross_eq_one,← M.holes_restrict h.sub,← M.holes_restrict h.swap.sub] at hs
  have hl : 3 ≤ (M.restrict X).holes := by
    rw [M.holes_restrict h.sub]
    exact hp _ h.ssub ⟨x,h.src⟩
  have hr : 3 ≤ (M.restrict (M.verts \ X)).holes := by
    rw [M.holes_restrict h.swap.sub]
    exact hp _ h.swap.ssub ⟨y,h.dst⟩
  have e := Merge.realize h p.1 hl hr (by omega)
    (ih (hp.restrict h.sub) h.left_nonempty (by omega) (p.left h))
    (jh (hp.restrict h.swap.sub) h.swap.left_nonempty (by omega) (p.left h.swap))
  rwa [show (M.restrict X).holes + (M.restrict (M.verts \ X)).holes - 2 = M.holes by omega] at e

end OS

namespace Frame.Routes.Region
open OS
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D : Finset V}

theorem os_residue (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (hr : ∀ T, (R.skeleton D).Block T → 1 < T.card → (G.restrict (R.zone T)).OddRing) :
    ∃ t ∈ tiles (R.crossing D), ∃ f, (R.skeleton D).Models t.table f := by
  have hp : PureBlocks (R.skeleton D) := by
    constructor
    · intro x y hx hy e
      have ne : ({x} : Finset V) ≠ {y} := by
        simpa only [Ne,singleton_inj] using (R.skeleton D).ne e
      rcases hd.odd_of_adj h kc hx hy ne (mem_singleton_self _) (mem_singleton_self _) e with q|q
      · have := hd.three_of_odd h hx q
        rw [card_singleton] at this
        omega
      · have := hd.three_of_odd h hy q
        rw [card_singleton] at this
        omega
    · intro T ht hn
      have hs : T ⊆ G.joints \ D := ht.2.1.trans inter_subset_right
      rw [skeleton,R.core.restrict_restrict hs,← R.zone_joints h.simple (hs.trans sdiff_subset)]
      exact (hr T ht hn).no_joints
  obtain ⟨hs,hl,hh,hv⟩ := hd.stage h
  obtain ⟨t,ht,f,hf,_⟩ := decompose hl hs (by rw [hv]; exact hd.outside h)
    (by rw [hh]; exact hd.width.2) hp
  exact ⟨t,hh ▸ ht,f,hf⟩

end Frame.Routes.Region
end Chroma
end

/- KCOther -/
section
/-! The other shore of a non-circular block with three exits. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D T S U : Finset V}

structure SpecialThree (R : G.Routes) (D T : Finset V) : Prop where
  region : R.Region D
  node : (R.skeleton D).Block T
  nontrivial : 1 < T.card
  cross : R.crossing T = 3
  nonring : ¬ (G.restrict (R.zone T)).OddRing

namespace SpecialThree
variable (p : SpecialThree R D T)
include p

theorem sub : T ⊆ G.joints \ D := p.node.2.1.trans inter_subset_right

theorem joint : T ⊆ G.joints := p.sub.trans sdiff_subset

theorem far : D ⊆ G.joints \ T := by
  intro x hx
  exact mem_sdiff.mpr ⟨p.region.sub hx,fun e => (mem_sdiff.mp (p.sub e)).2 hx⟩

theorem complement : G.joints \ (G.joints \ T) = T := Finset.sdiff_sdiff_eq_self p.joint

theorem cross_other : R.crossing (G.joints \ T) = 3 :=
  (R.crossing_compl p.joint).trans p.cross

theorem smaller (h : LargeBad R) : T ⊂ (R.skeleton D).verts := by
  refine ⟨p.node.2.1,fun e => ?_⟩
  have he := Subset.antisymm p.node.2.1 e
  rw [(p.region.stage h).2.2.2] at he
  have hf := p.cross
  rw [he,R.crossing_compl p.region.sub] at hf
  have := p.region.width
  omega

theorem next_ring (h : LargeBad R) (kc : G.Below) :
    ∃ U, (R.skeleton D).Block U ∧ U ⊆ G.joints \ T ∧ Disjoint D U ∧
      (G.restrict (R.zone U)).OddRing := by
  have hl := (p.region.stage h).2.1
  obtain ⟨x,hx,y,he,hy⟩ := hl.exists_exit (p.smaller h) p.node.1
  obtain ⟨U,⟨hu,hm⟩,_⟩ := (R.skeleton D).unique_block ((R.skeleton D).sub he)
  have hne : T ≠ U := by rintro rfl; contradiction
  have hU := hu.2.1
  rw [(p.region.stage h).2.2.2] at hU
  have hd := p.node.disjoint hu hne
  exact ⟨U,hu,
    fun a ha => mem_sdiff.mpr ⟨(mem_sdiff.mp (hU ha)).1, fun h' => disjoint_left.mp hd h' ha⟩,
    disjoint_left.mpr fun a ha hb => (mem_sdiff.mp (hU hb)).2 ha,
    (p.region.odd_of_adj h kc p.node hu hne hx hm he).resolve_left p.nonring⟩

theorem direct (h : LargeBad R) (kc : G.Below) {x y : V} {l : List V}
    (q : G.Arm x y l) (hx : x ∈ G.joints \ T) (hy : y ∉ G.joints \ T) : l = [] := by
  have hyT : y ∈ T := by_contra fun he => hy (mem_sdiff.mpr ⟨q.right_joint,he⟩)
  have hz := p.region.direct_of_nonring h kc p.node p.nonring q.reverse hyT (mem_sdiff.mp hx).2
  simpa using hz

theorem mark : ∃ x ∈ G.joints \ T, ∃ y ∈ G.joints \ T, ∃ l, G.Arm x y l ∧ 0 < l.length := by
  obtain ⟨x,hx,y,hy,l,q,he⟩ := p.region.marked
  exact ⟨x,p.far hx,y,p.far hy,l,q,he⟩

theorem portCut (h : LargeBad R) (kc : G.Below) :
    ∃ a b : Fin 3 → V, R.core.PortCut (G.joints \ T) a b ∧ G.PortCut (R.zone (G.joints \ T)) a b :=
  R.three_ports h.stable sdiff_subset (p.region.size.1.trans (card_le_card p.far))
    (by rw [p.complement];exact p.nontrivial) p.cross_other (fun _ _ _ => p.direct h kc)

end SpecialThree

/-- At a five-joint shore divided into two ends of a long arm and a
three-joint block, each end meets the replacement vertex. -/
theorem ThreeCap.touches {H : Frame V} {x y z : V} (cap : G.ThreeCap S z H)
    (hl : G.Linked 3) (hc : G.Cubic) (hu : U ⊆ S)
    (hs : S = {x,y} ∪ U) (hxu : x ∉ U) (hx : x ∈ S) (hu3 : G.cross U = 3) :
    z ∈ H.nb x := by
  have hsub := hu.trans cap.sub
  have hne : 2 ≤ (G.verts \ U).card := by
    have ht := card_le_card (show S \ U ⊆ G.verts \ U from sdiff_subset_sdiff cap.sub (Subset.refl _))
    have hpos : 0 < (S \ U).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,hxu⟩⟩
    have he := card_sdiff_add_card_eq_card hu
    have hn := card_sdiff_add_card_eq_card hsub
    have hlt := card_lt_card (show S ⊂ G.verts from
      ⟨cap.sub, fun e => by
        have : G.cross S = 0 := sum_eq_zero fun a _ =>
          card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr ((G.nb_sub a).trans e))
        have := cap.cut
        omega⟩)
    omega
  have hl1 := hl.three_port_limit hc sdiff_subset hne ((G.cross_compl hsub).trans hu3)
    x (mem_sdiff.mpr ⟨cap.sub hx,hxu⟩)
  apply (cap.rim hx).mpr
  by_contra hn
  have hss : G.nb x ⊆ S := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)
  have sub : G.nb x ⊆ insert y (G.nb x \ (G.verts \ U)) := by
    intro v hv
    have hm := hss hv
    rw [hs,mem_union,mem_insert,mem_singleton] at hm
    rcases hm with (rfl|rfl)|hm
    · exact (G.loop v hv).elim
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hv,fun e => (mem_sdiff.mp e).2 hm⟩)
  have hle := (card_le_card sub).trans (card_insert_le _ _)
  rw [hc x (cap.sub hx)] at hle
  omega

end Chroma.Frame
end

/- KCOrder -/
section
/-! Counting joints in all the blocks after one region move. -/
namespace Chroma.Frame.Routes.Region
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D : Finset V}
  (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
  (he : ∀ T, ¬ SpecialThree R D T)

include hd h

theorem blocks_pos : 0 < (R.skeleton D).blocks.card := by
  apply card_pos.mpr
  apply blocks_nonempty
  rw [(hd.stage h).2.2.2]
  exact hd.outside h

theorem sum_crossing :
    (∑ T ∈ (R.skeleton D).blocks, R.crossing T) =
      R.crossing D + 2 * ((R.skeleton D).blocks.card - 1) := by
  obtain ⟨_,hl,hw,hv⟩ := hd.stage h
  have hn : (R.skeleton D).verts.Nonempty := by rw [hv]; exact hd.outside h
  rw [← hw,← hl.sum_boundary_blocks hn]
  refine sum_congr rfl fun T ht => ?_
  have hs : T ⊆ G.joints \ D := (mem_blocks.mp ht).2.1.trans inter_subset_right
  have hu := hs.trans sdiff_subset
  rw [skeleton,R.core.boundary_restrict hs,h.cubic.boundary hu,R.core_cross h.simple hu]

theorem wide_count :
    ((R.skeleton D).blocks.filter fun T => 4 ≤ R.crossing T).card +
      (R.skeleton D).blocks.card + 2 ≤ R.crossing D := by
  have hs : (∑ T ∈ (R.skeleton D).blocks, ((if 4 ≤ R.crossing T then 1 else 0) + 3)) ≤
      ∑ T ∈ (R.skeleton D).blocks, R.crossing T := by
    refine sum_le_sum fun T ht => ?_
    have := (hd.shore h (mem_blocks.mp ht)).2.1
    split <;> omega
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,sum_const,smul_eq_mul,
    hd.sum_crossing h] at hs
  have := hd.blocks_pos h
  omega

include he in
/-- Once three-exit exceptions have been excluded, every block
containing more joints than exits needs at least four exits. -/
theorem growth_count :
    ((R.skeleton D).blocks.filter fun T => R.crossing T < T.card).card +
      (R.skeleton D).blocks.card + 2 ≤ R.crossing D := by
  apply le_trans _ (hd.wide_count h)
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply card_le_card
  intro T ht
  obtain ⟨ht,hn⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨ht,?_⟩
  replace ht := mem_blocks.mp ht
  have := (hd.shore h ht).2.1
  by_contra hu
  exact he T ⟨hd,ht,by omega,by omega,fun hr => hn.ne (hd.card_of_odd h ht hr).symm⟩

include kc

theorem odd_block (hk : 1 < (R.skeleton D).blocks.card) :
    ∃ T ∈ (R.skeleton D).blocks, (G.restrict (R.zone T)).OddRing := by
  obtain ⟨T,ht⟩ := card_pos.mp (hd.blocks_pos h)
  replace ht := mem_blocks.mp ht
  have hn : ¬ (R.skeleton D).Linked 2 := by
    intro hh
    rw [hh.blocks_eq (ht.1.mono ht.2.1),card_singleton] at hk
    omega
  obtain ⟨x,hx,y,hxy,hy⟩ := hd.linked.exists_exit (ht.ssub hn) ht.1
  obtain ⟨U,⟨hu,hm⟩,_⟩ := (R.skeleton D).unique_block ((R.skeleton D).sub hxy)
  have hne : T ≠ U := by rintro rfl; contradiction
  rcases hd.odd_of_adj h kc ht hu hne hx hm hxy with hr|hr
  · exact ⟨T,mem_blocks.mpr ht,hr⟩
  · exact ⟨U,mem_blocks.mpr hu,hr⟩

theorem growth_lt (hk : 1 < (R.skeleton D).blocks.card) :
    ((R.skeleton D).blocks.filter fun T => R.crossing T < T.card).card <
      (R.skeleton D).blocks.card := by
  obtain ⟨T,ht,hr⟩ := hd.odd_block h kc hk
  apply card_lt_card
  refine ⟨filter_subset _ _,fun e => ?_⟩
  exact (mem_filter.mp (e ht)).2.ne (hd.card_of_odd h (mem_blocks.mp ht) hr).symm

theorem sum_card_le :
    (G.joints \ D).card ≤ R.crossing D + 2 * ((R.skeleton D).blocks.card - 1) +
      ((R.skeleton D).blocks.filter fun T => R.crossing T < T.card).card * 6 := by
  have hs : (∑ T ∈ (R.skeleton D).blocks, T.card) ≤
      ∑ T ∈ (R.skeleton D).blocks, (R.crossing T + if R.crossing T < T.card then 6 else 0) := by
    refine sum_le_sum fun T ht => ?_
    replace ht := mem_blocks.mp ht
    split
    · next hn =>
      have := (hd.shore h ht).2.1
      rw [hd.card_eq h ht (by omega)]
      exact Nat.add_le_add_left (hd.zone_listed h kc ht (by omega)).bound _
    · omega
  rw [sum_card_blocks,(hd.stage h).2.2.2,sum_add_distrib,hd.sum_crossing h,← sum_filter,
    sum_const,smul_eq_mul] at hs
  exact hs

include he

theorem skeleton_bounds :
    (R.crossing D = 4 → (G.joints \ D).card ≤ 10) ∧
    (R.crossing D = 5 → (G.joints \ D).card ≤ 13) ∧
    (R.crossing D = 6 → (G.joints \ D).card ≤ 16) := by
  have hp := hd.blocks_pos h
  have hw := hd.growth_count h he
  have hc := hd.sum_card_le h kc
  have hn := card_filter_le (R.skeleton D).blocks (fun T => R.crossing T < T.card)
  by_cases hk : 1 < (R.skeleton D).blocks.card
  · have := hd.growth_lt h kc hk
    omega
  omega

theorem joint_bounds :
    (R.crossing D = 4 ∧ D.card = 2 ∧ G.joints.card ≤ 12) ∨
    (R.crossing D = 5 ∧ D.card = 5 ∧ G.joints.card ≤ 18 ∧ G.ShortArms) ∨
    (R.crossing D = 6 ∧ D.card = 4 ∧ G.joints.card ≤ 20 ∧ G.ShortArms) := by
  have hc := card_sdiff_add_card_eq_card hd.sub
  obtain ⟨h4,h5,h6⟩ := hd.skeleton_bounds h kc he
  rcases hd.shape with ⟨x,y,l,e,p,_,hs⟩|⟨hl,hm|hm⟩
  · have hb : R.crossing D = 4 := by rw [e,R.crossing_arm hs p]
    have hn : D.card = 2 := by rw [e,card_pair p.ne]
    exact .inl ⟨hb,hn,by have := h4 hb; omega⟩
  · have := hm.card
    exact .inr (.inr ⟨hm.cross,hm.card,by have := h6 hm.cross; omega,hl⟩)
  · have := hm.card
    exact .inr (.inl ⟨hm.cross,hm.card,by have := h5 hm.cross; omega,hl⟩)

theorem joints_le : G.joints.card ≤ 20 := by
  rcases hd.joint_bounds h kc he with ⟨_,_,hn⟩|⟨_,_,hn,_⟩|⟨_,_,hn,_⟩ <;> omega

end Chroma.Frame.Routes.Region
end

/- KCVertexOrder -/
section
/-! Converting the joint bounds to bounds on all the vertices. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D : Finset V}

theorem LargeBad.holes_le (h : LargeBad R) (n : ℕ)
    (ha : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ n) :
    2 * G.holes ≤ 3 * G.joints.card * n := by
  obtain ⟨P,v,p,hp⟩ := Board.has_chart R h.joints
  have hu : (∑ k ∈ range (3*P.size), P.span k) ≤ ∑ _ ∈ range (3*P.size), n := by
    refine sum_le_sum fun k hk => ?_
    replace hk := mem_range.mp hk
    rw [← hp.width k hk]
    exact ha (R.arm (hp.joint (by omega)) (hp.port_mem hk))
  rw [← hp.holes h.linked h.size h.joints,sum_const,smul_eq_mul,card_range,hp.size_eq] at hu
  exact hu

theorem LargeBad.verts_le (h : LargeBad R) (b : G.BelowLarge) :
    G.verts.card ≤ 4 * G.joints.card := by
  have := h.holes_le 2 (fun _ _ _ p => h.short_arm b p)
  rw [h.linked.card_eq_holes_add_joints h.size]
  omega

theorem LargeBad.verts_le_short (h : LargeBad R) (hs : G.ShortArms) :
    2 * G.verts.card ≤ 5 * G.joints.card := by
  have := h.holes_le 1 hs
  rw [h.linked.card_eq_holes_add_joints h.size]
  omega

namespace Routes.Region

variable (hd : R.Region D) (h : LargeBad R) (kc : G.Below) (b : G.BelowLarge)
  (he : ∀ T, ¬ SpecialThree R D T)
include hd h kc b he

theorem vertex_bounds :
    (R.crossing D = 4 ∧ G.joints.card ≤ 12 ∧ G.verts.card ≤ 48) ∨
    (R.crossing D = 5 ∧ G.joints.card ≤ 18 ∧ G.verts.card ≤ 45) ∨
    (R.crossing D = 6 ∧ G.joints.card ≤ 20 ∧ G.verts.card ≤ 50) := by
  rcases hd.joint_bounds h kc he with ⟨hb,_,hn⟩|⟨hb,_,hn,hs⟩|⟨hb,_,hn,hs⟩
  · exact .inl ⟨hb,hn,by have := h.verts_le b; omega⟩
  · exact .inr (.inl ⟨hb,hn,by have := h.verts_le_short hs; omega⟩)
  · exact .inr (.inr ⟨hb,hn,by have := h.verts_le_short hs; omega⟩)

theorem verts_le : G.verts.card ≤ 50 := by
  rcases hd.vertex_bounds h kc b he with ⟨_,_,hn⟩|⟨_,_,hn⟩|⟨_,_,hn⟩ <;> omega

end Routes.Region
end Chroma.Frame
end

/- KCOrderCases -/
section
/-! Uniqueness of a nontrivial non-ring block. Equality cases for the joint bounds. -/
namespace Chroma.Frame.Routes.Region
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D T U : Finset V}
  (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
  (he : ∀ T, ¬ SpecialThree R D T)

include hd h

theorem singleton_cross (ht : (R.skeleton D).Block T) (hn : T.card = 1) :
    R.crossing T = 3 := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp hn
  have hs := (hd.shore h ht).1.1
  rw [← R.core_cross h.simple hs,R.core.cross_single,h.cubic x (singleton_subset_iff.mp hs)]

/-- A singleton costs two joints compared with its three exits.
Each nonsingleton contributes one joint per exit and its internal joints. -/
theorem joint_identity :
    (G.joints \ D).card + ((R.skeleton D).blocks.filter fun T => T.card = 1).card * 2 =
      R.crossing D + 2 * ((R.skeleton D).blocks.card - 1) +
        ∑ T ∈ (R.skeleton D).blocks.filter (fun T => R.crossing T < T.card),
          (G.restrict (R.zone T)).joints.card := by
  have hs : (∑ T ∈ (R.skeleton D).blocks, (T.card + if T.card = 1 then 2 else 0)) =
      ∑ T ∈ (R.skeleton D).blocks, (R.crossing T + if R.crossing T < T.card then
        (G.restrict (R.zone T)).joints.card else 0) := by
    refine sum_congr rfl fun T ht => ?_
    replace ht := mem_blocks.mp ht
    by_cases hn : T.card = 1
    · rw [hd.singleton_cross h ht hn,hn]
      simp
    have := card_pos.mpr ht.1
    have := hd.card_eq h ht (by omega)
    split_ifs <;> omega
  rw [sum_add_distrib,sum_card_blocks,(hd.stage h).2.2.2,← sum_filter,sum_const,smul_eq_mul,
    sum_add_distrib,hd.sum_crossing h,← sum_filter] at hs
  exact hs

include kc

theorem growth_iff (ht : (R.skeleton D).Block T) :
    R.crossing T < T.card ↔ 1 < T.card ∧ ¬ (G.restrict (R.zone T)).OddRing := by
  have := (hd.shore h ht).2.1
  constructor
  · intro hn
    exact ⟨by omega,fun hr => hn.ne (hd.card_of_odd h ht hr).symm⟩
  rintro ⟨hn,hr⟩
  have := hd.card_of_nonring h kc ht hn hr
  omega

include he

theorem growth_le_one :
    ((R.skeleton D).blocks.filter fun T => R.crossing T < T.card).card ≤ 1 := by
  have := hd.growth_count h he
  have := hd.width
  by_cases hk : 1 < (R.skeleton D).blocks.card
  · have := hd.growth_lt h kc hk
    omega
  exact (card_filter_le _ _).trans (by omega)

theorem nonring_unique (ht : (R.skeleton D).Block T) (hu : (R.skeleton D).Block U)
    (hnt : 1 < T.card) (hnu : 1 < U.card)
    (hrt : ¬ (G.restrict (R.zone T)).OddRing) (hru : ¬ (G.restrict (R.zone U)).OddRing) :
    T = U :=
  card_le_one_iff.mp (hd.growth_le_one h kc he)
    (mem_filter.mpr ⟨mem_blocks.mpr ht,(hd.growth_iff h kc ht).mpr ⟨hnt,hrt⟩⟩)
    (mem_filter.mpr ⟨mem_blocks.mpr hu,(hd.growth_iff h kc hu).mpr ⟨hnu,hru⟩⟩)

theorem growth_of_large (hl : 3 * R.crossing D < (G.joints \ D).card + 6) :
    ∃ T, (R.skeleton D).Block T ∧ 4 ≤ R.crossing T ∧ 1 < T.card ∧
      ¬ (G.restrict (R.zone T)).OddRing := by
  have hc := hd.sum_card_le h kc
  have := hd.blocks_pos h
  have := hd.count h
  have hp : 0 < ((R.skeleton D).blocks.filter fun T => R.crossing T < T.card).card := by omega
  obtain ⟨T,ht⟩ := card_pos.mp hp
  obtain ⟨ht,hg⟩ := mem_filter.mp ht
  replace ht := mem_blocks.mp ht
  obtain ⟨hn,hr⟩ := (hd.growth_iff h kc ht).mp hg
  refine ⟨T,ht,?_,hn,hr⟩
  have := (hd.shore h ht).2.1
  by_contra he'
  exact he T ⟨hd,ht,hn,by omega,hr⟩

/-- Equality in any of the three bounds forces a ten-joint block
with four exits. The other blocks are all triangles in the core. -/
theorem max_shape (hm : 3 * R.crossing D ≤ (G.joints \ D).card + 2) :
    (R.skeleton D).blocks.card + 3 = R.crossing D ∧
    ∃ T, (R.skeleton D).Block T ∧ R.crossing T = 4 ∧ T.card = 10 ∧
      (G.restrict (R.zone T)).joints.card = 6 ∧
      ∀ U, (R.skeleton D).Block U → U ≠ T →
        R.crossing U = 3 ∧ U.card = 3 ∧ (G.restrict (R.zone U)).OddRing := by
  obtain ⟨T,ht,hw,hn,hr⟩ := hd.growth_of_large h kc he (by omega)
  have hu := hd.growth_le_one h kc he
  have heq : ((R.skeleton D).blocks.filter fun U => R.crossing U < U.card) = {T} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨mem_blocks.mpr ht,(hd.growth_iff h kc ht).mpr ⟨hn,hr⟩⟩))
        (by rw [card_singleton]; exact hu)).symm
  have hs := hd.joint_identity h
  rw [heq,sum_singleton] at hs
  have hp := hd.blocks_pos h
  have hx := (hd.shore h ht).2.2
  have hb := (hd.zone_listed h kc ht hn).bound
  have hk : (R.skeleton D).blocks.card + 3 = R.crossing D := by omega
  have ht4 : R.crossing T = 4 := by omega
  have ht6 : (G.restrict (R.zone T)).joints.card = 6 := by omega
  refine ⟨hk,T,ht,ht4,by rw [hd.card_eq h ht hn,ht4,ht6],ht6,?_⟩
  intro U hv hne
  have hv3 : R.crossing U = 3 := by
    have := (hd.shore h hv).2.1
    have := hd.wide_count h
    have hw1 : ((R.skeleton D).blocks.filter fun A => 4 ≤ R.crossing A).card ≤ 1 := by omega
    by_contra hu3
    exact hne (card_le_one_iff.mp hw1
      (mem_filter.mpr ⟨mem_blocks.mpr hv,by omega⟩)
      (mem_filter.mpr ⟨mem_blocks.mpr ht,hw⟩))
  have hnv : 1 < U.card := by
    have := card_pos.mpr hv.1
    by_contra hnv
    have := card_pos.mpr (show ((R.skeleton D).blocks.filter fun A => A.card = 1).Nonempty from
      ⟨U,mem_filter.mpr ⟨mem_blocks.mpr hv,by omega⟩⟩)
    omega
  have hov : (G.restrict (R.zone U)).OddRing := by
    by_contra hrv
    exact hne (hd.nonring_unique h kc he hv ht hnv hn hrv hr)
  exact ⟨hv3,(hd.card_of_odd h hv hov).trans hv3,hov⟩

end Chroma.Frame.Routes.Region
end

/- KCBoundaryCount -/
section
/-! Direct edges in a non-ring block and on its boundary reduce the
number of arms which can contain internal vertices. -/
namespace Chroma.Frame
open Finset Board
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D T S : Finset V}

private theorem boundary_of_among {P : Board} {idx : ℕ} {xs : List ℕ}
    (ha : Among R P idx xs)
    (ht : ∀ x ∈ xs, ((range (3 * P.size)).filter fun k => bitPair x (dataIx idx k) ≠ 0).card ≤ 8) :
    G.boundary G.joints ≤ 8 := by
  obtain ⟨x,hx,w,⟨v,p,hp⟩,hw⟩ := ha
  rw [hp.boundary_of_word hw]
  exact ht x hx

theorem Listed.joint_boundary (hl : G.Listed) : G.boundary G.joints ≤ 8 := by
  rcases hl with ho|⟨r,hr|hr⟩
  · rw [ho.no_joints,boundary,sum_empty]
    decide
  · rcases hr with ht|ht|ht|ht
    · rw [r.theta_boundary ht]
      decide
    all_goals exact boundary_of_among ht (by decide +kernel)
  exact boundary_of_among hr (by decide +kernel)

theorem boundary_card (G : Frame V) (S : Finset V) : G.boundary S ≤ 3 * S.card := by
  have hh : G.boundary S ≤ ∑ _ ∈ S, 3 :=
    sum_le_sum fun _ _ => Nat.sub_le _ _
  rwa [sum_const,smul_eq_mul,mul_comm] at hh

theorem boundary_split (G : Frame V) (hs : S ⊆ G.verts) (ht : T ⊆ S) :
    G.boundary T + G.boundary (S \ T) = 2 * (G.restrict S).cross T + G.boundary S := by
  have ht' : T ⊆ (G.restrict S).verts := by rwa [G.restrict_verts hs]
  have he := (G.restrict S).boundary_compl ht'
  rwa [G.restrict_verts hs,G.boundary_restrict ht,G.boundary_restrict sdiff_subset,
    G.holes_restrict hs] at he

theorem boundary_extend (G : Frame V) (hs : S ⊆ G.verts) (ht : T ⊆ S) :
    G.boundary S + 3 * T.card ≤ G.boundary T + 3 * S.card := by
  have := G.boundary_split hs ht
  have := G.boundary_card (S \ T)
  have := card_sdiff_add_card_eq_card ht
  omega

theorem LargeBad.holes_boundary (h : LargeBad R) (n : ℕ)
    (ha : ∀ ⦃x y : V⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ n) :
    2 * G.holes ≤ G.boundary G.joints * n := by
  obtain ⟨P,v,p,hp⟩ := Board.has_chart R h.joints
  have hu : (∑ k ∈ range (3*P.size), P.span k) ≤
      ∑ k ∈ range (3*P.size), if P.span k ≠ 0 then n else 0 := by
    refine sum_le_sum fun k hk => ?_
    replace hk := mem_range.mp hk
    split
    · rw [← hp.width k hk]
      exact ha (R.arm (hp.joint (by omega)) (hp.port_mem hk))
    · omega
  rw [← hp.holes h.linked h.size h.joints,← sum_filter,sum_const,smul_eq_mul,← hp.boundary] at hu
  exact hu

namespace Routes.Region
variable (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
  (he : ∀ U, ¬ SpecialThree R D U)
include hd h kc

theorem nonring_direct_count (ht : (R.skeleton D).Block T)
    (hr : ¬ (G.restrict (R.zone T)).OddRing) :
    R.crossing T ≤ (G.restrict G.joints).cross T := by
  have hs := (hd.shore h ht).1.1
  refine sum_le_sum fun x hx => card_le_card ?_
  intro a ha
  obtain ⟨ha,ho⟩ := mem_filter.mp ha
  have p := R.arm (hs hx) ha
  have hw := R.head (hs hx) ha
  rw [hd.direct_of_nonring h kc ht hr p hx ho,List.headD_nil] at hw
  exact mem_sdiff.mpr ⟨G.restrict_mem.mpr ⟨hs hx,ha,hw ▸ p.right_joint⟩,hw ▸ ho⟩

theorem internal_boundary (ht : (R.skeleton D).Block T) (hn : 1 < T.card) :
    G.boundary T + 3 * (G.restrict (R.zone T)).joints.card ≤ 8 + 3 * T.card := by
  have hs := (hd.shore h ht).1.1
  have hi : (G.restrict (R.zone T)).joints ⊆ T := by
    rw [R.zone_joints h.simple hs]
    exact (filter_subset _ _).trans inter_subset_right
  have hb := (hd.zone_listed h kc ht hn).joint_boundary
  rw [G.boundary_restrict (hi.trans R.zone_in)] at hb
  exact (G.boundary_extend (hs.trans (filter_subset _ _)) hi).trans (Nat.add_le_add_right hb _)

include he

theorem nonring_boundary (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hr : ¬ (G.restrict (R.zone T)).OddRing) :
    G.boundary G.joints + 3 * (G.restrict (R.zone T)).joints.card ≤ 3 * G.joints.card := by
  have hs := (hd.shore h ht).1.1
  have hw : 4 ≤ R.crossing T := by
    have := (hd.shore h ht).2.1
    by_contra hw
    exact he T ⟨hd,ht,hn,by omega,hr⟩
  have := hd.nonring_direct_count h kc ht hr
  have := hd.internal_boundary h kc ht hn
  have := G.boundary_split (show G.joints ⊆ G.verts from filter_subset _ _) hs
  have := G.boundary_card (G.joints \ T)
  have := card_sdiff_add_card_eq_card hs
  omega

theorem large_boundary (hl : 3 * R.crossing D < (G.joints \ D).card + 6) :
    G.boundary G.joints + 24 ≤ 3 * D.card + 9 * R.crossing D := by
  obtain ⟨T,ht,hw,hn,hr⟩ := hd.growth_of_large h kc he hl
  have hs := hd.joint_identity h
  have heq : ((R.skeleton D).blocks.filter fun U => R.crossing U < U.card) = {T} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨mem_blocks.mpr ht,(hd.growth_iff h kc ht).mpr ⟨hn,hr⟩⟩))
        (by rw [card_singleton]; exact hd.growth_le_one h kc he)).symm
  rw [heq,sum_singleton] at hs
  have := (hd.shore h ht).2.2
  have := hd.blocks_pos h
  have := card_sdiff_add_card_eq_card hd.sub
  have := hd.nonring_boundary h kc he ht hn hr
  omega

theorem tight_vertex_bounds (b : G.BelowLarge) :
    (R.crossing D = 4 ∧ G.verts.card ≤ 32) ∨
    (R.crossing D = 5 ∧ G.verts.card ≤ 36) ∨
    (R.crossing D = 6 ∧ G.verts.card ≤ 41) := by
  have := card_sdiff_add_card_eq_card hd.sub
  have := h.linked.card_eq_holes_add_joints h.size
  by_cases hl : 3 * R.crossing D < (G.joints \ D).card + 6
  · have := hd.large_boundary h kc he hl
    rcases hd.joint_bounds h kc he with ⟨hb,hd',hn⟩|⟨hb,hd',hn,hs⟩|⟨hb,hd',hn,hs⟩
    · have := h.holes_boundary 2 (fun _ _ _ p => h.short_arm b p)
      omega
    all_goals have := h.holes_boundary 1 hs; omega
  rcases hd.joint_bounds h kc he with ⟨hb,hd',hn⟩|⟨hb,hd',hn,hs⟩|⟨hb,hd',hn,hs⟩
  · have := h.verts_le b
    omega
  all_goals have := h.verts_le_short hs; omega

end Routes.Region
end Chroma.Frame
end

/- KCCap -/
section
namespace Chroma.Frame.SpecialThree
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D T : Finset V}
  (p : SpecialThree R D T) (h : LargeBad R) (kc : G.Below)

include p h kc

theorem size : 5 ≤ T.card := p.region.five_of_nonring h kc p.node p.nontrivial p.nonring

theorem far_nodes :
    ∃ U ⊆ G.joints \ T, Disjoint D U ∧ 3 ≤ U.card ∧ R.crossing U = U.card := by
  obtain ⟨U,hu,hs,hp,hr⟩ := p.next_ring h kc
  exact ⟨U,hs,hp,p.region.three_of_odd h hu hr,(p.region.card_of_odd h hu hr).symm⟩

theorem other_size : 5 ≤ (G.joints \ T).card := by
  obtain ⟨U,hs,hd,hn,_⟩ := p.far_nodes h kc
  have hc := card_le_card (union_subset p.far hs)
  rw [card_union_of_disjoint hd] at hc
  have := p.region.size
  omega

theorem six {H : Frame V} {r : H.Routes} {z : V} (cap : R.Capped (G.joints \ T) z r)
    (ha : ∀ ⦃x y⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 2)
    (hs : (G.joints \ T).card = 5) : H.Filled := by
  obtain ⟨U,hu,hd,hn,he⟩ := p.far_nodes h kc
  have hsu := union_subset p.far hu
  have hc := card_le_card hsu
  rw [card_union_of_disjoint hd] at hc
  have := p.region.size
  have hd2 : D.card = 2 := by omega
  have hu3 : U.card = 3 := by omega
  have hu' : R.core.cross U = 3 := by
    rw [R.core_cross h.simple (hu.trans sdiff_subset),he,hu3]
  have eq : G.joints \ T = D ∪ U := by
    symm
    apply eq_of_subset_of_card_le hsu
    rw [card_union_of_disjoint hd]
    omega
  have hlong : R.LongMove D := by
    refine p.region.shape.resolve_right ?_
    rintro ⟨_,hs|hs⟩
    · have := hs.card
      omega
    · have := hs.card
      omega
  obtain ⟨x,y,l,hD,hp,hpos,_⟩ := hlong
  have hx : x ∈ D := by rw [hD]; simp
  have hy : y ∈ D := by rw [hD]; simp
  have hz : z ∈ r.core.nb x := cap.core.touches h.triple h.cubic hu
    (by rw [eq,hD]) (disjoint_left.mp hd hx) (p.far hx) hu'
  have hw : z ∈ r.core.nb y := cap.core.touches h.triple h.cubic hu
    (by rw [eq,hD,pair_comm x y]) (disjoint_left.mp hd hy) (p.far hy) hu'
  have hh := ha hp
  exact r.six_filled_triangle cap.simple (by rw [cap.count,hs]) cap.linked cap.size
    (cap.arm (p.far hx) (p.far hy) hp) (by omega) hz hw

theorem cap_colors (b : G.BelowLarge)
    (ha : ∀ ⦃x y⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 2)
    {z : V} (hz : z ∈ T) :
    ∃ H : Frame V, G.EdgeCap (R.zone (G.joints \ T)) z H ∧ H.Filled := by
  have h5 := p.other_size h kc
  obtain ⟨H,r,cap⟩ := R.contract_three h.linked h.stable sdiff_subset
    (by omega) (by rw [p.complement]; exact p.nontrivial) p.cross_other
    (show z ∈ G.joints \ (G.joints \ T) by rw [p.complement]; exact hz)
  refine ⟨H,cap.kept,?_⟩
  by_cases h7 : 7 ≤ (G.joints \ T).card
  · exact cap.filled b h7 (cap.marked_iff.mpr p.mark)
  obtain ⟨n,hn⟩ := cap.linked.even_joints
  rw [cap.count] at hn
  exact p.six h kc cap ha (by omega)

theorem triangle_colors (b : G.BelowLarge) :
    ∃ H : Frame V, G.TriCap (R.zone (G.joints \ T)) H ∧ H.Filled := by
  obtain ⟨H,r,cap,hf⟩ :=
    h.triangle_colored b sdiff_subset (p.other_size h kc)
      (by rw [p.complement]; have := p.size h kc; omega) p.cross_other
      (fun _ _ _ => p.direct h kc) p.mark
  exact ⟨H,cap.kept,hf⟩

theorem uncovered (b : G.BelowLarge)
    (ha : ∀ ⦃x y⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 2) :
    ∃ a t : Fin 3 → V, R.core.PortCut (G.joints \ T) a t ∧
      G.PortCut (R.zone (G.joints \ T)) a t ∧
      ¬ (G.restrict (R.zone T)).Covers t Border.Point ∧
      ¬ (G.restrict (R.zone T)).Covers t Border.Face := by
  obtain ⟨z,hz⟩ := p.node.1
  obtain ⟨a,t,pc,e⟩ := p.portCut h kc
  have ne := card_pos.mp (show 0 < (G.joints \ T).card by have := p.other_size h kc; omega)
  have hi := R.zone_compl_direct h.linked h.size sdiff_subset ne (fun _ _ _ => p.direct h kc)
  rw [p.complement] at hi
  refine ⟨a,t,pc,e,?_⟩
  rw [hi]
  constructor
  · intro ho
    obtain ⟨H,cap,hf⟩ := p.cap_colors h kc b ha hz
    obtain ⟨q,hq,hw⟩ := (e.edge_filled_iff cap).mp hf
    exact h.bad (e.fill_of_covers hq hw ho)
  · intro ho
    obtain ⟨H,cap,hf⟩ := p.triangle_colors h kc b
    obtain ⟨q,hq,hw⟩ := (e.tri_filled_iff cap).mp hf
    exact h.bad (e.fill_of_covers hq hw ho)

end Chroma.Frame.SpecialThree
end

/- KCOddBound -/
section
/-! On an odd ring with at most one subdivision per arm,
some edge between successive joints must remain unsubdivided. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D S T U : Finset V} {x y : V}

theorem OddRing.edge_inside (ho : G.OddRing) (hs : S ⊆ G.verts)
    (hn : ∀ x ∈ G.verts \ S, G.nb x ⊆ S) : ∃ x ∈ S, ∃ y ∈ S, y ∈ G.nb x := by
  by_contra! he
  have step (T : Finset V) (ht : T ⊆ G.verts)
      (hi : ∀ x ∈ T, ∀ y ∈ T, y ∉ G.nb x) : G.cross T = 2 * T.card := by
    have aux (x : V) (hx : x ∈ T) : (G.nb x \ T).card = 2 := by
      have heq : G.nb x \ T = G.nb x :=
        Subset.antisymm sdiff_subset (fun y hy => mem_sdiff.mpr ⟨hy,fun hm => hi x hx y hm hy⟩)
      rw [heq,ho.degree (ht hx)]
    rw [cross,sum_congr rfl aux,sum_const,smul_eq_mul,mul_comm]
  have hs' := step S hs he
  have hc := step (G.verts \ S) sdiff_subset
    (fun x hx y hy hxy => (mem_sdiff.mp hy).2 (hn x hx hxy))
  rw [G.cross_compl hs] at hc
  have := card_sdiff_add_card_eq_card hs
  obtain ⟨l,p,hv,hl⟩ := ho
  have hc' : G.verts.card = l.length := by rw [← hv,List.toFinset_card_of_nodup p.nodup]
  rw [Nat.odd_iff] at hl
  omega

theorem Routes.edge_of_short_odd (R : G.Routes) (hs : S ⊆ G.joints) (ha : G.ShortArms)
    (ho : (G.restrict (R.zone S)).OddRing) : ∃ x ∈ S, ∃ y ∈ S, y ∈ G.nb x := by
  have hv := G.restrict_verts (R.zone_sub hs)
  have hi : S ⊆ (G.restrict (R.zone S)).verts := by rw [hv]; exact R.zone_in
  suffices ∀ x ∈ (G.restrict (R.zone S)).verts \ S, (G.restrict (R.zone S)).nb x ⊆ S by
    obtain ⟨x,hx,y,hy,he⟩ := ho.edge_inside hi this
    exact ⟨x,hx,y,hy,G.restrict_sub _ _ he⟩
  rw [hv]
  intro x hx y hy
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hx
  obtain ⟨u,hu,a,he,hd,hm⟩ := (R.zone_mem.mp hz).resolve_left hn
  have p := R.arm (hs hu) he
  have hxy := G.restrict_sub _ _ hy
  have hmy := p.nb_subset hm hxy
  simp only [mem_insert,List.mem_toFinset] at hmy
  rcases hmy with rfl|rfl|hmy
  · exact hu
  · exact hd
  have hc : (R.path u a).toFinset.card ≤ 1 := by
    rw [List.toFinset_card_of_nodup p.nodup]
    exact ha p
  have eq := card_le_one_iff.mp hc (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hmy)
  exact (G.ne hxy eq).elim

theorem boundary_of_edge (hs : S ⊆ G.verts) (hx : x ∈ S) (hy : y ∈ S) (he : y ∈ G.nb x) :
    G.boundary S + 2 ≤ 3 * S.card := by
  have ht : ({x,y} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
  have hl := G.boundary_extend hs ht
  have hne := G.ne he
  have hx' : 0 < (G.nb x ∩ {x,y}).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨he,by simp⟩⟩
  have hy' : 0 < (G.nb y ∩ {x,y}).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨G.symm he,by simp⟩⟩
  rw [boundary,card_pair hne,boundary,sum_pair hne] at hl
  unfold boundary
  omega

namespace Routes.Region
variable (hd : R.Region D) (h : LargeBad R) (kc : G.Below)
  (he : ∀ U, ¬ SpecialThree R D U)

include hd h

theorem ring_bound (hs : G.ShortArms) (hf : S ⊆ G.joints) (F : Finset (Finset V))
    (hr : ∀ U ∈ F, (R.skeleton D).Block U ∧ U ⊆ S ∧ (G.restrict (R.zone U)).OddRing) :
    G.boundary S + 2 * F.card ≤ 3 * S.card := by
  induction F using Finset.induction_on generalizing S with
  | empty => simpa using G.boundary_card S
  | @insert T F ht ih =>
    obtain ⟨htb,hts,hto⟩ := hr T (mem_insert_self _ _)
    obtain ⟨x,hx,y,hy,hxy⟩ := R.edge_of_short_odd (hd.shore h htb).1.1 hs hto
    have hts' : T ⊆ G.verts := (hts.trans hf).trans (filter_subset _ _)
    have := boundary_of_edge hts' hx hy hxy
    have := G.boundary_split (hf.trans (filter_subset _ _)) hts
    have := card_sdiff_add_card_eq_card hts
    have := ih (sdiff_subset.trans hf) (by
      intro U hu
      obtain ⟨hub,hus,huo⟩ := hr U (mem_insert_of_mem hu)
      have hne : U ≠ T := fun e => ht (e ▸ hu)
      exact ⟨hub,fun z hz => mem_sdiff.mpr
        ⟨hus hz,disjoint_left.mp (hub.disjoint htb hne) hz⟩,huo⟩)
    rw [card_insert_of_notMem ht]
    omega

include kc he

theorem max_boundary (hs : G.ShortArms) (hm : 3 * R.crossing D ≤ (G.joints \ D).card + 2) :
    G.boundary G.joints + 2 * (R.crossing D - 4) + 18 ≤ 3 * G.joints.card := by
  obtain ⟨hk,T,ht,ht4,ht10,ht6,hu⟩ := hd.max_shape h kc he hm
  have hf := (hd.shore h ht).1.1
  have hr : ¬ (G.restrict (R.zone T)).OddRing := fun ho => by
    have := hd.card_of_odd h ht ho
    omega
  have := hd.nonring_direct_count h kc ht hr
  have := hd.internal_boundary h kc ht (by omega)
  have := G.boundary_split (show G.joints ⊆ G.verts from filter_subset _ _) hf
  have := card_sdiff_add_card_eq_card hf
  have hh := hd.ring_bound h hs (show G.joints \ T ⊆ G.joints from sdiff_subset)
    ((R.skeleton D).blocks.erase T) (by
      intro U hv
      obtain ⟨hne,hv⟩ := mem_erase.mp hv
      replace hv := mem_blocks.mp hv
      exact ⟨hv,fun x hx => mem_sdiff.mpr ⟨(hd.shore h hv).1.1 hx,
        disjoint_left.mp (hv.disjoint ht hne) hx⟩,(hu U hv hne).2.2⟩)
  rw [card_erase_of_mem (mem_blocks.mpr ht)] at hh
  omega

theorem short_bound (hs : G.ShortArms) (hw : 5 ≤ R.crossing D) :
    G.verts.card ≤ 4 * R.crossing D + 15 := by
  have := card_sdiff_add_card_eq_card hd.sub
  have := h.linked.card_eq_holes_add_joints h.size
  have := h.holes_boundary 1 hs
  obtain ⟨k,hk⟩ := h.linked.even_joints
  have := hd.width
  have hs' : (R.crossing D = 5 ∧ D.card = 5 ∧ G.joints.card ≤ 18) ∨
      (R.crossing D = 6 ∧ D.card = 4 ∧ G.joints.card ≤ 20) := by
    rcases hd.joint_bounds h kc he with ⟨hb,_,_⟩|⟨hb,hd',hn,_⟩|⟨hb,hd',hn,_⟩ <;> omega
  by_cases hm : 3 * R.crossing D ≤ (G.joints \ D).card + 2
  · have := hd.max_boundary h kc he hs hm
    omega
  by_cases hl : 3 * R.crossing D < (G.joints \ D).card + 6
  · have := hd.large_boundary h kc he hl
    omega
  by_cases hb : 1 < (R.skeleton D).blocks.card
  · obtain ⟨T,ht,ho⟩ := hd.odd_block h kc hb
    obtain ⟨x,hx,y,hy,hxy⟩ := R.edge_of_short_odd (hd.shore h (mem_blocks.mp ht)).1.1 hs ho
    have htj := (hd.shore h (mem_blocks.mp ht)).1.1
    have := boundary_of_edge (show G.joints ⊆ G.verts from filter_subset _ _) (htj hx) (htj hy) hxy
    omega
  by_cases hp : 0 < ((R.skeleton D).blocks.filter fun T => R.crossing T < T.card).card
  · obtain ⟨T,ht⟩ := card_pos.mp hp
    obtain ⟨ht,hg⟩ := mem_filter.mp ht
    replace ht := mem_blocks.mp ht
    obtain ⟨hn,hr⟩ := (hd.growth_iff h kc ht).mp hg
    have := hd.nonring_boundary h kc he ht hn hr
    have := hd.card_eq h ht hn
    omega
  have := hd.sum_card_le h kc
  have := h.verts_le_short hs
  omega

theorem final_vertex_bounds (b : G.BelowLarge) :
    (R.crossing D = 4 ∧ G.verts.card ≤ 32) ∨
    (R.crossing D = 5 ∧ G.verts.card ≤ 35) ∨
    (R.crossing D = 6 ∧ G.verts.card ≤ 39) := by
  rcases hd.joint_bounds h kc he with ⟨hb,_,_⟩|⟨hb,hd',_,hs⟩|⟨hb,hd',_,hs⟩
  · have := hd.tight_vertex_bounds h kc he b
    omega
  all_goals have := hd.short_bound h kc he hs (by omega); omega

theorem verts_le_39 (b : G.BelowLarge) : G.verts.card ≤ 39 := by
  have := hd.final_vertex_bounds h kc he b
  omega

end Routes.Region
end Chroma.Frame
end

/- KCReplacement -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {t : Fin 3 → V}
  {R : G.Routes} {D T : Finset V}

/-- Shortening unselected runs preserves all the certified border patterns. -/
theorem Below.transfer (h : G.Below)
    (P : Frame V → (Fin 3 → V) → Prop)
    (lift : ∀ (A B : Frame V) (t : Fin 3 → V), P B t →
      (∀ q, B.Offers t q → A.Offers t q) → P A t)
    (small : ∀ (A : Frame V) (t : Fin 3 → V), A.Selected t → A.Tight t →
      ∀ s ∈ specialTables, A.Has s → P A t)
    (hs : H.verts.card < G.verts.card) (ht : H.Selected t) : P H t := by
  suffices ∀ n : ℕ, ∀ A : Frame V, A.verts.card = n → n < G.verts.card →
      A.Selected t → P A t from this _ H rfl hs ht
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A he hl ha
    by_cases hf : A.Tight t
    · have hl' := h A (by omega)
      have hm : 0 < A.holes := by have := ha.three_holes; omega
      have cl := hl' ha.linked ha.three_verts ha.p3 hm ha.bad
      obtain ⟨s,hq,hA⟩ := ha.special_tables hf cl
      exact small A t ha hf s hq hA
    obtain ⟨B,hb,hB,lu⟩ := ha.fasten hf
    exact lift A B t (ih B.verts.card (by omega) B rfl (by omega) hB) lu

theorem Below.replaces (h : G.Below)
    (hs : H.verts.card < G.verts.card) (ht : H.Selected t) : H.Replaces t :=
  h.transfer Replaces (fun _ _ _ hr => hr.of_lift)
    (fun _ _ ha hf s hu hi => ((Slots.total s hu).outcomes hi ha hf).1) hs ht

theorem Below.links (h : G.Below)
    (hs : H.verts.card < G.verts.card) (ht : H.Selected t) : H.Links t :=
  h.transfer Links (fun _ _ _ hr => hr.of_lift)
    (fun _ _ ha hf s hu hi => ((Slots.total s hu).outcomes hi ha hf).2) hs ht

theorem SpecialThree.impossible (p : SpecialThree R D T) (h : LargeBad R)
    (kc : G.Below) (b : G.BelowLarge) : False := by
  obtain ⟨a,t,_,e,hn,hf⟩ := p.uncovered h kc b (fun _ _ _ q => h.short_arm b q)
  have ne := card_pos.mp (show 0 < (G.joints \ T).card by have := p.other_size h kc; omega)
  have he := R.zone_compl_direct h.linked h.size sdiff_subset ne (fun _ _ _ => p.direct h kc)
  rw [p.complement] at he
  have ho : G.verts \ R.zone (G.joints \ T) = R.zone T := he.symm
  have hb := p.region.lift_block h p.node
  have hz := hb.2.2.1
  rw [p.region.restrict_lift p.node] at hz
  obtain ⟨hp,hl,hbad⟩ := p.region.data h kc
  have hg := (hp.restrict hb.2.1).p3
  rw [p.region.restrict_lift p.node] at hg
  have hnf : ¬ (G.restrict (R.zone T)).Filled := by
    rw [← p.region.restrict_lift p.node]
    exact fun bh => hbad (hl.filled_of_block hp.live hb bh)
  have hj : (G.restrict (R.zone T)).joints.Nonempty := by
    have hu := p.region.card_eq h p.node p.nontrivial
    have := p.size h kc
    rw [p.cross] at hu
    exact card_pos.mp (by omega)
  have hsel : (G.restrict (R.zone T)).Selected t :=
    ⟨hz,hj,hg,hnf,e.injB,fun i => by rw [← ho]; exact e.swap.port_card i⟩
  have lt := R.zone_ssub (p.region.shore h p.node).1
  have ho' : (G.restrict (R.zone T)).verts.card < G.verts.card := by
    rw [G.restrict_verts lt.1]
    exact card_lt_card lt
  exact (kc.replaces ho' hsel).1.elim hn hf

theorem Routes.Region.no_special (_hd : R.Region D) (h : LargeBad R) (kc : G.Below)
    (b : G.BelowLarge) : ∀ U, ¬ SpecialThree R D U := by
  intro U he
  exact he.impossible h kc b

theorem LargeBad.bounded (h : LargeBad R) (kc : G.Below) (b : G.BelowLarge) :
    G.joints.card ≤ 20 ∧ G.verts.card ≤ 50 := by
  obtain ⟨D,hd⟩ := h.region
  have he := hd.no_special h kc b
  exact ⟨hd.joints_le h kc he,hd.verts_le h kc b he⟩

end Chroma.Frame
end

/- KCThird -/
section
/-! Two consequences of the 264 three-port certificates.
A bad marked shore can always be closed by a non-empty path of marks.
A good shore whose port deletion is a single block has a circular deletion. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {x y z : V}
  {R : G.Routes} {S : Finset V} {a b : V}

theorem Shade.three_ports (hs : H.Shade) (hl : H.Linked 2) (hn : 3 ≤ H.verts.card)
    (hb : ¬ H.Filled) (hj : H.joints.Nonempty) (hne : x ≠ y)
    (hx : (H.nb x).card = 2) (hy : (H.nb y).card = 2) :
    ∃ z, H.Selected ![x,y,z] := by
  have hh := hs.holes (card_pos.mp (by omega))
  have hu : H.joints ⊆ H.verts := filter_subset _ _
  have hmk : ¬ H.verts \ H.joints ⊆ {x,y} := by
    intro e
    have hg := card_le_card e
    rw [card_sdiff_of_subset hu,card_pair hne] at hg
    have := hl.card_eq_holes_add_joints hn
    omega
  obtain ⟨w,hw,hw'⟩ := not_subset.mp hmk
  obtain ⟨hv,hj'⟩ := mem_sdiff.mp hw
  have e : (H.nb w).card = 2 := by
    have := hl.degree (by omega) hv
    have hno := mt mem_joints.mpr hj'
    have := H.bound w
    omega
  rw [mem_insert,mem_singleton,not_or] at hw'
  refine ⟨w,hl,hj,hs.p3,hb,?_,?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;>
      simp [hne,hne.symm,hw'.1,hw'.2,Ne.symm hw'.1,Ne.symm hw'.2] at he ⊢
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact e

theorem Below.closes (kc : G.Below) (lt : H.verts.card < G.verts.card)
    (hs : H.Shade) (hl : H.Linked 2) (hn : 3 ≤ H.verts.card) (hb : ¬ H.Filled)
    (hne : x ≠ y) (hx : (H.nb x).card = 2) (hy : (H.nb y).card = 2) (m : ℕ) (hm : 0 < m) :
    ∃ c s t, H.BiRooted c x y s t ∧ ArmFit m (c x) s (c y) t := by
  rcases H.joints.eq_empty_or_nonempty with hj|hj
  · obtain ⟨l,q,hq⟩ := circle_of_no_joints hl hn hj
    have ho : H.OddRing := ⟨l,q,hq,Nat.not_even_iff_odd.mp (fun e => hb (q.filled_of_even hq e))⟩
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (H.nb x).card by omega)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (H.nb y).card by omega)
    exact ho.complete (H.src hu) (H.src hv) hne m hm
  obtain ⟨z,ht⟩ := hs.three_ports hl hn hb hj hne hx hy
  exact (kc.links lt ht).birooted ht.degree (by decide : (0 : Fin 3) ≠ 1) hm

namespace CutBad
variable (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
  (hf : (G.restrict (R.zone S)).Filled)
include h kc hc

omit h kc in
theorem size_lt : (G.restrict (R.zone S)).verts.card < G.verts.card := by
  rw [G.restrict_verts hc.shore_ssub.1]
  exact card_lt_card hc.shore_ssub

include hf

theorem not_fake {k : ℕ} (hk : 0 < k) : ¬ (G.restrict (R.zone S)).Fake x y k := by
  intro hq
  have hh := hc.reverse
  apply h.no_pair hc
  apply hq.pairFit _ hk
  exact kc.closes (size_lt hh) (h.shade_of_cut kc hh) (h.shore_linked kc hh)
    (h.shore_three kc hh) ((h.good_iff_other_bad kc hc).mp hf) hh.src_ne hh.port_card hh.swap.port_card

theorem ring_after_delete (hl : ((G.restrict (R.zone S)).minus x).Linked 2) :
    ((G.restrict (R.zone S)).minus x).OddRing := by
  let X := G.restrict (R.zone S)
  have hlt : (X.minus x).verts.card < G.verts.card := by
    unfold X; rw [minus_verts]
    exact lt_of_le_of_lt (card_le_card (erase_subset _ _)) (size_lt hc)
  have hn : 3 ≤ (X.minus x).verts.card := by
    apply hl.three_of_two
    have hd := h.shore_three kc hc
    have hm : x ∈ X.verts := by unfold X; rw [G.restrict_verts hc.shore_ssub.1]; exact R.zone_in hc.left
    rw [X.minus_verts,card_erase_of_mem hm]
    change 3 ≤ X.verts.card at hd
    omega
  have hb := h.bad_minus kc hc hf
  rcases (X.minus x).joints.eq_empty_or_nonempty with hj|hj
  · obtain ⟨l,q,hq⟩ := circle_of_no_joints hl hn hj
    exact ⟨l,q,hq,Nat.not_even_iff_odd.mp (fun e => hb (q.filled_of_even hq e))⟩
  have ht := fake_of_minus hc.src_ne hc.port_card hc.swap.port_card hl hj
    (h.minus_shade kc hc).p3 hb (fun _ hs => (kc.replaces hlt hs).2)
  exact (ht.elim (h.not_fake kc hc hf (by decide)) (h.not_fake kc hc hf (by decide))).elim

end CutBad

theorem LargeBad.small_order (h : LargeBad R) (kc : G.Below) (b : G.BelowLarge) :
    G.joints.card ≤ 20 ∧ G.verts.card ≤ 39 := by
  obtain ⟨D,hd⟩ := h.region
  have he := hd.no_special h kc b
  exact ⟨hd.joints_le h kc he,hd.verts_le_39 h kc he b⟩

end Chroma.Frame
end

/- KCFrontier -/
section
/-! A reduction of the original question with explicit bounds on
the three-edge-connected marked case. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}

/-- The two sides are bridgeless. The first side fills, but neither
port deletion fills. The opposite side is on the marked list. -/
structure SplitWitness (R : G.Routes) (S : Finset V) (x y a b : V) : Prop
    extends R.TwoCut S x y a b where
  left_link : (G.restrict (R.zone S)).Linked 2
  right_link : (G.restrict (R.zone (G.joints \ S))).Linked 2
  left_fill : (G.restrict (R.zone S)).Filled
  right_bad : ¬ (G.restrict (R.zone (G.joints \ S))).Filled
  listed : (G.restrict (R.zone (G.joints \ S))).Listed
  drop_left : ¬ ((G.restrict (R.zone S)).minus x).Filled
  drop_right : ¬ ((G.restrict (R.zone S)).minus y).Filled
  no_path : ∀ k > 0, ¬ (G.restrict (R.zone S)).Fake x y k

theorem CutBad.split (h : CutBad R) (kc : G.Below) :
    ∃ S x y a b, SplitWitness R S x y a b := by
  obtain ⟨S,x,y,a,b,hc,hl,he⟩ := h.min_shore kc
  have hf := (h.good_iff_bad_erase kc hc).mpr he
  have hn := (h.good_iff_other_bad kc hc).mp hf
  exact ⟨S,x,y,a,b,hc,hl,h.shore_linked kc hc.reverse,hf,hn,
    h.shore_listed kc hc.reverse hn,h.bad_minus kc hc hf,h.bad_minus kc hc.swap hf,
    fun _ hp => h.not_fake kc hc hf hp⟩

structure FiniteWitness (R : G.Routes) (D : Finset V) : Prop where
  region : R.Region D
  joints : G.joints.card ≤ 20
  verts : G.verts.card ≤ 39
  short : ∀ ⦃x y⦄ ⦃l : List V⦄, G.Arm x y l → l.length ≤ 2
  simple_three : ∀ U, ¬ SpecialThree R D U
  shades : (R.remainder D).Shade
  linked : (R.remainder D).Linked 1
  bad : ¬ (R.remainder D).Filled

theorem LargeBad.witness (h : LargeBad R) (kc : G.Below) (b : G.BelowLarge) :
    ∃ D, FiniteWitness R D := by
  obtain ⟨D,hd⟩ := h.region
  obtain ⟨hp,hl,hb⟩ := hd.data h kc
  obtain ⟨hj,hv⟩ := h.small_order kc b
  exact ⟨D,hd,hj,hv,fun _ _ _ p => h.short_arm b p,hd.no_special h kc b,hp,hl,hb⟩

def SplitRemains (V : Type) [DecidableEq V] : Prop :=
  ∃ (H : Frame V) (r : H.Routes), H.Below ∧ H.BelowLarge ∧ CutBad r ∧
    ∃ S x y a b, SplitWitness r S x y a b

def FiniteRemains (V : Type) [DecidableEq V] : Prop :=
  ∃ (H : Frame V) (r : H.Routes), H.Below ∧ H.BelowLarge ∧ LargeBad r ∧
    ∃ D, FiniteWitness r D

def CubicRemains (V : Type) [DecidableEq V] : Prop :=
  ∃ H : Frame V, H.Least ∧ H.Cubic ∧ H.Linked 3 ∧ H.Below ∧
    ∀ S ⊂ H.verts, (H.restrict S).Shade

theorem collision [Fintype V] (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2)
    (hn : ¬ ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    SplitRemains V ∨ FiniteRemains V ∨ CubicRemains V := by
  by_cases s : SplitRemains V
  · exact .inl s
  by_cases w : FiniteRemains V
  · exact .inr (.inl w)
  right; right
  by_contra u
  have cs : CutStep V := fun H r kc b hc => s ⟨H,r,kc,b,hc,hc.split kc⟩
  have ls : LargeStep V := fun H r kc b hc => w ⟨H,r,kc,b,hc,hc.witness kc b⟩
  apply hn
  apply four_reduce (twoMark_induct cs ls) _ A h3 h
  intro H he hc hl
  have kb : H.Below := fun K _ => (kc_induct cs ls K).1
  exact u ⟨H,he,hc,hl,kb,fun _ hs => kb.proper hl.p3_of_three hs⟩

end Chroma.Frame
end

/- JointChannel -/
section
/-! Joining three channels to a common joint and a three-port zone.
First specify compatible sightings on the contracted graph. Each channel
records its two actual exits, including the case of a single arm. -/
namespace Chroma.Frame.Routes
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S D : Finset V} {x u v n : V} {a b c d : Hue} {f k : V → Hue}

private def channelRow (R : G.Routes) (S : Finset V) (f k : V → Hue) (x n : V) : Hue :=
  if n ∈ R.zone S then f n else k x

private theorem channel_image (R : G.Routes) (S : Finset V) (f k : V → Hue) (x : V) :
    ((G.restrict (R.zone S)).nb x).image (R.channelRow S f k x) =
      ((G.restrict (R.zone S)).nb x).image f :=
  image_congr fun _ hn => ite_eq_left (G.restrict_mem.mp hn).2.2

private theorem channel_full (hx : x ∈ G.joints)
    (he : (G.restrict (R.zone S)).nb x = G.nb x)
    (hf : (G.restrict (R.zone S)).Local f x) :
    ((G.nb x).image (R.channelRow S f k x)).card = 2 := by
  have hd : ((G.restrict (R.zone S)).nb x).card = 3 := he ▸ mem_joints.mp hx
  rw [Local,ite_eq_left hd] at hf
  rwa [← he,channel_image]

private theorem channel_port (hx : x ∈ G.joints) (hn : n ∉ R.zone S)
    (he : G.nb x = insert n ((G.restrict (R.zone S)).nb x))
    (hf : (G.restrict (R.zone S)).Front f x (k x)) :
    ((G.nb x).image (R.channelRow S f k x)).card = 2 := by
  have hm : n ∉ (G.restrict (R.zone S)).nb x := fun h => hn (G.restrict_mem.mp h).2.2
  have h := mem_joints.mp hx
  rw [he,card_insert_of_notMem hm] at h
  have hd : ((G.restrict (R.zone S)).nb x).card = 2 := by omega
  have ho := hf.2
  rw [ite_eq_left hd] at ho
  have hr : R.channelRow S f k x n = k x := ite_eq_right hn
  rwa [he,image_insert,hr,channel_image]

private theorem channel_inside {l : List V} (hs : S ⊆ G.joints)
    (hf : (G.restrict (R.zone S)).Proper f)
    (hm : ∀ z ∈ (G.restrict (R.zone S)).verts, z ∉ S → (G.restrict (R.zone S)).Local f z)
    (e : G.Arm u v l) (hu : u ∈ S) (hv : v ∈ S) :
    ArmFit l.length (f u) (R.channelRow S f k u (l.headD v))
      (f v) (R.channelRow S f k v (l.reverse.headD u)) := by
  have h₁ : l.headD v ∈ R.zone S := by
    rwa [R.zone_touch hs hu e.head_mem,(R.of_arm e).1]
  have h₂ : l.reverse.headD u ∈ R.zone S := by
    rwa [R.zone_touch hs hv e.reverse.head_mem,(R.of_arm e.reverse).1]
  have inside (z : V) (hz : z ∈ l) : z ∈ R.zone S ∧ z ∉ S := by
    refine ⟨R.zone_mem.mpr (.inr ⟨u,hu,_,e.head_mem,?_,?_⟩),?_⟩
    · rwa [(R.of_arm e).1]
    · rwa [(R.of_arm e).2]
    intro h
    have hd := e.degree hz
    rw [mem_joints.mp (hs h)] at hd
    contradiction
  rw [channelRow,channelRow,ite_eq_left h₁,ite_eq_left h₂]
  refine (e.2.2.2.copy_inside (G.restrict_mem.mpr ⟨R.zone_in hu,e.head_mem,h₁⟩) ?_).fit_local
    hf (fun z hz => hm z (mem_inter.mpr ⟨e.in_verts hz,(inside z hz).1⟩) (inside z hz).2)
  intro z hz
  obtain ⟨ht,hn⟩ := inside z hz
  rw [G.restrict_nb ht,inter_eq_left.mpr (R.zone_inside hs ht hn)]

private structure LinkRows (R : G.Routes) (x u : V) (D : Finset V)
    (a b c d : Hue) (n m : V) (f : V → Hue) (r : V → V → Hue) : Prop where
  source : n ∈ G.nb x
  target : m ∈ G.nb u
  enter : R.dst x n ∈ insert u D
  leave : R.dst u m ∈ insert x D
  degree : ∀ z ∈ D, ((G.nb z).image (r z)).card = 2
  fit : ∀ (g : V → Hue) (t : V → V → Hue), g x = a → t x n = b → g u = c → t u m = d →
    (∀ z ∈ D, g z = f z ∧ t z = r z) →
    ∀ ⦃z w : V⦄ ⦃l : List V⦄, G.Arm z w l → z ∈ D ∨ z = x ∧ l.headD w = n →
      (w ∈ D ∨ w = x ∨ w = u ∧ l.reverse.headD z = m) ∧
        ArmFit l.length (g z) (t z (l.headD w)) (g w) (t w (l.reverse.headD z))

private theorem Link.rows (h : R.Link x u D a b c d) :
    ∃ n m f r, R.LinkRows x u D a b c d n m f r := by
  rcases h with ⟨rfl,l,p,hp⟩ | ⟨y,z,l,m,hc,p,q,f,s,t,hf,hp,hq⟩
  · refine ⟨l.headD u,l.reverse.headD x,fun _ => a,fun _ _ => a,
      p.head_mem,p.reverse.head_mem,?_,?_,fun i hi => (notMem_empty i hi).elim,?_⟩
    · rw [(R.of_arm p).1]; exact mem_insert_self _ _
    · rw [(R.of_arm p.reverse).1]; exact mem_insert_self _ _
    intro g r gx rx gu ru _ i j L e he
    obtain ⟨hi,hn⟩ := he.resolve_left (notMem_empty i)
    subst i
    obtain ⟨hj,hL⟩ := e.unique p hn
    rw [hj,hL,gx,rx,gu,ru]
    exact ⟨.inr (.inr ⟨rfl,rfl⟩),hp⟩
  let k := fun i => if i = y then s else t
  let r := R.channelRow D f k
  have ky : k y = s := ite_eq_left rfl
  have kz : k z = t := ite_eq_right hc.src_ne.symm
  have ry : r y (l.headD x) = s := (ite_eq_right hc.first_out).trans ky
  have rz : r z (m.headD u) = t := (ite_eq_right hc.swap.first_out).trans kz
  refine ⟨l.reverse.headD y,m.reverse.headD z,f,r,p.reverse.head_mem,q.reverse.head_mem,?_,?_,?_,?_⟩
  · rw [(R.of_arm p.reverse).1]; exact mem_insert_of_mem hc.left
  · rw [(R.of_arm q.reverse).1]; exact mem_insert_of_mem hc.right
  · intro i hi
    by_cases hy : i = y
    · subst i
      exact channel_port (hc.sub hc.left) hc.first_out hc.port_nb (ky.symm ▸ hf.left)
    by_cases hz : i = z
    · subst i
      exact channel_port (hc.sub hc.right) hc.swap.first_out hc.swap.port_nb (kz.symm ▸ hf.right)
    exact channel_full (hc.sub hi) (hc.off_nb hi hy hz)
      (hf.rest i (mem_inter.mpr ⟨(mem_filter.mp (hc.sub hi)).1,R.zone_in hi⟩) hy hz)
  intro g w gx wx gu wu hg i j L e he
  have py : ArmFit l.length (g y) (w y (l.headD x)) (g x) (w x (l.reverse.headD y)) := by
    rw [(hg y hc.left).1,(hg y hc.left).2,ry,gx,wx]
    exact hp.symm
  rcases he with hi | ⟨hi,hn⟩
  · by_cases hj : j ∈ D
    · rw [(hg i hi).1,(hg i hi).2,(hg j hj).1,(hg j hj).2]
      exact ⟨.inl hj,channel_inside hc.sub hf.proper
        (fun v hv h => hf.rest v hv (fun e => h (e.symm ▸ hc.left))
          (fun e => h (e.symm ▸ hc.right))) e hi hj⟩
    have hn : R.dst i (L.headD j) ∉ D := by rwa [(R.of_arm e).1]
    rcases hc.only hi e.head_mem hn with ⟨hi',he⟩ | ⟨hi',he⟩
    · subst i
      obtain ⟨he',hL⟩ := e.unique p he
      rw [he',hL]
      exact ⟨.inr (.inl rfl),py⟩
    subst i
    obtain ⟨he',hL⟩ := e.unique q he
    rw [he',hL,(hg z hc.right).1,(hg z hc.right).2,rz,gu,wu]
    exact ⟨.inr (.inr ⟨rfl,rfl⟩),hq.symm⟩
  subst i
  obtain ⟨hj,hL⟩ := e.unique p.reverse hn
  rw [hj,hL,List.reverse_reverse,List.length_reverse]
  exact ⟨.inl hc.left,py.symm⟩

private theorem channel_paste {A : Type} {D : Fin 3 → Finset V}
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (f : Fin 3 → V → A) :
    ∃ g : V → A, ∀ i z, z ∈ D i → g z = f i z := by
  have each : ∀ z, ∃ a, ∀ i, z ∈ D i → a = f i z := by
    intro z
    by_cases h : ∃ i, z ∈ D i
    · obtain ⟨i,hi⟩ := h
      refine ⟨f i z,fun j hj => ?_⟩
      have e : i = j := by_contra fun he => disjoint_left.mp (hd i j he) hi hj
      rw [e]
    exact ⟨f 0 z,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose g hg using each
  exact ⟨g,fun i z hz => hg z i hz⟩

omit [DecidableEq V] in
private theorem channel_tints {u : Fin 3 → V} (hi : Function.Injective u) (d : Fin 3 → Hue) :
    ∃ k : V → Hue, ∀ i, k (u i) = d i :=
  ⟨Function.extend u d (fun _ => 0),fun i => hi.extend_apply d (fun _ => 0) i⟩

private theorem channel_source {n : Fin 3 → V} {b : Fin 3 → Hue}
    (hi : Function.Injective n) (hn : ∀ i, n i ∈ G.nb x)
    (hb : ({b 0,b 1,b 2} : Finset Hue).card = 2) :
    ∃ q : V → Hue, ((G.nb x).image q).card = 2 ∧ (∀ i, q (n i) = b i) ∧
      ∀ z ∈ G.nb x, ∃ i, z = n i := by
  have he : univ.image n = G.nb x := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => hn i)) ?_
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
    exact G.bound x
  obtain ⟨q,hq⟩ := channel_tints hi b
  refine ⟨q,?_,hq,?_⟩
  · rw [← he,image_image,show q ∘ n = b from funext hq,
      show (univ : Finset (Fin 3)) = {0,1,2} by decide,image_insert,image_insert,image_singleton]
    exact hb
  intro z hz
  rw [← he] at hz
  obtain ⟨i,_,e⟩ := mem_image.mp hz
  exact ⟨i,e.symm⟩

private theorem channel_finish {u m : Fin 3 → V} {p : Border 3}
    {g : V → Hue} {r : V → V → Hue} (hs : S ⊆ G.joints)
    (hu : ∀ i, u i ∈ S) (hi : Function.Injective u)
    (hf : (G.restrict (R.zone S)).Realizes u f p)
    (hk : ∀ i, p.Accepts i (k (u i)))
    (hm : ∀ i, m i ∈ G.nb (u i) ∧ m i ∉ R.zone S)
    (he : ∀ z ∈ S, g z = f z ∧ r z = R.channelRow S f k z)
    (ho : ∀ z ∈ G.joints, z ∉ S → ((G.nb z).image (r z)).card = 2)
    (ha : ∀ ⦃z w : V⦄ ⦃l : List V⦄, G.Arm z w l → z ∉ S →
      (w ∈ S → ∃ i, w = u i ∧ l.reverse.headD z = m i) ∧
        ArmFit l.length (g z) (r z (l.headD w)) (g w) (r w (l.reverse.headD z))) :
    G.SkelFit g r := by
  have exit {z w : V} (hz : z ∈ S) (hw : w ∈ G.nb z) (hn : w ∉ R.zone S) :
      ∃ i, z = u i ∧ w = m i := by
    have hd := mt (R.zone_touch hs hz hw).mpr hn
    have h := (ha (R.arm (hs hz) hw).reverse hd).1 hz
    rwa [List.reverse_reverse,R.head (hs hz) hw] at h
  constructor
  · intro z hz
    by_cases h : z ∈ S
    · rw [(he z h).2]
      by_cases hp : ∃ i, z = u i
      · obtain ⟨i,rfl⟩ := hp
        refine channel_port hz (hm i).2 ?_ ((hf.test i _).mpr (hk i))
        ext w
        rw [mem_insert]
        constructor
        · intro hw
          by_cases hw' : w ∈ R.zone S
          · exact .inr (G.restrict_mem.mpr ⟨R.zone_in h,hw,hw'⟩)
          obtain ⟨j,hj,hj'⟩ := exit h hw hw'
          exact .inl (hj'.trans (congrArg m (hi hj).symm))
        rintro (rfl|hw)
        · exact (hm i).1
        exact (G.restrict_mem.mp hw).2.1
      refine channel_full hz ?_ (hf.localize z
        (mem_inter.mpr ⟨(mem_filter.mp hz).1,R.zone_in h⟩) (fun i e => hp ⟨i,e⟩))
      rw [G.restrict_nb (R.zone_in h)]
      apply inter_eq_left.mpr
      intro w hw
      by_contra hn
      obtain ⟨i,hi',_⟩ := exit h hw hn
      exact hp ⟨i,hi'⟩
    exact ho z hz h
  intro z w l e
  by_cases hz : z ∈ S
  · by_cases hw : w ∈ S
    · rw [(he z hz).1,(he z hz).2,(he w hw).1,(he w hw).2]
      exact channel_inside hs hf.proper
        (fun v hv hn => hf.localize v hv (fun i h => hn (h.symm ▸ hu i))) e hz hw
    have h := (ha e.reverse hw).2.symm
    rwa [List.reverse_reverse,List.length_reverse] at h
  exact (ha e hz).2

/-- A compatible triple of links fills the frame when the intervening
shores, the common joint and the receiving zone partition the joints.
Distinct exits on the receiving side follow by reversing the arms. -/
theorem Junction.filled {u : Fin 3 → V} {D : Fin 3 → Finset V} {p : Border 3}
    (hj : R.Junction x u D p) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hs : S ⊆ G.joints) (hu : ∀ i, u i ∈ S) (hi : Function.Injective u)
    (hx : x ∉ S) (hd : ∀ i, x ∉ D i) (ht : ∀ i, Disjoint S (D i))
    (hp : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hc : ∀ z ∈ G.joints, z ∉ S → z = x ∨ ∃ i, z ∈ D i)
    (ho : (G.restrict (R.zone S)).Offers u p) : G.Filled := by
  obtain ⟨f,hf⟩ := ho
  obtain ⟨a,b,d,hb,h⟩ := hj
  choose n m F K H using fun i => (h i).2.rows
  have hni : Function.Injective n := by
    intro i j e
    by_contra ne
    have hz := (H i).enter
    rw [e] at hz
    rcases mem_insert.mp hz with h₁|h₁ <;> rcases mem_insert.mp (H j).enter with h₂|h₂
    · exact ne (hi (h₁.symm.trans h₂))
    · exact disjoint_left.mp (ht j) (h₁.symm ▸ hu i) h₂
    · exact disjoint_left.mp (ht i) (h₂.symm ▸ hu j) h₁
    exact disjoint_left.mp (hp i j ne) h₁ h₂
  obtain ⟨q,hq,he,htop⟩ := channel_source hni (fun i => (H i).source) hb
  obtain ⟨k,hk⟩ := channel_tints hi d
  obtain ⟨F',hF⟩ := channel_paste hp F
  obtain ⟨K',hK⟩ := channel_paste hp K
  let g := fun z => if z ∈ S then f z else if z = x then a else F' z
  let r := fun z => if z ∈ S then R.channelRow S f k z else if z = x then q else K' z
  have gx : g x = a := by rw [show g x = _ from ite_eq_right hx,ite_eq_left rfl]
  have rx : r x = q := by rw [show r x = _ from ite_eq_right hx,ite_eq_left rfl]
  have hS (z : V) (hz : z ∈ S) : g z = f z ∧ r z = R.channelRow S f k z :=
    ⟨ite_eq_left hz,ite_eq_left hz⟩
  have hD (i : Fin 3) (z : V) (hz : z ∈ D i) : g z = F i z ∧ r z = K i z := by
    have ho : z ∉ S := fun e => disjoint_left.mp (ht i) e hz
    have ne : z ≠ x := fun h => hd i (h ▸ hz)
    simp only [g,r,ite_eq_right ho,ite_eq_right ne,hF i z hz,hK i z hz,and_self]
  have hm (i : Fin 3) : m i ∈ G.nb (u i) ∧ m i ∉ R.zone S := by
    refine ⟨(H i).target,fun e => ?_⟩
    have hz := (R.zone_touch hs (hu i) (H i).target).mp e
    rcases mem_insert.mp (H i).leave with he'|he'
    · exact hx (he' ▸ hz)
    exact disjoint_left.mp (ht i) hz he'
  have ru (i : Fin 3) : r (u i) (m i) = d i := by
    rw [(hS _ (hu i)).2,channelRow,ite_eq_right (hm i).2,hk]
  have fit (i : Fin 3) := (H i).fit g r gx (by rw [rx,he])
    ((hS _ (hu i)).1.trans (hf.hue i)) (ru i) (hD i)
  refine (filled_iff_skelFit hl hn ⟨_,hs (hu 0)⟩).mpr ⟨g,r,?_⟩
  refine channel_finish hs hu hi hf (fun i => by rw [hk]; exact (h i).1) hm hS ?_ ?_
  · intro z hz ho
    rcases hc z hz ho with rfl|⟨i,hz'⟩
    · rwa [rx]
    rw [(hD i z hz').2]
    exact (H i).degree z hz'
  intro z w l e hz
  obtain ⟨i,hi'⟩ : ∃ i, z ∈ D i ∨ z = x ∧ l.headD w = n i := by
    rcases hc z e.left_joint hz with hz'|⟨i,hz'⟩
    · subst z
      obtain ⟨i,hi'⟩ := htop _ e.head_mem
      exact ⟨i,.inr ⟨rfl,hi'⟩⟩
    exact ⟨i,.inl hz'⟩
  obtain ⟨hw,hfit⟩ := fit i e hi'
  refine ⟨fun hw' => ⟨i,?_⟩,hfit⟩
  exact (hw.resolve_left (disjoint_left.mp (ht i) hw')).resolve_left (fun h => hx (h ▸ hw'))

/-- In a two-cut shore split at its first port, the opposite shore
provides the third channel. No simplicity of the arm graph is needed. -/
theorem BridgesAt.filled_junction {U E : Finset V} {y a b : V} {p : Border 3}
    (ha : R.BridgesAt S U x y u v D E)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hc : R.TwoCut S x y a b) (hd : [u,v,y].Nodup)
    (ho : (G.restrict U).Offers ![u,v,y] p)
    (hj : R.Junction x ![u,v,y] ![D,E,G.joints \ S] p) : G.Filled := by
  have hne : (u ≠ v ∧ u ≠ y) ∧ v ≠ y := by simpa using hd
  have hi : Function.Injective ![u,v,y] := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne.1.1 h).elim
    · exact (hne.1.2 h).elim
    · exact (hne.1.1 h.symm).elim
    · rfl
    · exact (hne.2 h).elim
    · exact (hne.1.2 h.symm).elim
    · exact (hne.2 h.symm).elim
    · rfl
  have hde : D ∪ E ⊆ S := by
    intro z hz
    rw [ha.cover,union_assoc]
    exact mem_insert_of_mem (mem_union.mpr (.inr hz))
  have hD : Disjoint D (G.joints \ S) :=
    disjoint_left.mpr fun _ h e => (mem_sdiff.mp e).2 (hde (mem_union.mpr (.inl h)))
  have hE : Disjoint E (G.joints \ S) :=
    disjoint_left.mpr fun _ h e => (mem_sdiff.mp e).2 (hde (mem_union.mpr (.inr h)))
  have hx : (x ∉ U ∧ x ∉ D) ∧ x ∉ E := by simpa only [mem_union,not_or] using ha.outside
  refine hj.filled hl hn (S := U ∩ S) (inter_subset_right.trans hc.sub) ?_ hi
    (fun h => hx.1.1 (mem_inter.mp h).1) ?_ ?_ ?_ ?_ (by rwa [ha.zone])
  · intro i
    fin_cases i
    · exact ha.hu
    · exact ha.hv
    · exact ha.hy
  · intro i
    fin_cases i
    · exact hx.1.2
    · exact hx.2
    · exact fun h => (mem_sdiff.mp h).2 hc.left
  · intro i
    fin_cases i
    · exact ha.disj.1.mono_left inter_subset_left
    · exact ha.disj.2.1.mono_left inter_subset_left
    · exact disjoint_left.mpr fun _ h e => (mem_sdiff.mp e).2 (mem_inter.mp h).2
  · intro i j h
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact ha.disj.2.2
    · exact hD
    · exact ha.disj.2.2.symm
    · exact (h rfl).elim
    · exact hE
    · exact hD.symm
    · exact hE.symm
    · exact (h rfl).elim
  intro z hz he
  by_cases hs : z ∈ S
  · rw [ha.cover,mem_insert,mem_union,mem_union] at hs
    rcases hs with h|((h|h)|h)
    · exact .inl h
    · exact (he h).elim
    · exact .inr ⟨0,h⟩
    · exact .inr ⟨1,h⟩
  exact .inr ⟨2,mem_sdiff.mpr ⟨hz,hs⟩⟩

end Chroma.Frame.Routes
end

/- ShoreTwin -/
section
/-! Each odd cycle shore lifts to two arms in the full frame.
In the exceptional five-arm arrangement the odd arm and the direct
crossing determine the six-joint example. -/
namespace Chroma.Frame
open Finset Board

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S : Finset V} {x y a b u v i j : V}

theorem Routes.TwoCut.ring_odd_arm (hc : R.TwoCut S x y a b)
    (hr : (G.restrict (R.zone S)).OddRing) :
    S = {x,y} ∧ ∃ l, G.Arm x y l ∧ l.length % 2 = 1 := by
  have hv (q : V) (hq : q ∈ S) : q ∈ (G.restrict (R.zone S)).verts :=
    mem_inter.mpr ⟨R.zone_sub hc.sub (R.zone_in hq),R.zone_in hq⟩
  have he : S = {x,y} := by
    refine Subset.antisymm ?_ (insert_subset hc.left (singleton_subset_iff.mpr hc.right))
    intro q hq
    rw [mem_insert,mem_singleton]
    by_contra! h
    have hd := (hr.topRoot (hv q hq)).degree
    rw [hc.off_nb hq h.1 h.2,mem_joints.mp (hc.sub hq)] at hd
    contradiction
  obtain ⟨l,r,p,ho,_⟩ := hr.arcs (hv _ hc.left) (hv _ hc.right) hc.src_ne
  refine ⟨he,l,⟨mem_joints.mp (hc.sub hc.left),mem_joints.mp (hc.sub hc.right),p.ndl,
    p.left.copy_inside (G.restrict_sub _ _ p.left.head_mem) ?_⟩,ho⟩
  intro q hq
  have hz : q ∈ R.zone S := (mem_inter.mp (p.left.in_verts hq)).2
  have hq' : q ∉ S := by
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp p.ndl
    rw [he,mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact hx (List.mem_append_left _ hq)
    · exact (List.nodup_append.mp hn).2.2 _ hq _ (List.mem_singleton.mpr rfl) rfl
  rw [G.restrict_nb hz,inter_eq_left.mpr (R.zone_inside hc.sub hz hq')]

theorem CutBad.five_twin (h : CutBad R) (hc : R.TwoCut S x y a b)
    (hs : S = {x,u,v,y}) (p : G.FiveArms x y u v [] [] [] [i] [j])
    (hr : (G.restrict (R.zone (G.joints \ S))).OddRing)
    (ha : R.dst y b ∈ (G.restrict (R.zone (G.joints \ S))).nb (R.dst x a))
    (hi : R.width x a = 1) (hj : R.width y b = 0) : False := by
  obtain ⟨he,ho⟩ := hc.reverse.swap.ring_odd_arm hr
  have hc4 : S.card = 4 := by
    rw [hs]
    simpa using List.toFinset_card_of_nodup p.nd
  have hc6 : G.joints.card = 6 := by
    have hn := card_sdiff_of_subset hc.sub
    rw [he,card_pair hc.dst_ne.symm,hc4] at hn
    omega
  have hv : G.joints = {u,R.dst y b,v,x,R.dst x a,y} := by
    rw [← sdiff_union_of_subset hc.sub,he,hs]
    ext q
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp hi
  have hp := R.arm (hc.sub hc.left) hc.first
  have hq := R.arm (hc.sub hc.right) hc.second
  rw [hw] at hp
  rw [List.length_eq_zero_iff.mp hj] at hq
  exact h.absent (.inr ⟨R,.inl (.inr (.inr (.inr
    (twin_of_arms_local R hc6 hv p.uv.head_mem p.yu.reverse.head_mem
      (G.symm (G.restrict_sub _ _ ha)) hq.reverse.head_mem p.vy.head_mem
      ⟨i,p.xu.reverse⟩ ⟨j,p.xv.reverse⟩ ⟨w,hp⟩ ho))))⟩)

end Chroma.Frame
end
