import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part07
import Conjectures.ArxivProblems.FourHomogeneous.Part09
import Conjectures.ArxivProblems.FourHomogeneous.Part10
import Conjectures.ArxivProblems.FourHomogeneous.Part12
import Conjectures.ArxivProblems.FourHomogeneous.Part14
import Conjectures.ArxivProblems.FourHomogeneous.Part16
import Conjectures.ArxivProblems.FourHomogeneous.Part18
import Conjectures.ArxivProblems.FourHomogeneous.Part19
import Conjectures.ArxivProblems.FourHomogeneous.Part20
import Conjectures.ArxivProblems.FourHomogeneous.Part21
import Conjectures.ArxivProblems.FourHomogeneous.Part23
import Conjectures.ArxivProblems.FourHomogeneous.Part24

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- FiveClosed -/
section
/-! A good shore cannot have the five-arm configuration. Consequently
the other shore in every such cut is an odd ring. -/
namespace Chroma.Frame.CutBad
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S : Finset V} {x y a b u v : V} {L N T P Q : List V}
  (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
  (hf : (G.restrict (R.zone S)).Filled)
include h kc hc hf

theorem no_five (he : S = {x,u,v,y}) (p : G.FiveArms x y u v L N T P Q) : False := by
  rcases h.five_cases hc he p with f | f | ⟨⟨i,j,q⟩,hs⟩ | ⟨⟨i,j,q⟩,hs⟩
  · exact h.not_fake kc hc hf (by decide) f
  · exact h.not_fake kc hc hf (by decide) f
  · obtain ⟨hr,ha,hi,hj⟩ := h.five_end kc hc hf hs
    exact h.five_twin hc he q hr ha hi hj
  · have he' : S = {y,u,v,x} := by
      ext z
      simp only [he,mem_insert,mem_singleton]
      tauto
    obtain ⟨hr,ha,hi,hj⟩ := h.five_end kc hc.swap hf hs
    exact h.five_twin hc.swap he' q hr ha hi hj

theorem odd_opposite : (G.restrict (R.zone (G.joints \ S))).OddRing := by
  by_contra hn
  obtain ⟨u,v,L,N,T,P,Q,he,p⟩ := h.five_of_nonring kc hc hf hn
  exact h.no_five kc hc hf he p

end Chroma.Frame.CutBad
end

/- Hub -/
section
/-! The two channels at a singleton root. With two rings the shore
simulates one mark. With one ring and one edge, the two orientations
of the finite port assignment impose contradictory parities. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G H : Frame V} {R : G.Routes}
  {x y p q r t a b : V} {S D E : Finset V}
  {u v i j k l s w : Hue}

/-- A coloured channel supplies a neighbour at each end, and remains
valid inside when pasted into a colouring with the specified ends. -/
private structure HubInk (G : Frame V) (x y : V) (D : Finset V) (p q : V)
    (u v i j : Hue) : Prop where
  left : p ∈ G.nb x
  right : q ∈ G.nb y
  sub : D ⊆ G.verts
  out₁ : x ∉ D
  out₂ : y ∉ D
  first : p = y ∨ p ∈ D
  last : q = x ∨ q ∈ D
  close : ∀ z ∈ D, G.nb z ⊆ insert x (insert y D)
  paint : ∃ c : V → Hue, ∀ f : V → Hue, f x = u → f y = v → (∀ z ∈ D, f z = c z) →
    f p = i ∧ f q = j ∧ ∀ z ∈ D, (∀ n ∈ G.nb z, f z ≠ f n) ∧ G.Local f z

private theorem hub_cover (hl : G.Linked 1)
    (d : HubInk G x y D p q u v i j) (e : HubInk G x y E r t u v k l)
    (hx : G.nb x = {p,r}) (hy : G.nb y = {q,t}) :
    ∀ z ∈ G.verts, z = x ∨ z = y ∨ z ∈ D ∨ z ∈ E := by
  let T := insert x (insert y (D ∪ E))
  have hs : T ⊆ G.verts :=
    insert_subset (G.src d.left) (insert_subset (G.src d.right) (union_subset d.sub e.sub))
  suffices G.verts ⊆ T from fun z hz => by
    simpa only [T,mem_insert,mem_union] using this hz
  by_contra hn
  obtain ⟨z,hz,n,he,ho⟩ := hl.exists_exit ⟨hs,hn⟩ ⟨x,mem_insert_self ..⟩
  apply ho
  simp only [T,mem_insert,mem_union] at hz ⊢
  rcases hz with rfl|rfl|hz|hz
  · rw [hx,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact .inr (d.first.imp_right Or.inl)
    · exact .inr (e.first.imp_right Or.inr)
  · rw [hy,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact d.last.imp_right (fun h => .inr (.inl h))
    · exact e.last.imp_right (fun h => .inr (.inr h))
  · have hm := d.close z hz he
    rw [mem_insert,mem_insert] at hm
    exact hm.imp_right (fun h => h.imp_right Or.inl)
  · have hm := e.close z hz he
    rw [mem_insert,mem_insert] at hm
    exact hm.imp_right (fun h => h.imp_right Or.inr)

private theorem hub_join (hl : G.Linked 1) (hxy : x ≠ y)
    (hx : (G.nb x).card = 2) (hy : (G.nb y).card = 2)
    (d : HubInk G x y D p q u v i j) (e : HubInk G x y E r t u v k l)
    (hd : Disjoint D E) (hp : p ≠ r) (hq : q ≠ t)
    (hu : u ≠ s ∧ u ≠ i ∧ u ≠ k ∧ ({s,i,k} : Finset Hue).card = 2)
    (hv : v ≠ w ∧ v ≠ j ∧ v ≠ l ∧ ({w,j,l} : Finset Hue).card = 2) :
    G.PortState x y u s v w := by
  have nx : G.nb x = {p,r} :=
    (eq_of_subset_of_card_le (insert_subset d.left (singleton_subset_iff.mpr e.left))
      (by rw [hx,card_pair hp])).symm
  have ny : G.nb y = {q,t} :=
    (eq_of_subset_of_card_le (insert_subset d.right (singleton_subset_iff.mpr e.right))
      (by rw [hy,card_pair hq])).symm
  have cov := hub_cover hl d e nx ny
  obtain ⟨c,hc⟩ := d.paint
  obtain ⟨g,hg⟩ := e.paint
  let f := fun z => if z = x then u else if z = y then v else if z ∈ D then c z else g z
  have fx : f x = u := ite_eq_left rfl
  have fy : f y = v := by unfold f; rw [ite_eq_right hxy.symm,ite_eq_left rfl]
  have fd (z : V) (hz : z ∈ D) : f z = c z := by
    have n₁ : z ≠ x := fun h => d.out₁ (h ▸ hz)
    have n₂ : z ≠ y := fun h => d.out₂ (h ▸ hz)
    unfold f; rw [ite_eq_right n₁,ite_eq_right n₂,ite_eq_left hz]
  have fe (z : V) (hz : z ∈ E) : f z = g z := by
    have n₁ : z ≠ x := fun h => e.out₁ (h ▸ hz)
    have n₂ : z ≠ y := fun h => e.out₂ (h ▸ hz)
    have n₃ : z ∉ D := fun h => disjoint_left.mp hd h hz
    unfold f; rw [ite_eq_right n₁,ite_eq_right n₂,ite_eq_right n₃]
  obtain ⟨fp,fq,dc⟩ := hc f fx fy fd
  obtain ⟨fr,ft,ec⟩ := hg f fx fy fe
  refine ⟨f,⟨?_,⟨fx ▸ hu.1,?_⟩,⟨fy ▸ hv.1,?_⟩,?_⟩,fx,fy⟩
  · intro z n he
    rcases cov z (G.src he) with rfl|rfl|hz|hz
    · rw [nx,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · rw [fx,fp]; exact hu.2.1
      · rw [fx,fr]; exact hu.2.2.1
    · rw [ny,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · rw [fy,fq]; exact hv.2.1
      · rw [fy,ft]; exact hv.2.2.1
    · exact (dc z hz).1 n he
    · exact (ec z hz).1 n he
  · rw [ite_eq_left hx,nx,image_insert,image_singleton,fp,fr]
    exact hu.2.2.2
  · rw [ite_eq_left hy,ny,image_insert,image_singleton,fq,ft]
    exact hv.2.2.2
  · intro z hz nz mz
    exact ((cov z hz).resolve_left nz).resolve_left mz |>.elim
      (fun h => (dc z h).2) (fun h => (ec z h).2)

private theorem hub_edge (he : y ∈ G.nb x) : HubInk G x y ∅ y x u v v u := by
  refine ⟨he,G.symm he,empty_subset _,notMem_empty _,notMem_empty _,.inl rfl,.inl rfl,
    fun z hz => (notMem_empty z hz).elim,fun _ => 0,?_⟩
  exact fun _ hx hy _ => ⟨hy,hx,fun z hz => (notMem_empty z hz).elim⟩

private theorem hub_tip {c f : V → Hue} (hc : H.Proper c) (hp : H.Front c p u)
    (hd : (H.nb p).card = 2) (ho : x ∉ H.nb p) (hn : G.nb p = insert x (H.nb p))
    (hx : f x = u) (hf : f p = c p) (hg : ∀ z ∈ H.nb p, f z = c z) :
    (∀ z ∈ G.nb p, f p ≠ f z) ∧ G.Local f p := by
  constructor
  · intro z hz
    rw [hn,mem_insert] at hz
    rw [hf]
    rcases hz with rfl|hz
    · rw [hx]; exact hp.1
    · rw [hg z hz]; exact hc hz
  · have h := hp.2
    rw [ite_eq_left hd] at h
    rw [Local,hn,card_insert_of_notMem ho,hd,ite_eq_left (by decide : 2 + 1 = 3),
      image_insert,hx,image_congr hg]
    exact h

private theorem hub_ring (hc : R.TwoCut S x y a b)
    (hd : R.TwoCut D p q x y) (hs : D ⊆ S)
    (hp : (G.restrict (R.zone D)).PortState p q i u j v) :
    HubInk (G.restrict (R.zone S)) x y (R.zone D) p q u v i j := by
  let X := G.restrict (R.zone S)
  let H := G.restrict (R.zone D)
  have sub := R.zone_mono hs
  have pp := R.zone_in hd.left
  have qq := R.zone_in hd.right
  have hx := R.zone_in hc.left
  have hy := R.zone_in hc.right
  have off (z : V) (hz : z ∈ R.zone D) (hzp : z ≠ p) (hzq : z ≠ q) :
      H.nb z = G.nb z := by
    by_cases h : z ∈ D
    · exact hd.off_nb h hzp hzq
    unfold H
    rw [G.restrict_nb hz,inter_eq_left.mpr (R.zone_inside hd.sub hz h)]
  have close (z : V) (hz : z ∈ R.zone D) : G.nb z ⊆ insert x (insert y (R.zone D)) := by
    have inside (w : V) : H.nb w ⊆ R.zone D := fun _ he => (G.restrict_mem.mp he).2.2
    by_cases e : z = p
    · subst z
      rw [hd.port_nb]
      exact insert_subset (mem_insert_self ..)
        ((inside p).trans ((subset_insert ..).trans (subset_insert ..)))
    by_cases e' : z = q
    · subst z
      rw [hd.swap.port_nb]
      exact (insert_subset (mem_insert_self ..) ((inside q).trans (subset_insert ..))).trans
        (subset_insert ..)
    rw [← off z hz e e']
    exact (inside z).trans ((subset_insert ..).trans (subset_insert ..))
  have full (z : V) (hz : z ∈ R.zone D) : X.nb z = G.nb z := by
    unfold X
    rw [G.restrict_nb (sub hz),
      inter_eq_left.mpr ((close z hz).trans (insert_subset hx (insert_subset hy sub)))]
  obtain ⟨c,hc',h₁,h₂⟩ := hp
  refine ⟨G.restrict_mem.mpr ⟨hx,G.symm hd.first,sub pp⟩,
    G.restrict_mem.mpr ⟨hy,G.symm hd.second,sub qq⟩,?_,hd.first_out,hd.swap.first_out,
    .inr pp,.inr qq,fun z hz => (G.restrict_sub _ _).trans (close z hz),c,?_⟩
  · rw [G.restrict_verts hc.shore_ssub.1]
    exact sub
  intro f fx fy hf
  have same (z : V) : ∀ n ∈ H.nb z, f n = c n :=
    fun n hn => hf n (G.restrict_mem.mp hn).2.2
  refine ⟨(hf p pp).trans h₁,(hf q qq).trans h₂,?_⟩
  intro z hz
  by_cases e : z = p
  · subst z
    exact hub_tip hc'.proper hc'.left hd.port_card
      (fun he => hd.first_out (G.restrict_mem.mp he).2.2)
      ((full p pp).trans hd.port_nb) fx (hf p pp) (same p)
  by_cases e' : z = q
  · subst z
    exact hub_tip hc'.proper hc'.right hd.swap.port_card
      (fun he => hd.swap.first_out (G.restrict_mem.mp he).2.2)
      ((full q qq).trans hd.swap.port_nb) fy (hf q qq) (same q)
  have hn := (off z hz e e').trans (full z hz).symm
  constructor
  · intro n he
    rw [← hn] at he
    rw [hf z hz,same z n he]
    exact hc'.proper he
  · have hm : z ∈ H.verts := mem_inter.mpr ⟨R.zone_sub hd.sub hz,hz⟩
    change X.Local f z
    rw [Local,← hn,hf z hz,image_congr (same z)]
    exact hc'.rest z hm e e'

private theorem hub_double (hl : G.Linked 2) (hc : R.TwoCut S x y a b)
    (hd : R.TwoCut D p q x y) (hs : D ⊆ S) (hr : (G.restrict (R.zone D)).OddRing)
    (he : R.TwoCut E r t x y) (hs' : E ⊆ S) (hr' : (G.restrict (R.zone E)).OddRing)
    (hne : Disjoint D E) : (G.restrict (R.zone S)).Fake x y 1 := by
  have hp : (G.restrict (R.zone D)).PortState p q topHue 0 1 0 :=
    hr.ports (mem_inter.mpr ⟨G.src hd.first,R.zone_in hd.left⟩)
      (mem_inter.mpr ⟨G.src hd.second,R.zone_in hd.right⟩) hd.src_ne
      (b := 0) (by decide) (by decide) (by decide) (.inr rfl) (.inr (.inl rfl))
  have hq : (G.restrict (R.zone E)).PortState t r topHue 0 1 0 :=
    hr'.ports (mem_inter.mpr ⟨G.src he.second,R.zone_in he.right⟩)
      (mem_inter.mpr ⟨G.src he.first,R.zone_in he.left⟩) he.src_ne.symm
      (b := 0) (by decide) (by decide) (by decide) (.inr rfl) (.inr (.inl rfl))
  have d := hub_ring hc hd hs hp
  have e := hub_ring hc he hs' hq.swap
  have ht : E ⊆ G.joints \ D := fun z hz =>
    mem_sdiff.mpr ⟨he.sub hz,fun h => disjoint_left.mp hne h hz⟩
  have dis : Disjoint (R.zone D) (R.zone E) := disjoint_left.mpr
    fun _ h₁ h₂ => (mem_sdiff.mp (R.zone_sub_residue hd.sub ht h₂)).2 h₁
  have n₁ : p ≠ r := fun h => disjoint_left.mp hne hd.left (h.symm ▸ he.left)
  have n₂ : q ≠ t := fun h => disjoint_left.mp hne hd.right (h.symm ▸ he.right)
  apply (Fake.one_iff (a := 0) (b := 1) (by decide) (by decide) (by decide)).mpr
  refine ⟨?_,?_,?_⟩ <;>
    exact hub_join (hc.linked hl) hc.src_ne hc.port_card hc.swap.port_card d e dis n₁ n₂
      (by decide) (by decide)

private theorem hub_states (hl : G.Linked 2) (hc : R.TwoCut S x y a b)
    (hd : R.TwoCut D p q x y) (hs : D ⊆ S) (hr : (G.restrict (R.zone D)).OddRing)
    (he : y ∈ G.nb x) :
    (G.restrict (R.zone S)).PortState x y 0 topHue 1 0 ∧
    (G.restrict (R.zone S)).PortState x y 0 2 1 0 := by
  have hp : (G.restrict (R.zone D)).PortState q p topHue 1 1 0 :=
    hr.ports (mem_inter.mpr ⟨G.src hd.second,R.zone_in hd.right⟩)
      (mem_inter.mpr ⟨G.src hd.first,R.zone_in hd.left⟩) hd.src_ne.symm
      (b := 0) (by decide) (by decide) (by decide) (.inl rfl) (.inr (.inl rfl))
  have d := hub_ring hc hd hs hp.swap
  have e : HubInk (G.restrict (R.zone S)) x y ∅ y x 0 1 1 0 :=
    hub_edge (G.restrict_mem.mpr ⟨R.zone_in hc.left,he,R.zone_in hc.right⟩)
  have n₁ : p ≠ y := fun h => hd.swap.first_out (h ▸ R.zone_in hd.left)
  have n₂ : q ≠ x := fun h => hd.first_out (h ▸ R.zone_in hd.right)
  constructor <;>
    exact hub_join (hc.linked hl) hc.src_ne hc.port_card hc.swap.port_card d e
      (by simp) n₁ n₂ (by decide) (by decide)

namespace CutBad
variable (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
  (hf : (G.restrict (R.zone S)).Filled)
include h kc

private theorem hub_shape (hd : R.Channel x y D)
    (hx : G.DirectTo x y D) (hy : G.DirectTo y x D) :
    (D = ∅ ∧ y ∈ G.nb x) ∨ ∃ p q, R.TwoCut D p q x y ∧ (G.restrict (R.zone D)).OddRing := by
  rcases hd with ⟨hd,L,hl,_⟩|⟨p,q,L,M,hd,hl,hm,_,_,hb⟩
  · obtain rfl := hx (mem_insert_self ..) hl
    exact .inl ⟨hd,hl.head_mem⟩
  obtain rfl := List.reverse_eq_nil_iff.mp (hx (mem_insert_of_mem hd.left) hl.reverse)
  obtain rfl := List.reverse_eq_nil_iff.mp (hy (mem_insert_of_mem hd.right) hm.reverse)
  have hg := (h.good_iff_other_bad kc hd.reverse).mpr (by
    rw [Finset.sdiff_sdiff_eq_self hd.sub]
    exact hb)
  have hr := h.odd_opposite kc hd.reverse hg
  rw [Finset.sdiff_sdiff_eq_self hd.sub] at hr
  exact .inr ⟨p,q,hd,hr⟩

include hc hf

private theorem hub_direct (hd : R.TwoCut D p q x y) (hs : D ⊆ S)
    (hr : (G.restrict (R.zone D)).OddRing) (he : y ∈ G.nb x) : False := by
  let Z := G.restrict (R.zone (G.joints \ S))
  have hz : R.dst x a ∈ Z.verts := mem_inter.mpr ⟨G.src hc.reverse.first,R.zone_in hc.reverse.left⟩
  have hw : R.dst y b ∈ Z.verts := mem_inter.mpr ⟨G.src hc.reverse.second,R.zone_in hc.reverse.right⟩
  have odd := h.odd_opposite kc hc hf
  have f := hub_states h.linked hc hd hs hr he
  have g := hub_states h.linked hc.swap hd.swap hs hr (G.symm he)
  have left := odd.forces_parity hz hw hc.dst_ne f.1 f.2 (h.no_pair hc)
  have right := odd.forces_parity hw hz hc.dst_ne.symm g.1 g.2
    (m := R.width y b) (n := R.width x a) (fun e => h.no_pair hc e.swap)
  exact (by decide : (1 : ℕ) ≠ 0) (left.1.symm.trans right.2.1)

theorem no_hub (ha : R.BridgesAt S {y} x y y y D E) : False := by
  have hn : ¬ (G.restrict {y}).OddRing := by
    intro hr
    have hy : y ∈ (G.restrict {y}).verts :=
      mem_inter.mpr ⟨G.src hc.second,mem_singleton_self _⟩
    have hs : (G.restrict {y}).nb y ⊆ {y} := fun _ e => (G.restrict_mem.mp e).2.2
    have hle := card_le_card hs
    rw [hr.degree hy,card_singleton] at hle
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hle
  have hs : D ⊆ S := by
    rw [ha.cover]
    exact (subset_union_right.trans subset_union_left).trans (subset_insert ..)
  have ht : E ⊆ S := by
    rw [ha.cover]
    exact subset_union_right.trans (subset_insert ..)
  obtain ⟨xd,xe⟩ := ha.single rfl
  obtain ⟨yd,ye⟩ := ha.direct hn
  rcases h.hub_shape kc ha.left xd yd with ⟨hd,ed⟩|⟨p,q,hd,rd⟩ <;>
    rcases h.hub_shape kc ha.right xe ye with ⟨he,ee⟩|⟨r,t,he,re⟩
  · have hne := (ha.shape.resolve_right (by simp)).2.2.2
    simp [hd,he] at hne
  · exact h.hub_direct kc hc hf he ht re ed
  · exact h.hub_direct kc hc hf hd hs rd ee
  · exact h.not_fake kc hc hf (by decide)
      (hub_double h.linked hc hd hs rd he ht re ha.disj.2.2)

end CutBad
end Chroma.Frame
end

/- Loom -/
section
/-! Three channels from one joint to three distinct ports. Put the top
hue on the third port. Each of the first two channels contains an odd
ring, and can transmit any finite pair containing one prescribed hue. -/
namespace Chroma.Frame.CutBad
open Finset

private theorem loom_free : ∀ a f : Hue, ∃ b, b ≠ topHue ∧ b ≠ a ∧ b ≠ f :=
  by decide +kernel

private theorem loom_mark {a b : Hue} (ha : a ≠ topHue) (hb : b ≠ topHue) (hab : a ≠ b) :
    ArmFit 1 a b topHue b := by
  refine armFit_one.mpr ⟨hab,hb.symm,hb,hb,rfl,?_⟩
  rw [pair_comm a topHue,insert_idem,card_pair ha.symm]

private theorem loom_short {m : ℕ} (hm : m ≤ 1) {a b : Hue} (ha : a ≠ topHue)
    (hb : b ≠ topHue) (hab : a ≠ b) :
    ∃ u z, (u = topHue ∨ u = b) ∧ (z = a ∨ z = b) ∧ ArmFit m a u topHue z := by
  rcases show m = 0 ∨ m = 1 by omega with e | e
  · exact ⟨topHue,a,.inl rfl,.inl rfl,by rw [e]; exact armFit_zero.mpr ⟨ha,rfl,rfl⟩⟩
  · exact ⟨b,b,.inr rfl,.inr rfl,by rw [e]; exact loom_mark ha hb hab⟩

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {x : V} {t : Fin 3 → V} {M : Fin 3 → Finset V} {p : Border 3} {i j k : Fin 3}

private def LoomEdge (R : G.Routes) (x : V) (t : Fin 3 → V) (M : Fin 3 → Finset V)
    (p : Border 3) (i : Fin 3) (a b : Hue) : Prop :=
  ∃ d, p.Accepts i d ∧ R.Link x (t i) (M i) a b (p i).1 d

private theorem loom_ring (h : CutBad R) (kc : G.Below)
    {S : Finset V} {u v a b : V} (hc : R.TwoCut S u v a b)
    (hb : ¬ (G.restrict (R.zone S)).Filled) :
    (G.restrict (R.zone S)).OddRing ∧ u ∈ (G.restrict (R.zone S)).verts ∧
      v ∈ (G.restrict (R.zone S)).verts := by
  have hf := (h.good_iff_other_bad kc hc.reverse).mpr (by rwa [Finset.sdiff_sdiff_eq_self hc.sub])
  have hr := h.odd_opposite kc hc.reverse hf
  rw [Finset.sdiff_sdiff_eq_self hc.sub] at hr
  exact ⟨hr,mem_inter.mpr ⟨G.src hc.first,R.zone_in hc.left⟩,
    mem_inter.mpr ⟨G.src hc.second,R.zone_in hc.right⟩⟩

/-- An odd ring accepts the finite hue arriving at its top port whenever
that hue occurs in the pair alternating along the opposite arm. -/
private theorem loom_finite (h : CutBad R) (kc : G.Below)
    (hc : R.Channel x (t i) (M i)) (hn : (M i).Nonempty) (ht : p.Accepts i topHue) :
    ∃ z, z ≠ topHue ∧ ∀ a b, a ≠ topHue → b ≠ topHue → a ≠ b →
      z = a ∨ z = b → LoomEdge R x t M p i a b := by
  rcases hc with ⟨he,_⟩ | ⟨u,v,l,m,cut,hl,hm,hL,hM,hb⟩
  · exact (hn.ne_empty he).elim
  obtain ⟨hr,hu,hv⟩ := loom_ring h kc cut hb
  obtain ⟨r,hrf,hra,hrb⟩ := loom_free (p i).1 (p i).2
  obtain ⟨d,z,hd,_,hfit⟩ := loom_short hM ht.1.symm hrf hra.symm
  refine ⟨z,hfit.2.1.symm,fun a b ha hb' hab hz => ⟨d,⟨hfit.1.symm,?_⟩,
    .inr ⟨u,v,l,m,cut,hl,hm,?_⟩⟩⟩
  · rcases hd with rfl | rfl
    · exact ht.2
    · exact hrb
  obtain ⟨w,s,hw,hs,hws,hz',hf⟩ : ∃ w s, w ≠ topHue ∧ s ≠ topHue ∧ w ≠ s ∧
      (z = w ∨ z = s) ∧ ArmFit l.length a b w s := by
    by_cases he : l.length = 0
    · exact ⟨b,a,hb',ha,hab.symm,hz.symm,by rw [he]; exact armFit_zero.mpr ⟨hab,rfl,rfl⟩⟩
    refine ⟨a,b,ha,hb',hab,hz,?_⟩
    rw [show l.length = 1 by omega,armFit_one,insert_eq_of_mem (mem_singleton_self a),card_pair ha.symm]
    exact ⟨hab,hab,hb',hb',rfl,rfl⟩
  obtain ⟨c,hc,hv',hu'⟩ := hr.ports hv hu cut.src_ne.symm hw hs hws hz' (t := s) (.inr (.inl rfl))
  exact ⟨c,s,z,hc.swap,by rw [hu']; exact hf,by rw [hv']; exact hfit⟩

/-- At the top port, an intervening odd ring can reproduce the effect of
the arm nearest the joint. Give the far end of the ring the finite hue
seen by its near end. -/
private theorem loom_top (h : CutBad R) (kc : G.Below)
    (hc : R.Channel x (t k) (M k)) (ht : (p k).1 = topHue) :
    ∃ n ≤ 1, ∀ a b s, s ≠ (p k).2 → ArmFit n a b topHue s → LoomEdge R x t M p k a b := by
  unfold LoomEdge Border.Accepts
  rw [ht]
  rcases hc with ⟨he,l,hl,hL⟩ | ⟨u,v,l,m,cut,hl,hm,hL,hM,hb⟩
  · exact ⟨l.length,hL,fun a b s hs hf => ⟨s,⟨hf.2.1.symm,hs⟩,.inl ⟨he,l,hl,hf⟩⟩⟩
  obtain ⟨hr,hu,hv⟩ := loom_ring h kc cut hb
  refine ⟨l.length,hL,fun a b s hs hf => ?_⟩
  obtain ⟨r,hrf,hrs,hrb⟩ := loom_free s (p k).2
  obtain ⟨e,d,he,hd,hm'⟩ := loom_short hM hf.2.1.symm hrf hrs.symm
  obtain ⟨c,hc,hu',hv'⟩ := hr.ports hu hv cut.src_ne hf.2.1.symm hrf hrs.symm (s := s)
    (.inl rfl) (he.imp id Or.inl)
  refine ⟨d,⟨hm'.2.1.symm,?_⟩,.inr ⟨u,v,l,m,cut,hl,hm,c,s,e,hc,?_,?_⟩⟩
  · rcases hd with rfl | rfl
    · exact hs
    · exact hrb
  · rw [hu']
    exact hf
  · rw [hv']
    exact hm'.symm

private theorem loom_indices : ∀ i j : Fin 3, i ≠ j →
    ∃ k, i ≠ k ∧ j ≠ k ∧ (univ : Finset (Fin 3)) = {i,j,k} := by decide +kernel

private theorem loom_join (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hu : (univ : Finset (Fin 3)) = {i,j,k}) {a b c d : Hue}
    (hi : LoomEdge R x t M p i a b) (hj : LoomEdge R x t M p j a c)
    (hk : LoomEdge R x t M p k a d) (hn : ({b,c,d} : Finset Hue).card = 2) :
    R.Junction x t M p := by
  let r := fun n => if n = i then b else if n = j then c else d
  have ri : r i = b := ite_eq_left rfl
  have rj : r j = c := by simp [r,hij.symm]
  have rk : r k = d := by simp [r,hik.symm,hjk.symm]
  have hall (n : Fin 3) : LoomEdge R x t M p n a (r n) := by
    have h := mem_univ n
    rw [hu,mem_insert,mem_insert,mem_singleton] at h
    rcases h with hn | hn | hn
    · rw [hn,ri]
      exact hi
    · rw [hn,rj]
      exact hj
    · rw [hn,rk]
      exact hk
  unfold LoomEdge at hall
  choose e he using hall
  refine ⟨a,r,e,?_,he⟩
  have eq : (univ.image r).card = 2 := by
    rw [hu,image_insert,image_insert,image_singleton,ri,rj,rk]
    exact hn
  rwa [show (univ : Finset (Fin 3)) = {0,1,2} by decide,image_insert,image_insert,
    image_singleton] at eq

private theorem loom_pair {z w : Hue} (hz : z ≠ topHue) (hw : w ≠ topHue) (f : Hue) :
    ∃ a b : Hue, a ≠ topHue ∧ a ≠ f ∧ b ≠ topHue ∧ a ≠ b ∧
      (z = a ∨ z = b) ∧ (w = a ∨ w = b) := by
  by_cases e : z = w
  · subst w
    obtain ⟨a,ha,haz,haf⟩ := loom_free z f
    exact ⟨a,z,ha,haf,hz,haz,.inr rfl,.inr rfl⟩
  by_cases hf : z = f
  · subst f
    exact ⟨w,z,hw,Ne.symm e,hz,Ne.symm e,.inr rfl,.inl rfl⟩
  exact ⟨z,w,hz,hf,hw,e,.inl rfl,.inr rfl⟩

/-- If the third channel sends the top hue, match the finite pairs on
the other two. Otherwise fix the joint at the first prescribed hue,
leaving its return hue free to complete a two-element set. -/
theorem junction (h : CutBad R) (kc : G.Below) {H : Frame V}
    (ht : Function.Injective t) (hd : ∀ i, (H.nb (t i)).card = 2) (hr : H.TopRootAll)
    (hc : ∀ i, R.Channel x (t i) (M i))
    (hm : ∃ i j, i ≠ j ∧ (M i).Nonempty ∧ (M j).Nonempty) :
    ∃ p, H.Offers t p ∧ R.Junction x t M p := by
  obtain ⟨i,j,hij,hmi,hmj⟩ := hm
  obtain ⟨k,hik,hjk,hu⟩ := loom_indices i j hij
  have hv (n : Fin 3) : t n ∈ H.verts := by
    obtain ⟨_,he⟩ := card_pos.mp (show 0 < (H.nb (t n)).card by rw [hd]; decide)
    exact H.src he
  obtain ⟨g,_,_,hg,hp,_,hl⟩ := hr (t k) (hv k) (hd k)
  obtain ⟨p,hp'⟩ := exists_realizes hp (fun _ hy hy' => hl _ hy (hy' k)) hd
  refine ⟨p,⟨g,hp'⟩,?_⟩
  have ha (n : Fin 3) (hn : n ≠ k) : p.Accepts n topHue :=
    (hp'.test n _).mp ((hl _ (hv n) (ht.ne hn)).front_top (hd n).le)
  obtain ⟨z,hz,hi⟩ := loom_finite h kc (hc i) hmi (ha i hik)
  obtain ⟨w,hw,hj⟩ := loom_finite h kc (hc j) hmj (ha j hjk)
  obtain ⟨n,hn,hk⟩ := loom_top h kc (hc k) ((hp'.hue k).symm.trans hg)
  rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
  · obtain ⟨a,b,ha,haf,hb,hab,hza,hwa⟩ := loom_pair hz hw (p k).2
    exact loom_join hij hik hjk hu (hi a b ha hb hab hza) (hj a b ha hb hab hwa)
      (hk a topHue a haf (armFit_zero.mpr ⟨ha,rfl,rfl⟩)) (by rw [insert_idem,card_pair hb])
  obtain ⟨d,hd',hdz,hdf⟩ := loom_free z (p k).2
  have hk' := hk z d d hdf (loom_mark hz hd' hdz.symm)
  by_cases he : w = z ∨ w = d
  · obtain ⟨b,hb,hbz,hbd⟩ := loom_free z d
    exact loom_join hij hik hjk hu (hi z b hz hb hbz.symm (.inl rfl))
      (hj z d hz hd' hdz.symm he) hk' (by rw [insert_eq_of_mem (mem_singleton_self d),card_pair hbd])
  obtain ⟨hwz,hwd⟩ := not_or.mp he
  exact loom_join hij hik hjk hu (hi z w hz hw (Ne.symm hwz) (.inl rfl))
    (hj z w hz hw (Ne.symm hwz) (.inr rfl)) hk' (by rw [insert_idem,card_pair hwd])

end Chroma.Frame.CutBad
end

/- KCChannels -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {x y a b u v : V} {S U D E : Finset V}

namespace Routes

theorem Channel.target_out (hn : R.Channel x u D) (hx : x ∉ U) (hd : Disjoint U D) :
    ∃ z ∉ U, ∃ l, G.Arm u z l := by
  rcases hn with ⟨_,l,p,_⟩|⟨o,q,l,m,ht,_,p,_⟩
  · exact ⟨x,hx,_,p.reverse⟩
  · exact ⟨q,fun hh => disjoint_left.mp hd hh ht.right,_,p.reverse⟩

theorem Channel.empty_direct (hn : R.Channel x u ∅)
    (hd : G.DirectTo u x ∅) : G.Arm x u [] := by
  rcases hn with ⟨_,l,p,_⟩|⟨o,q,l,m,ht,_⟩
  · have he := hd (mem_insert_self _ _) p.reverse
    have : l = [] := by simpa using he
    rwa [this] at p
  · exact (notMem_empty _ ht.left).elim

namespace BridgesAt
variable (hc : R.TwoCut S x y a b) (ha : R.BridgesAt S U x y u v D E)
include ha

theorem outside_left : x ∉ U :=
  fun e => ha.outside (mem_union_left _ (mem_union_left _ e))

include hc in
theorem inner_port (hl : (G.restrict U).Linked 2) (hn : 2 ≤ U.card)
    {z : V} (hz : z ∈ U ∩ S) (he : ∃ w ∉ U, ∃ l, G.Arm z w l) :
    ((G.restrict U).nb z).card = 2 := by
  obtain ⟨w,hw,l,p⟩ := he
  have sub := G.restrict_sub U z
  have hs : (G.restrict U).nb z ⊂ G.nb z := by
    refine ⟨sub,fun hh => hw ?_⟩
    have hy := (G.restrict_mem.mp (hh p.head_mem)).2.2
    rw [← ha.zone] at hy
    have hm := (R.zone_touch (inter_subset_right.trans hc.sub) hz p.head_mem).mp hy
    rw [(R.of_arm p).1] at hm
    exact (mem_inter.mp hm).1
  have hv : U ⊆ G.verts := by
    rw [← ha.zone]
    exact R.zone_sub (inter_subset_right.trans hc.sub)
  have hb := hl.degree (by rwa [G.restrict_verts hv]) (x := z)
    (by rw [G.restrict_verts hv]; exact (mem_inter.mp hz).1)
  have := card_lt_card hs
  have := G.bound z
  omega

include hc in
theorem degree_three (hl : (G.restrict U).Linked 2) (hn : 2 ≤ U.card) :
    ∀ i, ((G.restrict U).nb (![u,v,y] i)).card = 2 := by
  intro i
  fin_cases i
  · exact inner_port hc ha hl hn ha.hu (ha.left.target_out ha.outside_left ha.disj.1)
  · exact inner_port hc ha hl hn ha.hv (ha.right.target_out ha.outside_left ha.disj.2.1)
  · have hy : R.dst y b ∉ U := by
      intro hy
      have hm := (R.zone_joint (S := U ∩ S) (inter_subset_right.trans hc.sub)
        (R.dst_joint (hc.sub hc.right) hc.second)).mp (by rw [ha.zone];exact hy)
      exact hc.out₂ (mem_inter.mp hm).2
    exact inner_port hc ha hl hn ha.hy
      ⟨_,hy,_,R.arm (hc.sub hc.right) hc.second⟩

include hc in
theorem no_branch (hd : D = ∅) (he : E = ∅) (hn : u ≠ v)
    (hr : ¬ (G.restrict U).OddRing) : (R.zone S).erase x = U := by
  subst D E
  have pu := ha.left.empty_direct (ha.direct hr).1
  have pv := ha.right.empty_direct (ha.direct hr).2
  have hx := ha.outside_left
  have hu := mem_inter.mp ha.hu
  have hv := mem_inter.mp ha.hv
  have ne : a ∉ ({u,v} : Finset V) := by
    rw [mem_insert,mem_singleton]
    exact fun e => hc.first_out (R.zone_in (e.elim (fun q => q.symm ▸ hu.2)
      (fun q => q.symm ▸ hv.2)))
  have row : G.nb x = {a,u,v} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hc.first
      (insert_subset pu.direct (singleton_subset_iff.mpr pv.direct)))
    rw [mem_joints.mp (hc.sub hc.left),card_insert_of_notMem ne,card_pair hn]
  have step {w : V} {l : List V} (p : G.Arm x w l) (hw : w ∈ S) : l = [] := by
    have hh := p.head_mem
    rw [row,mem_insert,mem_insert,mem_singleton] at hh
    rcases hh with hh|hh|hh
    · have hj := (R.of_arm p).1
      rw [hh] at hj
      exact (hc.out₁ (hj.symm ▸ hw)).elim
    · exact (p.unique pu hh).2
    · exact (p.unique pv hh).2
  have cover := ha.cover
  simp only [union_empty] at cover
  have old {z} (hz : z ∈ S) (hz' : z ≠ x) : z ∈ U ∩ S := by
    have hm : z ∈ insert x (U ∩ S) := by rw [← cover];exact hz
    exact (mem_insert.mp hm).resolve_left hz'
  apply Subset.antisymm
  · intro z hz
    obtain ⟨hz',hz⟩ := mem_erase.mp hz
    rcases R.zone_mem.mp hz with hz|⟨i,hi,c,hc',hj,hz⟩
    · exact (mem_inter.mp (old hz hz')).1
    have q := R.arm (hc.sub hi) hc'
    by_cases ex : i = x
    · subst i
      rw [step q hj] at hz
      contradiction
    by_cases ey : R.dst i c = x
    · have q' := q.reverse
      rw [ey] at q'
      have hh := List.mem_reverse.mpr hz
      rw [step q' hi] at hh
      contradiction
    rw [← ha.zone]
    exact R.zone_mem.mpr (.inr ⟨i,old hi ex,c,hc',old hj ey,hz⟩)
  intro z hz
  refine mem_erase.mpr ⟨fun e => hx (e ▸ hz),?_⟩
  rw [← ha.zone] at hz
  rcases R.zone_mem.mp hz with h|⟨i,hi,c,ha',hj,hz⟩
  · exact R.zone_in (mem_inter.mp h).2
  exact R.zone_mem.mpr (.inr ⟨i,(mem_inter.mp hi).2,c,ha',(mem_inter.mp hj).2,hz⟩)

end BridgesAt
end Routes
end Chroma.Frame
end

/- KCAcross -/
section
namespace Chroma.Frame.CutBad
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {x y a b u v : V} {S U D E : Finset V}
  (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
  (hf : (G.restrict (R.zone S)).Filled)
include h kc hc hf

theorem last_channel (ht : (G.restrict ((R.zone S).erase x)).Block U)
    (hy : y ∈ U) (hn : 1 < U.card) : R.Channel x y (G.joints \ S) := by
  obtain ⟨hm,hl⟩ := h.width_of_block kc hc hf ht hy hn
  refine .inr ⟨R.dst x a,R.dst y b,(R.path x a).reverse,(R.path y b).reverse,
    hc.reverse,(R.arm (hc.sub hc.left) hc.first).reverse,
    (R.arm (hc.sub hc.right) hc.second).reverse,?_,?_,
    (h.good_iff_other_bad kc hc).mp hf⟩
  · rw [List.length_reverse]; exact hm
  · rw [List.length_reverse]; exact hl

theorem root_listed (ht : (G.restrict ((R.zone S).erase x)).Block U)
    (hn : 1 < U.card) : (G.restrict U).Listed := by
  have hs := h.minus_shade kc hc
  have hl := hc.minus_connected h.linked
  have hb := h.bad_minus kc hc hf
  rw [hc.minus_eq] at hs hl hb
  rw [← G.restrict_restrict (ht.2.1.trans inter_subset_right)]
  exact hs.bad_block hl hb ht hn

theorem root_circle (ht : (G.restrict ((R.zone S).erase x)).Block U)
    (ha : R.BridgesAt S U x y u v D E) (hd : [u,v,y].Nodup) :
    (G.restrict U).OddRing := by
  have hne : (u ≠ v ∧ u ≠ y) ∧ v ≠ y := by simpa using hd
  have hh : 1 < U.card := one_lt_card_iff.mpr
    ⟨u,v,(mem_inter.mp ha.hu).1,(mem_inter.mp ha.hv).1,hne.1.1⟩
  have hl := ht.2.2.1
  have hv := ht.three hh
  rw [G.restrict_restrict (ht.2.1.trans inter_subset_right)] at hl hv
  have hj := h.last_channel kc hc hf ht (mem_inter.mp ha.hy).1 hh
  by_contra hbad
  by_cases ho : D = ∅ ∧ E = ∅
  · have he := ha.no_branch hc ho.1 ho.2 hne.1.1 hbad
    apply hbad
    rw [← he,← hc.minus_eq] at hl ⊢
    exact h.ring_after_delete kc hc hf hl
  have hm : ∃ i j : Fin 3, i ≠ j ∧ (![D,E,G.joints \ S] i).Nonempty ∧
      (![D,E,G.joints \ S] j).Nonempty := by
    have hz : (G.joints \ S).Nonempty := ⟨_,hc.reverse.left⟩
    by_cases eh : D = ∅
    · exact ⟨1,2,by decide,nonempty_iff_ne_empty.mpr (fun e => ho ⟨eh,e⟩),hz⟩
    exact ⟨0,2,by decide,nonempty_iff_ne_empty.mpr eh,hz⟩
  have hi : Function.Injective ![u,v,y] := by
    intro i j e
    obtain ⟨⟨p,q⟩,r⟩ := hne
    fin_cases i <;> fin_cases j <;> simp [p,p.symm,q,q.symm,r,r.symm] at e ⊢
  have hr := (h.root_listed kc hc hf ht hh).topRootAll hl hv
  have hall : ∀ i, R.Channel x (![u,v,y] i) (![D,E,G.joints \ S] i) := by
    intro i
    fin_cases i
    · exact ha.left
    · exact ha.right
    · exact hj
  obtain ⟨p,hp,hj⟩ := h.junction kc hi (ha.degree_three hc hl hh) hr hall hm
  exact h.bad (ha.filled_junction h.linked h.size hc hd hp hj)

end Chroma.Frame.CutBad
end

/- KCCutEnd -/
section
/-! Completion of the marked two-edge cut case. Each good shore
must have an odd cycle at the opposite port upon either deletion.
The five-arm calculation then rules out this shore. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {x y a b : V} {S : Finset V}

theorem CutBad.ring_at_port (h : CutBad R) (kc : G.Below)
    (hc : R.TwoCut S x y a b) (hf : (G.restrict (R.zone S)).Filled) :
    ∃ U, (G.restrict ((R.zone S).erase x)).Block U ∧ y ∈ U ∧ (G.restrict U).OddRing := by
  have hy : y ∈ (G.restrict ((R.zone S).erase x)).verts :=
    mem_inter.mpr ⟨G.src hc.second,mem_erase.mpr ⟨hc.src_ne.symm,R.zone_in hc.right⟩⟩
  obtain ⟨U,⟨hu,hm⟩,_⟩ := (G.restrict ((R.zone S).erase x)).unique_block hy
  obtain ⟨u,v,D,E,ha⟩ := h.bridges_at kc hc hf hu hm
  rcases ha.shape with ⟨rfl,rfl,rfl,_⟩|hd
  · exact (h.no_hub kc hc hf ha).elim
  exact ⟨U,hu,hm,h.root_circle kc hc hf hu ha hd⟩

theorem CutBad.impossible (h : CutBad R) (kc : G.Below) : False := by
  obtain ⟨S,x,y,a,b,e⟩ := h.split kc
  have hc := e.toTwoCut
  have hf := e.left_fill
  obtain ⟨U,hu,hyu,hru⟩ := h.ring_at_port kc hc hf
  obtain ⟨W,hw,hxw,hrw⟩ := h.ring_at_port kc hc.swap hf
  obtain ⟨u,v,L,N,T,P,Q,he,hp⟩ := h.five_arms kc hc hf hu hyu hru hw hxw hrw
  exact h.no_five kc hc hf he hp

theorem marked_cut_step (V : Type) [DecidableEq V] : CutStep V :=
  fun _ _ kc _ h => h.impossible kc

theorem no_split (V : Type) [DecidableEq V] : ¬ SplitRemains V := by
  rintro ⟨_,_,kc,_,h,_⟩
  exact h.impossible kc

def SmallMarked (V : Type) [DecidableEq V] : Prop :=
  ∃ (H : Frame V) (r : H.Routes), H.Below ∧ H.BelowLarge ∧ LargeBad r ∧
    H.verts.card ≤ 39 ∧ ∃ D, FiniteWitness r D

theorem finite_to_small (h : FiniteRemains V) : SmallMarked V := by
  obtain ⟨H,r,kc,b,hb,hw⟩ := h
  exact ⟨H,r,kc,b,hb,(hb.small_order kc b).2,hw⟩

theorem kc_of_small_checked (hc : ¬ SmallMarked V) (H : Frame V) :
    H.KC ∧ ∀ r : H.Routes, ¬ LargeBad r :=
  kc_induct (marked_cut_step V) (fun G r kc b hb =>
    hc ⟨G,r,kc,b,hb,(hb.small_order kc b).2,hb.witness kc b⟩) H

theorem two_mark_of_small_checked (hc : ¬ SmallMarked V) : TwoMark V :=
  twoMark_of_kc fun H => (kc_of_small_checked hc H).1

theorem two_obstacles [Fintype V] (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2)
    (hn : ¬ ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    SmallMarked V ∨ CubicRemains V :=
  ((collision A h3 h hn).resolve_left (no_split V)).imp_left finite_to_small

end Chroma.Frame
end

/- NoThree -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {a b : Fin 3 → V}

/-- A smallest shore of a genuine three-edge cut has independent ports.
Otherwise the two adjacent ports can be removed. -/
theorem PortCut.independent_smallest (p : G.PortCut S a b) (hc : G.Cubic)
    (hl : G.Linked 3) (h : G.Least) (kc : G.Below)
    (ha : 5 ≤ S.card) (hb : 5 ≤ (G.verts \ S).card)
    (least : ∀ T ⊂ S, 4 ≤ T.card → 4 ≤ G.cross T) : ∀ i j, a j ∉ G.nb (a i) := by
  intro i j e
  have hs : ({a i,a j} : Finset V) ⊆ S :=
    insert_subset (p.left i) (singleton_subset_iff.mpr (p.left j))
  have ht := card_sdiff_add_card_eq_card hs
  rw [card_pair (G.ne e)] at ht
  have hlt : S \ {a i,a j} ⊂ S := by
    refine ⟨sdiff_subset,fun he => ?_⟩
    exact (mem_sdiff.mp (he (p.left i))).2 (mem_insert_self _ _)
  have hn : (S \ {a i,a j}).card = 3 := by
    have := least _ hlt
    have := p.trim hc e
    omega
  exact p.not_home hc hl h kc ha hb (p.home_of_trim hc hl e hn)

theorem Least.no_three (h : G.Least) (hc : G.Cubic) (hl : G.Linked 3)
    (kc : G.Below) : G.NoThree := by
  classical
  intro T ht ht4 hu4
  by_contra hb
  let options := G.verts.powerset.filter fun S =>
    4 ≤ S.card ∧ 4 ≤ (G.verts \ S).card ∧ G.cross S < 4
  have hn : options.Nonempty :=
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ht,ht4,hu4,by omega⟩⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image options card hn
  obtain ⟨hs,ha,hb,hlt⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hs
  have hz := card_pos.mp (show 0 < (G.verts \ S).card by omega)
  have hne := card_pos.mp (show 0 < S.card by omega)
  have hs' : S ⊂ G.verts := by
    obtain ⟨x,hx⟩ := hz
    exact ⟨sub,fun e => (mem_sdiff.mp hx).2 (e (mem_sdiff.mp hx).1)⟩
  have he : G.cross S = 3 := by have := hl S hs' hne; omega
  have h0 := (G.cross_compl sub).trans he
  obtain ⟨i,hi⟩ := hl.triple_odd hc sub he (by omega)
  obtain ⟨j,hj⟩ := hl.triple_odd hc sdiff_subset h0 (by omega)
  have hS : 5 ≤ S.card := by omega
  have hB : 5 ≤ (G.verts \ S).card := by omega
  obtain ⟨a,b,p⟩ := hl.portCut_three hc sub (by omega) (by omega) he
  have small : ∀ U ⊂ S, 4 ≤ U.card → 4 ≤ G.cross U := by
    intro U hu h4
    by_contra! hn'
    have hy : G.verts \ S ⊆ G.verts \ U := sdiff_subset_sdiff (Subset.refl _) hu.1
    have hm : U ∈ options := mem_filter.mpr ⟨mem_powerset.mpr (hu.1.trans sub),
      h4,hb.trans (card_le_card hy),hn'⟩
    exact (card_lt_card hu).not_ge (hmin _ hm)
  have hs5 : 5 ≤ (G.verts \ (G.verts \ S)).card := by
    rwa [Finset.sdiff_sdiff_eq_self sub]
  have good := p.replacements hc hl h hS hB
  have back := p.swap.replacements hc hl h hB hs5
  exact h.bad (p.paint_of_three hc
    (p.all_middle hc hl h kc hS hB) good.face
    (p.swap.all_middle hc hl h kc hB hs5) back.face
    (p.mutual_of_independent hc hl h
      (p.independent_smallest hc hl h kc hS hB small) (p.not_mono_of_point hc h.bad back.point)))

theorem Least.crown (h : G.Least) (hc : G.Cubic) (hl : G.Linked 3) (kc : G.Below) :
    G.Crown := ⟨h,hc,hl,kc,h.no_three hc hl kc⟩

theorem reduce_to_crown [Fintype V] (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2)
    (hn : ¬ ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    SmallMarked V ∨ ∃ H : Frame V, H.Crown := by
  rcases two_obstacles A h3 h hn with hw|⟨H,he,hc,hl,kc,_⟩
  · exact .inl hw
  · exact .inr ⟨H,he.crown hc hl kc⟩

end Chroma.Frame
end

/- QuadDown -/
section
/-! A descending argument on the size of the four-port shore. -/
namespace Chroma.Frame.Crown
open Finset QuadSheet
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
    (h : G.Crown) (book : Catalogue V) (fin : Closures V)
include h book fin

theorem four_choice (hs : S ⊆ G.verts) (ha : 6 ≤ S.card)
    (hb : S.card ≤ 12) (he : G.cross S = 4) :
    (G.restrict S).Has sixFold ∨
    ∃ a b : Fin 4 → V, G.PortCut S a b ∧
      ¬ ∃ p, (G.restrict (G.verts \ S)).Offers b p ∧ Border.Quad.goal S.card p := by
  have hy := h.four_remainder book fin hs ha hb he
  have hx := h.four_side hs ha (by omega) he
  have hv := G.restrict_verts hs
  obtain ⟨n,_,t,ht,hm⟩ := book _ hx (by rwa [hv]) (by rwa [hv])
  have hn := hm.verts_card
  rw [hv,QuadSheet.length] at hn
  rcases QuadSheet.cover ht hm with ⟨_,hf⟩|⟨a,hi,hh,hd,hc⟩
  · exact .inl hf
  rw [hv] at hh
  obtain ⟨b,hb⟩ := h.portCut_four_of_order hs ha (by omega) he hi hh hd
  refine .inr ⟨a,b,hb,?_⟩
  rintro ⟨p,hp,hg⟩
  rw [hn] at hg
  rw [← Finset.sdiff_sdiff_eq_self hs] at hc
  exact h.least.bad (hb.swap.fill_of_covers hp hg hc).paint

theorem four_not12 (hs : S ⊆ G.verts) (ha : S.card = 12) : G.cross S ≠ 4 := by
  intro he
  have hy := h.four_remainder book fin hs (by omega) ha.le he
  rcases h.four_choice book fin hs (by omega) ha.le he with h6|⟨a,b,p,hn⟩
  · have := h6.verts_card
    rw [G.restrict_verts hs,ha] at this
    contradiction
  rw [ha] at hn
  exact hn (p.quad_end12 h (by omega) hy (h.linked_four_compl hs (by omega) hy he))

theorem four_not10 (hs : S ⊆ G.verts) (ha : S.card = 10) : G.cross S ≠ 4 := by
  intro he
  have hy := h.four_remainder book fin hs (by omega) (by omega) he
  rcases h.four_choice book fin hs (by omega) (by omega) he with h6|⟨a,b,p,hn⟩
  · have := h6.verts_card
    rw [G.restrict_verts hs,ha] at this
    contradiction
  have hne : b 1 ∉ G.nb (b 0) := by
    intro hh
    obtain ⟨T,ht,hs',he'⟩ := p.extend_right hh
    exact h.four_not12 book fin ht (by omega) he'
  rw [ha] at hn
  exact hn (p.quad_end10 h (by omega) hy (h.linked_four_compl hs (by omega) hy he) hne)

theorem four_down (hs : S ⊆ G.verts) (ha : S.card = 6 ∨ S.card = 8)
    (he : G.cross S = 4) (larger : ∀ T ⊆ G.verts, T.card = S.card + 2 → G.cross T ≠ 4) :
    (G.restrict S).Has sixFold := by
  have hy := h.four_remainder book fin hs (by omega) (by omega) he
  rcases h.four_choice book fin hs (by omega) (by omega) he with h6|⟨a,b,p,hn⟩
  · exact h6
  have hi : ∀ i j, b j ∉ G.nb (b i) := by
    intro i j e
    obtain ⟨T,ht,hs',he'⟩ := p.extend_right e
    exact larger T ht hs' he'
  have ho := p.quad_end68 h (by omega) hy hi (fun _ => h.four_not10 book fin)
  rw [show Border.Quad.goal S.card = Border.end68 by unfold Border.Quad.goal; rw [ite_eq_left ha]] at hn
  exact (hn ho).elim

theorem four_not8 (hs : S ⊆ G.verts) (ha : S.card = 8) : G.cross S ≠ 4 := by
  intro he
  have hc := (h.four_down book fin hs (.inr ha) he
    (fun _ ht hn => h.four_not10 book fin ht (by omega))).verts_card
  rw [G.restrict_verts hs,ha] at hc
  contradiction

theorem four_rule : G.SmallFour := by
  intro S hs ha hb he
  obtain ⟨_,hp,_,hq⟩ := h.cubic.four_sizes hs he
  rw [Nat.even_iff] at hp hq
  have h6 : S.card = 6 := by
    have := mt (h.four_not12 book fin hs) (not_not.mpr he)
    have := mt (h.four_not10 book fin hs) (not_not.mpr he)
    have := mt (h.four_not8 book fin hs) (not_not.mpr he)
    omega
  refine ⟨h.four_down book fin hs (.inl h6) he
    (fun _ ht hn => h.four_not8 book fin ht (by omega)),?_⟩
  have h8 := h.four_remainder book fin hs ha hb he
  have hc := (G.cross_compl hs).trans he
  have := mt (h.four_not12 book fin sdiff_subset) (not_not.mpr hc)
  have := mt (h.four_not10 book fin sdiff_subset) (not_not.mpr hc)
  have := mt (h.four_not8 book fin sdiff_subset) (not_not.mpr hc)
  omega

end Chroma.Frame.Crown
end

/- FourBound -/
section
namespace Chroma
open Finset

theorem QuadSheet.catalogue : ∀ V : Type, ∀ [DecidableEq V], QuadSheet.Catalogue V :=
  fun _ _ _ h ha hb => h.short_table ha hb

namespace Frame
open Board
variable {V : Type} [DecidableEq V] {G : Frame V}

theorem Crown.order_eight (h : G.Crown) : 8 ≤ G.verts.card := by
  have h4 := h.least.size_four
  have hn : 3 ≤ G.verts.card := by omega
  have hl : G.Linked 2 := fun U hu ht => le_trans (by decide : 2 ≤ 3) (h.linked U hu ht)
  have hh : G.joints = G.verts := filter_eq_self.mpr h.cubic
  have hj : G.joints.Nonempty := card_pos.mp (by rw [hh]; omega)
  have hz : G.holes = 0 := by
    have he := hl.card_eq_holes_add_joints hn
    rw [hh] at he
    omega
  obtain ⟨R⟩ := has_routes hl hn
  have hs := R.simple_of_stable (R.stable h.linked) (by rw [hh]; exact hn)
  have hbad : ¬ G.Filled := fun e => h.least.bad e.paint
  obtain ⟨k,hk⟩ := hl.even_joints
  by_contra ha
  by_cases he : G.joints.card = 4
  · rcases tetra_cases R (tetra_obstruction R hs he hl hn hbad) with hw|hw|hw
    · obtain ⟨f,hf⟩ := kfour_of_zero hw hl hn
      exact h.least.clear kFour (by simp [badEight]) f hf.copy
    · have := holes_two hw hl hn hj
      omega
    · have := holes_four hw hl hn hj
      omega
  have h6 : G.joints.card = 6 := by rw [hh] at hk he ⊢; omega
  rcases prism_cases R (six_obstruction R hs h6 hl hn hbad) with hw|hw
  · exact monoSide_not_p3 hw h.linked.p3_of_three
  · have := holes_rung hw hl hn hj
    omega

theorem Crown.sixteen (h : G.Crown) (fin : QuadSheet.Closures V) : 16 ≤ G.verts.card :=
  h.sixteen_of_eight (QuadSheet.catalogue V) fin h.order_eight

theorem Crown.small_four (h : G.Crown) (fin : QuadSheet.Closures V) : G.SmallFour :=
  h.four_rule (QuadSheet.catalogue V) fin

structure Level (G : Frame V) : Prop extends G.Crown where
  four : G.SmallFour
  size : 16 ≤ G.verts.card

theorem Level.no_small_cut (h : G.Level) {S : Finset V} (hs : S ⊆ G.verts)
    (h7 : 7 ≤ S.card) (h12 : S.card ≤ 12) :
    G.cross S ≠ 4 := by
  intro he
  have ht := (h.four S hs (by omega) h12 he).1.verts_card
  rw [G.restrict_verts hs] at ht
  change S.card = 6 at ht
  omega

theorem Level.no_compact (h : G.Level) {S : Finset V} (hs : S ⊆ G.verts)
    (h6 : 6 ≤ S.card) (h8 : S.card ≤ 12) (hc : (G.verts \ S).card < 14) :
    G.cross S ≠ 4 :=
  fun he => hc.not_ge (h.four S hs h6 h8 he).2

theorem reduce_to_level [Fintype V] (fin : QuadSheet.Closures V)
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2)
    (hn : ¬ ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    SmallMarked V ∨ ∃ H : Frame V, H.Level := by
  rcases reduce_to_crown A h3 h hn with hs|⟨H,hh⟩
  · exact .inl hs
  exact .inr ⟨H,hh,hh.small_four fin,hh.sixteen fin⟩

end Frame
end Chroma
end

/- FourComplete -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V}

theorem Crown.level (h : G.Crown) : G.Level :=
  ⟨h,h.small_four (QuadSheet.closures V),h.sixteen (QuadSheet.closures V)⟩

theorem Level.six_side (h : G.Level) {S : Finset V} (hs : S ⊆ G.verts)
    (hn : S.card = 6) (he : G.cross S = 4) :
    (G.restrict S).Has sixFold ∧ 20 ≤ G.verts.card := by
  obtain ⟨hw,hb⟩ := h.four S hs hn.ge (by omega) he
  have := card_sdiff_add_card_eq_card hs
  exact ⟨hw,by omega⟩

theorem Level.no_four_16 (h : G.Level) (hn : G.verts.card = 16)
    {S : Finset V} (hs : S ⊆ G.verts) (ha : S.card = 4) : 5 ≤ G.cross S := by
  have ht := card_sdiff_add_card_eq_card hs
  have := h.three S hs ha.ge (by omega)
  by_contra hb
  have he : G.cross (G.verts \ S) = 4 := by rw [G.cross_compl hs]; omega
  exact h.no_small_cut sdiff_subset (by omega) (by omega) he

theorem reduce_four [Fintype V] (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2)
    (hn : ¬ ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    SmallMarked V ∨ ∃ H : Frame V, H.Level :=
  reduce_to_level (QuadSheet.closures V) A h3 h hn

end Chroma.Frame
end

/- LevelCuts -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V]

def Appears (G : Frame V) (s : Table) : Prop :=
  ∃ S ⊆ G.verts, (G.restrict S).Has s

def HasCircuit (G : Frame V) (n : ℕ) : Prop := ∃ v, G.Circuit n v

def NoSmallFour (G : Frame V) : Prop :=
  ∀ S ⊆ G.verts, 6 ≤ S.card → S.card ≤ 12 → 5 ≤ G.cross S

structure High (G : Frame V) : Prop extends G.Level where
  tight : G.NoSmallFour

structure LongStage (G : Frame V) : Prop extends G.High where
  many : 22 ≤ G.verts.card
  four_free : ¬ G.HasCircuit 4
  six_free : ¬ G.HasCircuit 6

end Chroma.Frame
end

/- ShortRows -/
section
namespace Chroma.Short

def early1 : Table := [[1,2,3],[0,2,5],[0,1,8],[0,4,6],[3,5,7],[1,4],[3],[4],[2]]

def early2 : Table := [[1,3,4],[0,2],[1,3,5],[0,2],[0,6,7],[2,6,8],[4,5],[4],[5]]

def early3 : Table := [[1,3,4],[0,2],[1,3,5],[0,2],[0,6,7],[2,6,8],[4,5],[4,8,9],[5,7],[7]]

def early4 : Table := [[1,2,3],[0,4],[0],[0,5,6],[1,5,7],[3,4],[3,7],[4,6,8],[7]]

def early5 : Table := [[1,5,6],[0,2,6],[1,3],[2,4,7],[3,5,8],[0,4],[0,1],[3],[4]]

def early6 : Table := [[1,5,7],[0,2,6],[1,3],[2,4,6],[3,5,8],[0,4],[1,3],[0],[4]]

def early7 : Table := [[1,5,6],[0,2,7],[1,3],[2,4,6],[3,5,8],[0,4],[0,3],[1],[4]]

def early8 : Table := [[1,5,6],[0,2,6],[1,3],[2,4,7],[3,5,8],[0,4],[0,1],[3,8,9],[4,7],[7]]

def early9 : Table := [[1,5,7],[0,2,6],[1,3],[2,4,6],[3,5,8],[0,4],[1,3],[0,8,9],[4,7],[7]]

def early10 : Table := [[1,5,6],[0,2,7],[1,3],[2,4,6],[3,5,8],[0,4],[0,3],[1,8,9],[4,7],[7]]

def early11 : Table := [[1,3,4],[0,2,5],[1,3,7],[0,2],[0,6],[1,6,8],[4,5,9],[2,8],[5,7],[6]]

def early12 : Table := [[1,3,4],[0,2,5],[1,3,7],[0,2,9],[0,6],[1,6],[4,5,8],[2,8],[6,7],[3]]

def start4 : Table := [[1,3],[0,2,4],[1,3,5],[0,2,6],[1],[2,7,8],[3],[5],[5]]

def start41 : Table := [[1,3,4],[0,2,5],[1,3,7],[0,2,8],[0,6,9],[1,6],[4,5,10],[2],[3],[4],[6]]

def start6 : Table := [[1,5,6],[0,2,7],[1,3],[2,4,8],[3,5,9],[0,4],[0],[1],[3],[4]]

def early : List Table :=
  [early1,early2,early3,early4,early5,early6,early7,early8,early9,early10,early11,early12]

def primary : List Table := [start4,start41,start6]

def standard : List Table := early.take 10 ++ primary

end Chroma.Short

namespace Chroma.Frame
open Finset Short

variable {V : Type} [DecidableEq V]

def Obstructed (G : Frame V) (s : Table) : Prop :=
  ∀ S ⊆ G.verts, (G.restrict S).Has s → ¬ (G.restrict (G.verts \ S)).Filled

def Thin (G : Frame V) : Prop :=
  G.verts.card = 1 ∨ G.OddRing ∨ (6 ≤ G.holes ∧ ∃ R : G.Routes, R.Theta)

def BlocksThin (G : Frame V) : Prop :=
  ∀ T, G.Block T → (G.restrict T).Thin

def Avoids (G : Frame V) (L : List Table) : Prop :=
  ∀ s ∈ L, ¬ G.Appears s

end Chroma.Frame
end

/- ShortPiece -/
section
/-! An edge leaving the induced table contributes its far colour once to
the sum, including at a vertex with several such edges. Where the vertex
has the top colour this sum, together with the internal sum, suffices.
Other boundary vertices may instead use their full set of neighbour hues. -/
namespace Chroma
open Finset

namespace Short

def innerSum (s : Table) (c : ℕ → Hue) (i : ℕ) :=
  ∑ j ∈ typed s i, (c j).val

def Meets (s : Table) (c : ℕ → Hue) (e : ℕ → Finset Hue) (r : ℕ → ℕ) : Prop :=
  LegalOn s c ∧ ∀ i < s.length, (typed s i).card ≠ 3 →
    c i ∉ e i ∧
      (((typed s i).image c ∪ e i).card = 2 ∨
        c i = topHue ∧ (innerSum s c i + r i) % 3 ≠ 0)

def Responds (s : Table) (c : ℕ → Hue) (r : ℕ → ℕ) : Prop :=
  LegalOn s c ∧ ∀ i < s.length, (typed s i).card ≠ 3 →
    c i = topHue ∧ (innerSum s c i + r i) % 3 ≠ 0

def Starts (s : Table) : Prop :=
  WellFormed s ∧ ∀ r : ℕ → ℕ, ∃ c, Responds s c r

private theorem three_hues : ∀ a b c : Hue,
    a ≠ topHue → b ≠ topHue → c ≠ topHue →
      (mixB a.val b.val c.val = true ↔ (a.val + b.val + c.val) % 3 ≠ 0) := by
  decide +kernel

theorem two_iff_nonzero {V : Type} [DecidableEq V] {N : Finset V} {c : V → Hue}
    (hn : N.card = 3) (hc : topHue ∉ N.image c) :
    (N.image c).card = 2 ↔ (∑ y ∈ N, (c y).val) % 3 ≠ 0 := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hn
  have hx : c x ≠ topHue := fun e => hc (mem_image.mpr ⟨x,by simp,e⟩)
  have hy : c y ≠ topHue := fun e => hc (mem_image.mpr ⟨y,by simp,e⟩)
  have hz : c z ≠ topHue := fun e => hc (mem_image.mpr ⟨z,by simp,e⟩)
  rw [sum_insert (by simp [hxy,hxz]),sum_insert (by simp [hyz]),sum_singleton,
    ← Nat.add_assoc,image_insert,image_insert,image_singleton,← mixB_iff]
  exact three_hues _ _ _ hx hy hz

end Short

namespace Frame
open Short
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {s : Table} {f : ℕ → V} {p q : V → Hue}

def farHues (G : Frame V) (S : Finset V) (f : ℕ → V) (q : V → Hue) (i : ℕ) :=
  (G.nb (f i) \ S).image q

def farSum (G : Frame V) (S : Finset V) (f : ℕ → V) (q : V → Hue) (i : ℕ) :=
  ∑ y ∈ G.nb (f i) \ S, (q y).val

theorem Models.draw_piece (m : (G.restrict S).Models s f)
    (hc : G.Cubic) (hs : S ⊆ G.verts) (hw : WellFormed s) (c : ℕ → Hue) :
    ∃ p : V → Hue, (∀ i < s.length, p (f i) = c i) ∧
      ∀ q : V → Hue, Meets s c (G.farHues S f q) (G.farSum S f q) → G.OnPiece S p q := by
  classical
  let p := c ∘ Function.invFunOn f (↑(range s.length) : Set ℕ)
  have hp (i : ℕ) (hi : i < s.length) : p (f i) = c i :=
    congrArg c (m.inj.leftInvOn_invFunOn (mem_range.mpr hi))
  have hv : S = (range s.length).image f := (G.restrict_verts hs).symm.trans m.verts
  refine ⟨p,hp,?_⟩
  intro q hq x hx
  let g (v : V) := if v ∈ S then p v else q v
  have inside (i : ℕ) (hi : i < s.length) : g (f i) = c i :=
    (ite_eq_left (hv.symm ▸ mem_image_of_mem f (mem_range.mpr hi))).trans (hp i hi)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hv ▸ hx : x ∈ (range s.length).image f)
  replace hi := mem_range.mp hi
  have seen : ((G.restrict S).nb (f i)).image g = (typed s i).image c := by
    rw [m.nb _ hi,image_image]
    exact image_congr fun j hj => inside j (mem_range.mp (hw i hi hj))
  have hd := hc _ (hs hx)
  suffices g (f i) ∉ (G.nb (f i)).image g ∧ ((G.nb (f i)).image g).card = 2 from
    ⟨fun y hy he => this.1 (mem_image.mpr ⟨y,hy,he.symm⟩),by
      change G.Local g (f i)
      rw [Local,ite_eq_left hd]
      exact this.2⟩
  rw [inside _ hi]
  obtain ⟨hprop,hfull⟩ := hq.1 _ hi
  by_cases h3 : (typed s i).card = 3
  · have h' : ((G.restrict S).nb (f i)).card = 3 := by
      rw [m.nb _ hi,m.copy.card hi hw,h3]
    rw [← G.restrict_full h',seen]
    exact ⟨hprop,hfull h3⟩
  obtain ⟨he,hlocal⟩ := hq.2 i hi h3
  have hn : G.nb (f i) = (G.restrict S).nb (f i) ∪ (G.nb (f i) \ S) := by
    rw [G.restrict_nb hx]
    ext z
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have outside (y : V) (hy : y ∈ G.nb (f i) \ S) : g y = q y :=
    ite_eq_right (mem_sdiff.mp hy).2
  have views : (G.nb (f i)).image g = (typed s i).image c ∪ G.farHues S f q i := by
    rw [hn,image_union,seen,image_congr outside]
    rfl
  have proper : c i ∉ (G.nb (f i)).image g := by
    rw [views]
    exact fun h => (mem_union.mp h).elim hprop he
  refine ⟨proper,?_⟩
  rcases hlocal with h | ⟨ht,hr⟩
  · rwa [views]
  rw [ht] at proper
  have dis : Disjoint ((G.restrict S).nb (f i)) (G.nb (f i) \ S) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (G.restrict_mem.mp h).2.2
  have inj : Set.InjOn f (↑(typed s i) : Set ℕ) := m.inj.mono (hw i hi)
  have sumIn : (∑ y ∈ (G.restrict S).nb (f i), (g y).val) = innerSum s c i := by
    rw [m.nb _ hi,sum_image inj]
    exact sum_congr rfl fun j hj => congrArg Fin.val (inside j (mem_range.mp (hw i hi hj)))
  have sumOut : (∑ y ∈ G.nb (f i) \ S, (g y).val) = G.farSum S f q i :=
    sum_congr rfl fun y hy => congrArg Fin.val (outside y hy)
  rw [two_iff_nonzero hd proper,hn,sum_union dis,sumIn,sumOut]
  exact hr

end Frame
end Chroma
end

/- LongEnds -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V]

structure EndBlock (H : Frame V) (T E : Finset V) : Prop where
  block : H.Block T
  big : 1 < T.card
  sub : E ⊆ T
  small : E.card ≤ 1
  tip : ∀ x ∈ T, x ∉ E → ∀ y ∈ H.nb x, y ∉ T → (H.nb y).card = 1

def HasEnds (H : Frame V) : Prop :=
  H.verts.card = 1 ∨ (∃ T, H.EndBlock T ∅) ∨
    ∃ T E U F, H.EndBlock T E ∧ H.EndBlock U F ∧ Disjoint T U

def NoEvenBelow (G : Frame V) (L : ℕ) : Prop :=
  ∀ n < L, n % 2 = 0 → ¬ G.HasCircuit n

end Chroma.Frame
end

/- FoldHoles -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {s : Table}

theorem Has.holes (h : G.Has s) (hw : WellFormed s) :
    G.holes = ∑ i ∈ range s.length, (3 - (typed s i).card) := by
  obtain ⟨f,hf⟩ := h
  rw [Frame.holes,hf.verts,sum_image hf.inj]
  refine sum_congr rfl fun i hi => ?_
  rw [hf.nb i (mem_range.mp hi),hf.copy.card (mem_range.mp hi) hw]

end Chroma.Frame
end

/- ShortEar -/
section
namespace Chroma
open Finset OS

def arcGap (n i j : ℕ) := min (Nat.dist i j) (n - Nat.dist i j)

def behind (n i : ℕ) := if i = 0 then n-1 else i-1

/-- Depth zero is I. Depth one is a Y in a neighbouring pair.
Depth two is a Z between two I positions. -/
structure Tiled (n : ℕ) (d : ℕ → ℕ) : Prop where
  small : ∀ i < n, d i ≤ 2
  zero : ∀ i < n, d i = 0 → d (behind n i) ≠ 0 ∧ d (roll n i) ≠ 0
  one : ∀ i < n, d i = 1 →
    (d (behind n i) = 0 ∧ d (roll n i) = 1) ∨
    (d (behind n i) = 1 ∧ d (roll n i) = 0)
  two : ∀ i < n, d i = 2 → d (behind n i) = 0 ∧ d (roll n i) = 0

def Respects (d : ℕ → ℕ) (i j t : ℕ) : Prop :=
  d i + d j + 2 ≤ t ∨ d i + d j = t

namespace Frame
variable {V : Type} [DecidableEq V]

structure Ear (G : Frame V) (n : ℕ) (v : ℕ → V) (i j t : ℕ) (w : ℕ → V) : Prop where
  left : i < n
  right : j < n
  ne : i ≠ j
  pos : 0 < t
  first : w 0 = v i
  last : w t = v j
  inj : Set.InjOn w (↑(range (t+1)) : Set ℕ)
  edge : ∀ k < t, w (k+1) ∈ G.nb (w k)
  outside : ∀ k, 0 < k → k < t → ∀ a < n, w k ≠ v a
  fresh : t = 1 → j ≠ roll n i ∧ i ≠ roll n j

def HasEar (G : Frame V) (n : ℕ) (v : ℕ → V) (i j t : ℕ) : Prop :=
  ∃ w, G.Ear n v i j t w

def FitsEars (G : Frame V) (n : ℕ) (v : ℕ → V) (d : ℕ → ℕ) : Prop :=
  ∀ i j t, t ≤ 5 → G.HasEar n v i j t → Respects d i j t

def InBand (G : Frame V) (C S : Finset V) : Prop :=
  ∀ x ∈ S, x ∈ C ∨ (∃ y ∈ C, y ∈ G.nb x) ∨
    ∃ p ∈ S, p ∈ G.nb x ∧ ∃ y ∈ C, y ∈ G.nb p

end Frame
end Chroma
end

/- ThinBase -/
section
namespace Chroma.Frame
open Finset Board
variable {V : Type} [DecidableEq V] {G : Frame V} {T : Finset V}

/-- The only additional nonsingleton block before the six-vertex shore is excluded. -/
structure DShape (H : Frame V) : Prop where
  six : H.joints.card = 6
  many : 6 ≤ H.holes
  even : Even H.holes
  twin : ∃ R : H.Routes, Among R Board.twin twinIndex twinBad
  fold : H.Appears sixFold
  linked : H.Linked 2

theorem DShape.not_ring (h : G.DShape) : ¬ G.OddRing := by
  intro ho
  have := Nat.even_iff.mp h.even
  have := Nat.odd_iff.mp ho.holes_odd
  omega

theorem DShape.soft (h : G.DShape) : G.SoftAll := by
  obtain ⟨_,ha⟩ := h.twin
  have hj : G.joints.Nonempty := card_pos.mp (by rw [h.six]; decide)
  have hn : 3 ≤ G.verts.card :=
    le_trans (by rw [h.six]; decide : 3 ≤ G.joints.card) (card_le_card (filter_subset _ _))
  exact soft_twin ha h.linked hn hj

theorem HasCircuit.lift_restrict {n : ℕ} (h : (G.restrict T).HasCircuit n) :
    G.HasCircuit n := by
  obtain ⟨v,h⟩ := h
  exact ⟨v,h.size,h.inj,fun i hi => G.restrict_sub T _ (h.edge i hi)⟩

theorem Routes.theta_arm {x y : V} {l : List V} (R : G.Routes) (ht : R.Theta)
    (hc : ¬ G.HasCircuit 4) (ha : G.Arm x y l) : l.length = 0 ∨ 4 ≤ l.length := by
  have he := R.theta_even ht ha
  have hy := (R.theta_out ht (R.theta_pair ht ha)).1
  by_contra! hb
  obtain _|⟨a,l⟩ := l
  · exact hb.1 rfl
  simp only [List.length_cons] at he hb
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
  let v := fun i : ℕ => ([x,a,b,y][i]?).getD x
  have hn : [x,a,b,y].Nodup := ha.2.2.1
  have hl := ha.line
  rw [Line,Line,Line] at hl
  refine hc ⟨v,by decide,card_image_iff.mp ?_,?_⟩
  · rw [show (range 4).image v = [x,a,b,y].toFinset by
          rw [show range 4 = {0,1,2,3} by decide,image_insert,image_insert,image_insert,
            image_singleton,List.toFinset_cons,List.toFinset_cons,List.toFinset_cons,
            List.toFinset_cons,List.toFinset_nil,insert_empty_eq]
          rfl,
        List.toFinset_card_of_nodup hn,card_range]
    rfl
  · intro i hi
    interval_cases i
    · exact hl.1
    · exact hl.2.2.2.1
    · exact hl.2.2.2.2.2.2
    · exact G.symm hy

theorem Routes.theta_width {x a : V} (R : (G.restrict T).Routes)
    (ht : R.Theta) (hc : ¬ G.HasCircuit 4) (hx : x ∈ (G.restrict T).joints)
    (ha : a ∈ (G.restrict T).nb x) : R.width x a = 0 ∨ 4 ≤ R.width x a :=
  R.theta_arm ht (fun e => hc e.lift_restrict) (R.arm hx ha)

end Chroma.Frame
end

/- ThinSplit -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {s : Table}

/-- Some vertices of sixFold lie on triangles and others do not. -/
private def triAt (s : Table) (i : ℕ) : Prop :=
  ∃ j ∈ typed s i, ∃ k ∈ typed s i, k ∈ typed s j

private def mixedAt (s : Table) : Prop :=
  (∃ i < s.length, triAt s i) ∧ (∃ i < s.length, ¬ triAt s i)

private theorem mixed_iff (h : G.Has s) (hw : WellFormed s) :
    mixedAt s ↔
      (∃ x ∈ G.verts, ∃ y ∈ G.nb x, ∃ z ∈ G.nb x, z ∈ G.nb y) ∧
      (∃ x ∈ G.verts, ¬ ∃ y ∈ G.nb x, ∃ z ∈ G.nb x, z ∈ G.nb y) := by
  obtain ⟨f,m⟩ := h
  have eq (i : ℕ) (hi : i < s.length) :
      triAt s i ↔ ∃ y ∈ G.nb (f i), ∃ z ∈ G.nb (f i), z ∈ G.nb y := by
    rw [m.nb _ hi]
    constructor
    · rintro ⟨j,hj,k,hk,he⟩
      refine ⟨_,mem_image_of_mem f hj,_,mem_image_of_mem f hk,?_⟩
      rw [m.nb _ (mem_range.mp (hw i hi hj))]
      exact mem_image_of_mem f he
    · rintro ⟨y,hy,z,hz,he⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      have hj' := mem_range.mp (hw i hi hj)
      rw [m.nb _ hj'] at he
      obtain ⟨l,hl,he⟩ := mem_image.mp he
      have : l = k := m.inj (hw j hj' hl) (hw i hi hk) he
      exact ⟨j,hj,k,hk,this ▸ hl⟩
  rw [m.verts]
  simp only [mixedAt,Finset.exists_mem_image,mem_range]
  exact and_congr (exists_congr fun i => and_congr_right fun hi => eq i hi)
    (exists_congr fun i => and_congr_right fun hi => (eq i hi).not)

private theorem Level.no_uniform_six (h : G.Level) (hw : WellFormed s) (hl : s.length = 6)
    (hh : (∑ i ∈ range s.length, (3 - (typed s i).card)) = 4) (hu : ¬ mixedAt s) :
    ¬ G.Appears s := by
  rintro ⟨T,ht,he⟩
  have hn := he.verts_card.trans hl
  rw [G.restrict_verts ht] at hn
  have hc := (he.holes hw).trans hh
  rw [G.holes_restrict ht,h.cubic.boundary ht] at hc
  have hf := (h.six_side ht hn hc).1
  apply hu
  rw [mixed_iff he hw,← mixed_iff hf (by unfold WellFormed; decide +kernel)]
  unfold mixedAt triAt
  decide +kernel

theorem Level.noDoubleTriangle (h : G.Level) : ¬ G.Appears House.tt :=
  h.no_uniform_six (by unfold WellFormed; decide +kernel) rfl (by decide +kernel)
    (by unfold mixedAt triAt; decide +kernel)

theorem Level.no_sixTheta (h : G.Level) : ¬ G.Appears sixTheta :=
  h.no_uniform_six (by unfold WellFormed; decide +kernel) rfl (by decide +kernel)
    (by unfold mixedAt triAt; decide +kernel)

theorem High.no_sixFold (h : G.High) : ¬ G.Appears sixFold := by
  rintro ⟨T,ht,he⟩
  have hn : (G.restrict T).verts.card = 6 := he.verts_card
  rw [G.restrict_verts ht] at hn
  have hc : (G.restrict T).holes = 4 :=
    (he.holes (by unfold WellFormed; decide +kernel)).trans (by decide +kernel)
  rw [G.holes_restrict ht,h.cubic.boundary ht] at hc
  have := h.tight _ ht hn.ge (by omega)
  omega

end Chroma.Frame
end

/- SqDef -/
section
/-! A square with its four outward edges.  The opposite vertices are a,c
and b,d.  A bare square has no common neighbour between any two tips. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {a b c d p q r s : V}

def HasTri (G : Frame V) (p : V) : Prop :=
  ∃ u ∈ G.nb p, ∃ v ∈ G.nb p, v ∈ G.nb u

structure Sq (G : Frame V) (a b c d p q r s : V) : Prop extends G.High where
  ab : b ∈ G.nb a
  bc : c ∈ G.nb b
  cd : d ∈ G.nb c
  da : a ∈ G.nb d
  ac : a ≠ c
  bd : b ≠ d
  ap : p ∈ G.nb a
  bq : q ∈ G.nb b
  cr : r ∈ G.nb c
  ds : s ∈ G.nb d
  outP : p ∉ ({a,b,c,d} : Finset V)
  outQ : q ∉ ({a,b,c,d} : Finset V)
  outR : r ∉ ({a,b,c,d} : Finset V)
  outS : s ∉ ({a,b,c,d} : Finset V)

structure BareSq (G : Frame V) (a b c d p q r s : V) : Prop extends G.Sq a b c d p q r s where
  farPQ : Disjoint (G.nb p) (G.nb q)
  farPR : Disjoint (G.nb p) (G.nb r)
  farPS : Disjoint (G.nb p) (G.nb s)
  farQR : Disjoint (G.nb q) (G.nb r)
  farQS : Disjoint (G.nb q) (G.nb s)
  farRS : Disjoint (G.nb r) (G.nb s)

theorem Sq.turn (h : G.Sq a b c d p q r s) : G.Sq b c d a q r s p := by
  have e : ({b,c,d,a} : Finset V) = {a,b,c,d} := by
    rw [pair_comm d a, insert_comm c a, insert_comm b a]
  exact ⟨h.toHigh,h.bc,h.cd,h.da,h.ab,h.bd,h.ac.symm,h.bq,h.cr,h.ds,h.ap,
    e.symm ▸ h.outQ,e.symm ▸ h.outR,e.symm ▸ h.outS,e.symm ▸ h.outP⟩

theorem Sq.flip (h : G.Sq a b c d p q r s) : G.Sq b a d c q p s r := by
  have e : ({b,a,d,c} : Finset V) = {a,b,c,d} := by rw [pair_comm d c, insert_comm b a]
  exact ⟨h.toHigh,G.symm h.ab,G.symm h.da,G.symm h.cd,G.symm h.bc,h.bd,h.ac,h.bq,h.ap,h.ds,h.cr,
    e.symm ▸ h.outQ,e.symm ▸ h.outP,e.symm ▸ h.outS,e.symm ▸ h.outR⟩

theorem BareSq.turn (h : G.BareSq a b c d p q r s) : G.BareSq b c d a q r s p :=
  ⟨h.toSq.turn,h.farQR,h.farQS,h.farPQ.symm,h.farRS,h.farPR.symm,h.farPS.symm⟩

theorem BareSq.flip (h : G.BareSq a b c d p q r s) : G.BareSq b a d c q p s r :=
  ⟨h.toSq.flip,h.farPQ.symm,h.farQS,h.farQR,h.farPS,h.farPR,h.farRS.symm⟩

end Chroma.Frame
end

/- EarFamily -/
section
namespace Chroma
open Finset

abbrev EarFamily := ℕ → ℕ → ℕ → Prop

structure EarRules (n : ℕ) (E : EarFamily) : Prop where
  legal : ∀ {i j t}, E i j t → i < n ∧ j < n ∧ i ≠ j ∧ 1 ≤ t ∧ t ≤ 5 ∧
    5 ≤ arcGap n i j + t ∧ (arcGap n i j + t) % 2 = 1
  flip : ∀ {i j t}, E i j t → E j i t
  unique : ∀ {i j t u}, E i j t → E i j u → t = u
  meet : ∀ {i j k t u}, E i j t → E i k u → j ≠ k → n+2 ≤ arcGap n j k + t + u
  apart : ∀ {a b c d t u}, a < b → b < c → c < d → E a b t → E c d u →
    n ≤ c-b + (n+a-d) + t + u
  nested : ∀ {a b c d t u}, a < b → b < c → c < d → E a d t → E b c u →
    n ≤ b-a + (d-c) + t + u
  cross : ∀ {a b c d t u}, a < b → b < c → c < d → E a c t → E b d u →
    n ≤ b-a + (d-c) + t + u ∧ n ≤ c-b + (n+a-d) + t + u

def GoodTwelve (E : EarFamily) : Prop :=
  (∃ i j t, E i j t ∧ t ≤ 2) ∨
    ((∀ i j t, E i j t → 3 ≤ t) ∧ ∀ a b c d, a < b → b < c → c < d →
      E a c 3 → E b d 3 → b-a = 3 ∧ c-b = 3 ∧ d-c = 3 ∧ 12+a-d = 3)

def Works (E : EarFamily) (d : ℕ → ℕ) : Prop :=
  ∀ i j t, E i j t → Respects d i j t

def Frame.ears {V : Type} [DecidableEq V] (G : Frame V) (n : ℕ) (v : ℕ → V) : EarFamily :=
  fun i j t => t ≤ 5 ∧ G.HasEar n v i j t

end Chroma
end

/- SmallCounting -/
section
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {T : Finset V}

/-- A uniform linear bound for points, odd rings and the surviving theta blocks. -/
private theorem thin_count (h : G.Thin) (hl : G.Linked 2) :
    3 ≤ G.holes ∧ 3 * G.verts.card + 6 ≤ 5 * G.holes ∧
    (G.holes ≤ 4 → G.holes = 3 ∧ (G.verts.card = 1 ∨ G.verts.card = 3)) := by
  rcases h with hc | ⟨l,p,hv,ho⟩ | ⟨hh,R,ht⟩
  · obtain ⟨x,hx⟩ := card_eq_one.mp hc
    have hb := G.boundary_verts
    rw [hx, G.boundary_single] at hb
    omega
  · have hh := p.holes_len hv
    have hc := List.toFinset_card_of_nodup p.nodup
    rw [hv] at hc
    have := Nat.odd_iff.mp ho
    obtain ⟨a,b,t,rfl,_⟩ := p
    simp only [List.length_cons] at *
    omega
  · have hj := ht.1
    have ha : G.joints.card ≤ G.verts.card := card_le_card (filter_subset _ _)
    have := hl.card_eq_holes_add_joints (hl.three_of_two (by omega))
    omega

private theorem Block.thin_count (ht : G.Block T) (h : G.BlocksThin) :
    3 ≤ G.boundary T ∧ 3 * T.card + 6 ≤ 5 * G.boundary T ∧
    (G.boundary T ≤ 4 → G.boundary T = 3 ∧ (T.card = 1 ∨ T.card = 3)) := by
  have hm := Chroma.Frame.thin_count (h T ht) ht.2.2.1
  rwa [G.holes_restrict ht.2.1, G.restrict_verts ht.2.1] at hm

private theorem thin_many (h : G.BlocksThin) (hl : G.Linked 1)
    (hh : G.holes ≤ 7) (hc : G.holes + 4 < G.verts.card) :
    4 ≤ G.blocks.card ∧ G.blocks.card + 2 ≤ G.holes := by
  have hn := card_pos.mp (show 0 < G.verts.card by omega)
  have hb := hl.blocks_card_le hn fun _ ht => ((mem_blocks.mp ht).thin_count h).1
  have hs : (∑ T ∈ G.blocks, (3 * T.card + 6)) ≤ ∑ T ∈ G.blocks, 5 * G.boundary T :=
    sum_le_sum fun _ ht => ((mem_blocks.mp ht).thin_count h).2.1
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, smul_eq_mul,
    G.sum_card_blocks, hl.sum_boundary_blocks hn] at hs
  have hp := G.boundary_parity (Subset.refl _)
  rw [G.boundary_verts] at hp
  have := card_pos.mpr (G.blocks_nonempty hn)
  omega

/-- When the small-hole bound fails, some triangle has at least two exits. -/
private theorem two_exits (hl : G.Linked 1) (hc : G.holes + 4 < G.verts.card)
    (hh : G.holes ≤ 7) (hb : G.blocks.card + 2 ≤ G.holes) :
    ∃ T, G.Block T ∧ 4 < G.cross T + T.card := by
  have hn := card_pos.mp (show 0 < G.verts.card by omega)
  by_contra! h
  have hs : (∑ T ∈ G.blocks, (G.cross T + T.card)) ≤ ∑ _ ∈ G.blocks, 4 :=
    sum_le_sum fun _ ht => h _ (mem_blocks.mp ht)
  rw [sum_add_distrib, G.sum_card_blocks, hl.sum_cross_blocks hn, sum_const, smul_eq_mul] at hs
  have hp := G.boundary_parity (Subset.refl _)
  rw [G.boundary_verts] at hp
  have := card_pos.mpr (G.blocks_nonempty hn)
  omega

private theorem exit_destinations (hl : G.Linked 1) (ht : G.Block T)
    (hc : 1 < G.cross T) :
    ∃ x ∈ T, ∃ u ∈ G.nb x, u ∉ T ∧ ∃ y ∈ T, ∃ v ∈ G.nb y, v ∉ T ∧ u ≠ v := by
  rw [G.cross_eq_card] at hc
  obtain ⟨⟨x,u⟩,⟨y,v⟩,ha,hb,ne⟩ := one_lt_card_iff.mp hc
  obtain ⟨hx,hu⟩ := mem_sigma.mp ha
  obtain ⟨hy,hv⟩ := mem_sigma.mp hb
  obtain ⟨he,hu⟩ := mem_sdiff.mp hu
  obtain ⟨hf,hv⟩ := mem_sdiff.mp hv
  refine ⟨x,hx,u,he,hu,y,hy,v,hf,hv,?_⟩
  rintro rfl
  obtain ⟨_,h⟩ := hl.bridge_of_exit ht hx he hu
  obtain ⟨rfl,_⟩ := h.only (h.block_subset ht hx h.src hy) (mem_sdiff.mp h.dst).2 hf
  exact ne rfl

/-- At four or more blocks only points and triangles fit. Two distinct
singleton blocks would already remove four vertices from the upper bound. -/
theorem BlocksThin.adjacent_triangles (h : G.BlocksThin) (p : G.P3) (hl : G.Linked 1)
    (hh : G.holes ≤ 7) (hc : G.holes + 4 < G.verts.card) :
    ∃ T U, G.Block T ∧ G.Block U ∧ T ≠ U ∧ T.card = 3 ∧ U.card = 3 ∧
      G.boundary T = 3 ∧ G.boundary U = 3 ∧ ∃ x ∈ T, ∃ y ∈ U, y ∈ G.nb x := by
  obtain ⟨hk,hb⟩ := thin_many h hl hh hc
  have small (T : Finset V) (ht : G.Block T) :=
    (ht.thin_count h).2.2 (by have := p.block_boundary_le hl ht; omega)
  obtain ⟨T,ht,hm⟩ := two_exits hl hc hh hb
  obtain ⟨bt,ct⟩ := small T ht
  have := G.cross_le_boundary T
  have et : T.card = 3 := by omega
  obtain ⟨x,hx,u,he,hu,y,hy,v,hf,hv,hne⟩ := exit_destinations hl ht (by omega)
  by_contra hn
  have point {a b : V} (ha : a ∈ T) (he : b ∈ G.nb a) (hb : b ∉ T) : G.Block {b} := by
    obtain ⟨U,⟨hw,hu⟩,_⟩ := G.unique_block (G.sub he)
    have hd : T ≠ U := by rintro rfl; contradiction
    obtain ⟨_,hc⟩ := small U hw
    rcases hc with hc | hc
    · obtain ⟨z,rfl⟩ := card_eq_one.mp hc
      obtain rfl := mem_singleton.mp hu
      exact hw
    exact (hn ⟨T,U,ht,hw,hd,et,hc,bt,(small U hw).1,a,ha,b,hu,he⟩).elim
  have hsub : ({{u},{v}} : Finset (Finset V)) ⊆ G.blocks :=
    insert_subset (mem_blocks.mpr (point hx he hu))
      (singleton_subset_iff.mpr (mem_blocks.mpr (point hy hf hv)))
  have hlow : (∑ T ∈ ({{u},{v}} : Finset (Finset V)), (3 - T.card)) ≤
      ∑ T ∈ G.blocks, (3 - T.card) := sum_le_sum_of_subset hsub
  simp [hne] at hlow
  have heq : (∑ T ∈ G.blocks, (3 - T.card)) + ∑ T ∈ G.blocks, T.card =
      ∑ _ ∈ G.blocks, 3 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun U hU => Nat.sub_add_cancel ?_
    have := (small U (mem_blocks.mp hU)).2
    omega
  rw [G.sum_card_blocks, sum_const, smul_eq_mul] at heq
  omega

end Chroma.Frame
end

/- ShortJoin -/
section
namespace Chroma.Frame
open Finset Short

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {s : Table} {f : ℕ → V} {p q : V → Hue}

theorem OnPiece.combine (hp : G.OnPiece S p q) (hq : G.OnPiece (G.verts \ S) q p) :
    G.Filled := by
  let g (x : V) := if x ∈ S then p x else q x
  let k (x : V) := if x ∈ G.verts \ S then q x else p x
  have he (x : V) (hx : x ∈ G.verts) : g x = k x := by
    by_cases h : x ∈ S <;> simp [g,k,h,hx]
  have key (x : V) (hx : x ∈ G.verts) : (∀ y ∈ G.nb x, g x ≠ g y) ∧ G.Local g x := by
    by_cases h : x ∈ S
    · exact hp x h
    have hk : (∀ y ∈ G.nb x, k x ≠ k y) ∧ G.Local k x := hq x (mem_sdiff.mpr ⟨hx,h⟩)
    refine ⟨fun y hy => ?_,?_⟩
    · rw [he x hx,he y (G.sub hy)]
      exact hk.1 y hy
    rw [Local,he x hx,image_congr (fun y hy => he y (G.sub hy))]
    exact hk.2
  exact ⟨g,fun _ _ h => (key _ (G.src h)).1 _ h,fun x hx => (key x hx).2⟩

theorem Models.far_count (m : (G.restrict S).Models s f)
    (hc : G.Cubic) (hw : WellFormed s) {i : ℕ} (hi : i < s.length) :
    (G.nb (f i) \ S).card + (typed s i).card = 3 := by
  have hx := m.copy.verts (mem_image_of_mem f (mem_range.mpr hi))
  have hd := card_sdiff_add_card_inter (G.nb (f i)) S
  rwa [← G.restrict_nb (mem_inter.mp hx).2,m.nb i hi,m.copy.card hi hw,
    hc _ (mem_inter.mp hx).1] at hd

theorem Models.exit_index (m : (G.restrict S).Models s f) (hw : WellFormed s)
    {x y : V} (hx : x ∈ S) (hy : y ∈ G.nb x) (hn : y ∉ S) :
    ∃ i < s.length, f i = x ∧ (typed s i).card ≠ 3 := by
  have hm : x ∈ (G.restrict S).verts := mem_inter.mpr ⟨G.src hy,hx⟩
  rw [m.verts] at hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  replace hi := mem_range.mp hi
  refine ⟨i,hi,rfl,fun h => hn ?_⟩
  have he : ((G.restrict S).nb (f i)).card = 3 := by rw [m.nb i hi,m.copy.card hi hw,h]
  exact (G.restrict_mem.mp (show y ∈ (G.restrict S).nb (f i) by rwa [G.restrict_full he])).2.2

theorem Marked.far_finite (hq : (G.restrict (G.verts \ S)).Marked q)
    {x y : V} (hx : x ∈ S) (hy : y ∈ G.nb x \ S) : q y ≠ topHue := by
  obtain ⟨he,hn⟩ := mem_sdiff.mp hy
  exact (hq.at_exit (mem_sdiff.mpr ⟨G.sub he,hn⟩) (G.symm he)
    (fun h => (mem_sdiff.mp h).2 hx)).1

theorem Models.fill_start (m : (G.restrict S).Models s f)
    (hc : G.Cubic) (hs : S ⊆ G.verts) (st : Starts s)
    (hr : (G.restrict (G.verts \ S)).Filled) : G.Filled := by
  obtain ⟨q,hq⟩ := hr
  obtain ⟨c,hcol,hout⟩ := st.2 (G.farSum S f q)
  obtain ⟨p,hp,hdraw⟩ := m.draw_piece hc hs st.1 c
  have painted : G.OnPiece S p q := by
    refine hdraw q ⟨hcol,fun i hi hd => ⟨?_,.inr (hout i hi hd)⟩⟩
    have hm := (mem_inter.mp (m.copy.verts (mem_image_of_mem f (mem_range.mpr hi)))).2
    rw [(hout i hi hd).1,farHues]
    rintro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    exact hq.far_finite hm hy he
  let g (x : V) := if x ∈ S then p x else q x
  refine ⟨g,hq.extend_top (fun _ h => ite_eq_right (mem_sdiff.mp h).2) ?_ ?_⟩
  · intro x hx y hy hn
    have hys : y ∈ S := by
      by_contra h
      exact hn (mem_sdiff.mpr ⟨G.sub hy,h⟩)
    obtain ⟨i,hi,rfl,hd⟩ := m.exit_index st.1 hys (G.symm hy) (mem_sdiff.mp hx).2
    exact (ite_eq_left hys).trans ((hp i hi).trans (hout i hi hd).1)
  intro x hx hn
  apply painted x
  by_contra h
  exact hn (mem_sdiff.mpr ⟨hx,h⟩)

theorem Level.obstructed_of_start (h : G.Level) (st : Starts s) : G.Obstructed s := by
  rintro S hs ⟨f,m⟩ hr
  exact h.least.bad (m.fill_start h.cubic hs st hr).paint

end Chroma.Frame
end

/- SmallTriangles -/
section
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {T U : Finset V} {x y : V}

theorem Level.no_triangle_pair (h : G.Level) (ht : T ⊆ G.verts) (hu : U ⊆ G.verts)
    (hd : Disjoint T U) (ct : T.card = 3) (cu : U.card = 3)
    (bt : G.boundary T = 3) (bu : G.boundary U = 3)
    (hx : x ∈ T) (hy : y ∈ U) (he : y ∈ G.nb x) : False := by
  have hs := union_subset ht hu
  have hc : (T ∪ U).card = 6 := by rw [card_union_of_disjoint hd, ct, cu]
  have hfar : 4 ≤ (G.verts \ (T ∪ U)).card := by
    have := card_sdiff_add_card_eq_card hs
    have := h.size
    omega
  have hf := h.three _ hs (by omega) hfar
  let H := G.restrict (T ∪ U)
  have hv : H.verts = T ∪ U := G.restrict_verts hs
  have ht' : T ⊆ H.verts := hv.symm ▸ subset_union_left
  have hu' : U ⊆ H.verts := hv.symm ▸ subset_union_right
  have bt' : H.boundary T = 3 := (G.boundary_restrict subset_union_left).trans bt
  have bu' : H.boundary U = 3 := (G.boundary_restrict subset_union_right).trans bu
  have hh : H.holes = G.cross (T ∪ U) := (G.holes_restrict hs).trans (h.cubic.boundary hs)
  have ha : 1 ≤ H.cross T := by
    rw [H.cross_eq_card]
    exact card_pos.mpr ⟨⟨x,y⟩, mem_sigma.mpr ⟨hx, mem_sdiff.mpr
      ⟨G.restrict_mem.mpr ⟨mem_union_left _ hx, he, mem_union_right _ hy⟩,
        fun e => disjoint_left.mp hd e hy⟩⟩⟩
  have hc' : H.verts \ T = U := by rw [hv]; exact (union_sdiff_cancel_left hd)
  have hi := H.boundary_compl ht'
  rw [bt', hc', bu', hh] at hi
  have hq := h.four_side hs hc.ge hfar (by omega)
  apply h.noDoubleTriangle
  refine ⟨_,hs,hq.has_tt ?_⟩
  intro hl
  have : 2 ≤ H.cross T := hl T ⟨ht', fun e => disjoint_left.mp hd (e (hu' hy)) hy⟩ ⟨x,hx⟩
  omega

/-- In particular six and seven holes allow at most ten and eleven vertices. -/
theorem Level.thin_small (h : G.Level) {S : Finset V} (hs : S ⊆ G.verts)
    (hl : (G.restrict S).Linked 1) (ht : (G.restrict S).BlocksThin)
    (hh : (G.restrict S).holes ≤ 7) : S.card ≤ (G.restrict S).holes + 4 := by
  by_contra! hc
  obtain ⟨T,U,hT,hU,he,ct,cu,bt,bu,x,hx,y,hy,ha⟩ :=
    ht.adjacent_triangles (h.linked.p3_of_three.restrict hs) hl hh
      (by rwa [G.restrict_verts hs])
  rw [G.boundary_restrict (hT.2.1.trans inter_subset_right)] at bt
  rw [G.boundary_restrict (hU.2.1.trans inter_subset_right)] at bu
  exact h.no_triangle_pair (hT.2.1.trans inter_subset_left) (hU.2.1.trans inter_subset_left)
    (hT.disjoint hU he) ct cu bt bu hx hy (G.restrict_sub S _ ha)

end Chroma.Frame
end

/- EarPath -/
section
namespace Chroma
open Finset OS
variable {n a b l i j t : ℕ} {P : ℕ → Prop} {f : ℕ → ℕ}

theorem arcGap_mod (he : n % 2 = 0) (hi : i < n) (hj : j < n) :
    arcGap n i j % 2 = (i+j) % 2 := by
  unfold arcGap Nat.dist
  omega

/-- A simple arc on numbered positions. Its support includes both ends. -/
structure WheelArc (n a b l : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ) : Prop where
  pos : 0 < l
  first : f 0 = a
  last : f l = b
  span : ∀ x ≤ l, f x < n ∧ P (f x)
  cover : ∀ x < n, P x → ∃ y ≤ l, f y = x
  inj : ∀ x ≤ l, ∀ y ≤ l, f x = f y → x = y
  step : ∀ x < l, f (x+1) = roll n (f x) ∨ f x = roll n (f (x+1))

theorem WheelArc.line (hab : a < b) (hb : b < n) :
    WheelArc n a b (b-a) (fun i => a ≤ i ∧ i ≤ b) (fun i => a+i) := by
  refine ⟨by omega, rfl, by omega, ?_, ?_, ?_, ?_⟩
  · intro i h; omega
  · intro i h hi; exact ⟨i-a, by omega, by omega⟩
  · intro i h j k e; omega
  · intro i h
    left
    show a+(i+1) = roll n (a+i)
    unfold roll
    split <;> omega

def turnAt (n b i : ℕ) := if b+i < n then b+i else b+i-n

theorem WheelArc.wrap (hab : a < b) (hb : b < n) :
    WheelArc n b a (n+a-b) (fun i => b ≤ i ∨ i ≤ a) (turnAt n b) := by
  refine ⟨by omega, by simp [turnAt,hb], ?_, ?_, ?_, ?_, ?_⟩
  · unfold turnAt; split <;> omega
  · intro i h
    dsimp [turnAt]
    split <;> omega
  · intro i h hi
    rcases hi with hi | hi
    · exact ⟨i-b, by omega, by unfold turnAt; split <;> omega⟩
    · exact ⟨n+i-b, by omega, by unfold turnAt; split <;> omega⟩
  · intro i h j k e
    unfold turnAt at e
    split_ifs at e <;> omega
  · intro i h
    left
    unfold turnAt roll
    split_ifs <;> omega

theorem WheelArc.rev (h : WheelArc n a b l P f) :
    WheelArc n b a l P (fun i => f (l-i)) := by
  refine ⟨h.pos, h.last, by simpa using h.first, fun i _ => h.span _ (Nat.sub_le _ _),
    ?_, ?_, ?_⟩
  · intro i hi hp
    obtain ⟨j,hj,rfl⟩ := h.cover _ hi hp
    exact ⟨l-j, Nat.sub_le _ _, congrArg f (by omega)⟩
  · intro i hi j hj e
    have := h.inj _ (Nat.sub_le l i) _ (Nat.sub_le l j) e
    omega
  · intro i hi
    have hs := h.step (l-(i+1)) (by omega)
    rw [show l-(i+1)+1 = l-i by omega] at hs
    exact hs.symm

namespace Frame
variable {V : Type} {G : Frame V} {v w u : ℕ → V} {k : ℕ}

theorem Ear.swap (h : G.Ear n v i j t w) :
    G.Ear n v j i t (fun k => w (t-k)) := by
  refine ⟨h.right, h.left, h.ne.symm, h.pos, h.last, by simpa using h.first, ?_, ?_, ?_,
    fun ht => (h.fresh ht).symm⟩
  · intro x hx y hy e
    have hx' := mem_range.mp hx
    have hy' := mem_range.mp hy
    have := h.inj (mem_range.mpr (show t-x < t+1 by omega))
      (mem_range.mpr (show t-y < t+1 by omega)) e
    omega
  · intro k hk
    have he := G.symm (h.edge (t-(k+1)) (by omega))
    rw [show t-(k+1)+1=t-k by omega] at he
    exact he
  · intro k hk hkt
    exact h.outside _ (by omega) (by omega)

/-- An injective half-open path, so the next piece may start at its right end. -/
structure HalfStep (G : Frame V) (l : ℕ) (w : ℕ → V) : Prop where
  inj : ∀ i < l, ∀ j < l, w i = w j → i = j
  edge : ∀ i < l, w (i+1) ∈ G.nb (w i)

theorem Ear.half (h : G.Ear n v i j t w) : G.HalfStep t w :=
  ⟨fun _ hi _ hj => h.inj (mem_range.mpr (Nat.lt_succ_of_lt hi))
    (mem_range.mpr (Nat.lt_succ_of_lt hj)), h.edge⟩

theorem Circuit.arc_half (c : G.Circuit n v) (h : WheelArc n a b l P f) :
    G.HalfStep l (fun i => v (f i)) := by
  refine ⟨fun i hi j hj e => h.inj i hi.le j hj.le
    (c.inj (mem_range.mpr (h.span i hi.le).1) (mem_range.mpr (h.span j hj.le).1) e), ?_⟩
  intro i hi
  rcases h.step i hi with he | he
  · rw [he]; exact c.edge _ (h.span i hi.le).1
  · rw [he]; exact G.symm (c.edge _ (h.span _ hi).1)

theorem HalfStep.join (h : G.HalfStep l w) (g : G.HalfStep k u) (he : w l = u 0)
    (hs : ∀ i < l, ∀ j < k, w i ≠ u j) :
    ∃ z, G.HalfStep (l+k) z ∧ (∀ i ≤ l, z i = w i) ∧ (∀ j, z (l+j) = u j) := by
  let z (i : ℕ) := if i < l then w i else u (i-l)
  have left (i : ℕ) (hi : i ≤ l) : z i = w i := by
    rcases hi.eq_or_lt with rfl|hi
    · simp [z,he]
    · simp [z,hi]
  have right (i : ℕ) (hi : l ≤ i) : z i = u (i-l) := by simp [z, Nat.not_lt_of_ge hi]
  refine ⟨z, ⟨?_,?_⟩, left, fun i => by simp [z]⟩
  · intro i hi j hj e
    by_cases ha : i < l <;> by_cases hb : j < l
    · rw [left _ ha.le,left _ hb.le] at e
      exact h.inj _ ha _ hb e
    · rw [left _ ha.le,right _ (by omega)] at e
      exact (hs _ ha _ (by omega) e).elim
    · rw [right _ (by omega),left _ hb.le] at e
      exact (hs _ hb _ (by omega) e.symm).elim
    · rw [right _ (by omega),right _ (by omega)] at e
      have := g.inj (i-l) (by omega) (j-l) (by omega) e
      omega
  · intro i hi
    by_cases ha : i < l
    · rw [left _ ha,left _ ha.le]
      exact h.edge i ha
    rw [right _ (by omega),right _ (by omega),show i+1-l=i-l+1 by omega]
    exact g.edge _ (by omega)

theorem HalfStep.close (h : G.HalfStep l w) (hl : 3 ≤ l) (he : w l = w 0) :
    G.Circuit l w := by
  refine ⟨hl, fun _ hi _ hj => h.inj _ (mem_range.mp hi) _ (mem_range.mp hj), ?_⟩
  intro i hi
  have hv := h.edge _ hi
  unfold roll
  split
  · exact hv
  rw [show i+1=l by omega,he] at hv
  exact hv

end Frame
end Chroma
end

/- Moore -/
section
/-! The three layers around a vertex when the girth is at least seven. -/
namespace Chroma.Frame
open Finset Chroma.OS

variable {V : Type} {G : Frame V} {r a b c d e t : V}

namespace Moore

theorem ofList (l : List V) (z : V) (hn : 3 ≤ l.length) (hd : l.Nodup)
    (he : ∀ i < l.length, (l[roll l.length i]?).getD z ∈ G.nb ((l[i]?).getD z)) :
    G.HasCircuit l.length := by
  refine ⟨fun i => (l[i]?).getD z,hn,?_,he⟩
  intro i hi j hj eq
  change (l[i]?).getD z = (l[j]?).getD z at eq
  rw [List.getElem?_eq_getElem (mem_range.mp hi),List.getElem?_eq_getElem (mem_range.mp hj),
    Option.getD_some,Option.getD_some] at eq
  exact hd.getElem_inj_iff.mp eq

theorem three (ab : b ∈ G.nb a) (bc : c ∈ G.nb b) (ca : a ∈ G.nb c) :
    G.HasCircuit 3 := by
  refine ofList [a,b,c] a (by simp)
    (by simp [G.ne ab,G.ne bc,(G.ne ca).symm]) ?_
  intro i hi
  change i < 3 at hi
  interval_cases i
  · exact ab
  · exact bc
  exact ca

theorem four (ab : b ∈ G.nb a) (bc : c ∈ G.nb b) (cd : d ∈ G.nb c) (da : a ∈ G.nb d)
    (ac : a ≠ c) (bd : b ≠ d) : G.HasCircuit 4 := by
  refine ofList [a,b,c,d] a (by simp)
    (by simp [G.ne ab,ac,(G.ne da).symm,G.ne bc,bd,G.ne cd]) ?_
  intro i hi
  change i < 4 at hi
  interval_cases i
  · exact ab
  · exact bc
  · exact cd
  exact da

theorem five (ab : b ∈ G.nb a) (bc : c ∈ G.nb b) (cd : d ∈ G.nb c)
    (de : e ∈ G.nb d) (ea : a ∈ G.nb e) (hn : [a,b,c,d,e].Nodup) :
    G.HasCircuit 5 := by
  refine ofList [a,b,c,d,e] a (by simp) hn ?_
  intro i hi
  change i < 5 at hi
  interval_cases i
  · exact ab
  · exact bc
  · exact cd
  · exact de
  exact ea

theorem six (ab : b ∈ G.nb a) (bc : c ∈ G.nb b) (cd : d ∈ G.nb c)
    (de : e ∈ G.nb d) (et : t ∈ G.nb e) (ta : a ∈ G.nb t) (hn : [a,b,c,d,e,t].Nodup) :
    G.HasCircuit 6 := by
  refine ofList [a,b,c,d,e,t] a (by simp) hn ?_
  intro i hi
  change i < 6 at hi
  interval_cases i
  · exact ab
  · exact bc
  · exact cd
  · exact de
  · exact et
  exact ta

variable [DecidableEq V]

def second (G : Frame V) (r : V) : Finset V :=
  (G.nb r).biUnion fun a => (G.nb a).erase r

def ball (G : Frame V) (r : V) : Finset V :=
  insert r (G.nb r ∪ second G r)

theorem parent (hb : b ∈ second G r) :
    b ≠ r ∧ ∃ a ∈ G.nb r, b ∈ G.nb a := by
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp hb
  exact ⟨(mem_erase.mp he).1,a,ha,(mem_erase.mp he).2⟩

theorem away (f3 : ¬ G.HasCircuit 3) (hb : b ∈ second G r) : b ∉ G.nb r := by
  obtain ⟨a,ha,e⟩ := (parent hb).2
  exact fun h => f3 (three ha e (G.symm h))

theorem unique (f4 : ¬ G.HasCircuit 4) (h : b ≠ r) (ha : a ∈ G.nb r)
    (hd : d ∈ G.nb r) (ab : b ∈ G.nb a) (db : b ∈ G.nb d) : a = d := by
  by_contra ne
  exact f4 (four ha ab (G.symm db) (G.symm hd) h.symm ne)

theorem second_card (cubic : G.Cubic) (f4 : ¬ G.HasCircuit 4) (hr : r ∈ G.verts) :
    (second G r).card = 6 := by
  have hp : (↑(G.nb r) : Set V).PairwiseDisjoint (fun a => (G.nb a).erase r) := by
    intro a ha d hd h
    apply disjoint_left.mpr
    intro b hb he
    exact h (unique f4 (mem_erase.mp hb).1 ha hd (mem_erase.mp hb).2 (mem_erase.mp he).2)
  have he (a : V) (ha : a ∈ G.nb r) : ((G.nb a).erase r).card = 2 := by
    rw [card_erase_of_mem (G.symm ha),cubic a (G.sub ha)]
  rw [second,card_biUnion hp,sum_congr rfl he,sum_const,smul_eq_mul,cubic _ hr]

theorem ball_card (cubic : G.Cubic) (f3 : ¬ G.HasCircuit 3) (f4 : ¬ G.HasCircuit 4)
    (hr : r ∈ G.verts) : (ball G r).card = 10 := by
  have h₁ : r ∉ G.nb r ∪ second G r := by
    intro he
    rcases mem_union.mp he with e|e
    · exact G.loop _ e
    exact (parent e).1 rfl
  have h₂ : Disjoint (G.nb r) (second G r) :=
    disjoint_left.mpr fun _ h h' => away f3 h' h
  rw [ball,card_insert_of_notMem h₁,card_union_of_disjoint h₂,cubic _ hr,second_card cubic f4 hr]

theorem dist (f3 : ¬ G.HasCircuit 3) (ha : a ∈ G.nb r) (hb : b ∈ second G r) : a ≠ b :=
  fun h => away f3 hb (h ▸ ha)

theorem chain (f3 : ¬ G.HasCircuit 3) (ha : a ∈ G.nb r) (hd : d ∈ G.nb r)
    (hb : b ∈ second G r) (hc : c ∈ second G r) (ad : a ≠ d) (bc : b ≠ c) :
    [r,a,b,c,d].Nodup := by
  simp [G.ne ha,G.ne hd,(parent hb).1.symm,(parent hc).1.symm,
    dist f3 ha hb,dist f3 ha hc,ad,bc,(dist f3 hd hb).symm,(dist f3 hd hc).symm]

theorem independent (f3 : ¬ G.HasCircuit 3) (f5 : ¬ G.HasCircuit 5)
    (hb : b ∈ second G r) (hc : c ∈ second G r) : c ∉ G.nb b := by
  intro bc
  obtain ⟨a,ha,ab⟩ := (parent hb).2
  obtain ⟨d,hd,dc⟩ := (parent hc).2
  by_cases ad : a = d
  · subst d
    exact f3 (three ab bc (G.symm dc))
  exact f5 (five ha ab bc (G.symm dc) (G.symm hd) (chain f3 ha hd hb hc ad (G.ne bc)))

theorem exits (cubic : G.Cubic) (f3 : ¬ G.HasCircuit 3) (f4 : ¬ G.HasCircuit 4)
    (f5 : ¬ G.HasCircuit 5) (b : V) (hb : b ∈ second G r) :
    (G.nb b \ ball G r).card = 2 := by
  obtain ⟨br,a,ha,ab⟩ := parent hb
  have he : G.nb b \ ball G r = (G.nb b).erase a := by
    ext x
    rw [mem_sdiff,mem_erase]
    constructor
    · rintro ⟨h,h'⟩
      refine ⟨?_,h⟩
      rintro rfl
      exact h' (mem_insert_of_mem (mem_union_left _ ha))
    rintro ⟨ne,h⟩
    refine ⟨h,?_⟩
    intro hx
    rcases mem_insert.mp hx with rfl|hx
    · exact away f3 hb (G.symm h)
    rcases mem_union.mp hx with hx|hx
    · exact ne (unique f4 br hx ha (G.symm h) ab)
    exact independent f3 f5 hb hx h
  rw [he,card_erase_of_mem (G.symm ab),cubic b (G.sub ab)]

theorem split_exits (r : V) (f3 : ¬ G.HasCircuit 3) (f4 : ¬ G.HasCircuit 4)
    (f6 : ¬ G.HasCircuit 6) :
    (↑(second G r) : Set V).PairwiseDisjoint (fun b => G.nb b \ ball G r) := by
  intro b hb c hc bc
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨bx,out⟩ := mem_sdiff.mp hx
  have cx := (mem_sdiff.mp hy).1
  obtain ⟨a,ha,ab⟩ := (parent hb).2
  obtain ⟨d,hd,dc⟩ := (parent hc).2
  have xa : x ≠ a := by
    rintro rfl
    exact out (mem_insert_of_mem (mem_union_left _ ha))
  by_cases ad : a = d
  · subst d
    exact f4 (four ab bx (G.symm cx) (G.symm dc) xa.symm bc)
  have hn := chain f3 ha hd hb hc ad bc
  have xr : x ≠ r := fun e => out (mem_insert.mpr (.inl e))
  have xd : x ≠ d := fun e => out (mem_insert_of_mem (mem_union_left _ (e.symm ▸ hd)))
  refine f6 (six ha ab bx (G.symm cx) (G.symm dc) (G.symm hd) ?_)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at hn ⊢
  exact ⟨⟨hn.1.1,hn.1.2.1,xr.symm,hn.1.2.2⟩,⟨hn.2.1.1,xa.symm,hn.2.1.2⟩,
    ⟨G.ne bx,hn.2.2.1⟩,⟨(G.ne cx).symm,xd⟩,hn.2.2.2⟩

end Moore

open Moore
variable [DecidableEq V]

theorem High.moore (h : G.High) (f3 : ¬ G.HasCircuit 3) (f4 : ¬ G.HasCircuit 4)
    (f5 : ¬ G.HasCircuit 5) (f6 : ¬ G.HasCircuit 6) : 22 ≤ G.verts.card := by
  obtain ⟨r,hr⟩ := card_pos.mp ((by decide : 0 < 16).trans_le h.size)
  let T := (second G r).biUnion fun b => G.nb b \ ball G r
  have ht : T.card = 12 := by
    unfold T
    rw [card_biUnion (split_exits r f3 f4 f6),sum_congr rfl (exits h.cubic f3 f4 f5),
      sum_const,smul_eq_mul,second_card h.cubic f4 hr]
  have hd : Disjoint (ball G r) T := by
    apply disjoint_left.mpr
    intro x hx he
    obtain ⟨_,_,hs⟩ := mem_biUnion.mp he
    exact (mem_sdiff.mp hs).2 hx
  have hs : ball G r ∪ T ⊆ G.verts := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · rcases mem_insert.mp hx with rfl|hx
      · exact hr
      rcases mem_union.mp hx with hx|hx
      · exact G.sub hx
      obtain ⟨a,_,ha⟩ := (parent hx).2
      exact G.sub ha
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    exact G.sub (mem_sdiff.mp he).1
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd,ball_card h.cubic f3 f4 hr,ht] at hc
  exact hc

end Chroma.Frame
end

/- NearDef -/
section
namespace Chroma.Frame
open Finset OS
variable {V : Type} [DecidableEq V]

def Touches (G : Frame V) (n : ℕ) (v : ℕ → V) : Prop :=
  ∃ i < n, G.HasTri (v i)

def turns (G : Frame V) (n : ℕ) (v : ℕ → V) : Finset ℕ :=
  (range n).filter fun i => (G.nb (v i) ∩ G.nb (v (roll n i))).Nonempty

structure Near (G : Frame V) (n : ℕ) (v : ℕ → V) : Prop extends G.Circuit n v where
  big : 4 ≤ n
  hit : G.Touches n v
  least : ∀ m, 4 ≤ m → m < n → ∀ w, G.Circuit m w → ¬ G.Touches m w
  best : ∀ w, G.Circuit n w → G.Touches n w → (G.turns n w).card ≤ (G.turns n v).card

end Chroma.Frame
end

/- EarWalk -/
section
namespace Chroma.Frame
open Finset OS
variable {V : Type} {G : Frame V} {v w u : ℕ → V}
  {n a b c l i j t : ℕ} {P : ℕ → Prop} {f : ℕ → ℕ}

theorem Circuit.arc_then (C : G.Circuit n v) (h : WheelArc n a b l P f)
    (e : G.Ear n v b c t w) :
    ∃ z, G.HalfStep (l+t) z ∧ (∀ i ≤ l, z i = v (f i)) ∧ (∀ j, z (l+j) = w j) := by
  apply (C.arc_half h).join e.half ((congrArg v h.last).trans e.first.symm)
  intro i hi j hj eq
  have ht := (h.span i hi.le).1
  rcases Nat.eq_zero_or_pos j with rfl|hp
  · rw [e.first, ← h.last] at eq
    exact hi.ne (h.inj _ hi.le _ le_rfl
      (C.inj (mem_range.mpr ht) (mem_range.mpr (h.span l le_rfl).1) eq))
  exact e.outside _ hp hj _ ht eq.symm

/-- Cutting along an ear retains the indicated arc and the entire ear. -/
theorem Ear.cut (e : G.Ear n v b a t w) (C : G.Circuit n v)
    (h : WheelArc n a b l P f) (hs : 3 ≤ t+l) :
    ∃ z, G.Circuit (t+l) z ∧
      (∀ i < n, P i → ∃ k < t+l, z k = v i) ∧ (∀ i < t, z (l+i) = w i) := by
  rw [Nat.add_comm t]
  obtain ⟨z,hz,hl,hr⟩ := C.arc_then h e
  have ht := e.pos
  refine ⟨z, hz.close (by omega) (by rw [hr,e.last,hl _ (Nat.zero_le _),h.first]), ?_,
    fun i _ => hr i⟩
  intro i hi hp
  obtain ⟨k,hk,rfl⟩ := h.cover _ hi hp
  exact ⟨k,by omega,hl _ hk⟩

theorem Ear.sizes (e : G.Ear n v i j t w) (h : i < j) :
    3 ≤ t+(j-i) ∧ 3 ≤ t+(n+i-j) := by
  have ht := e.pos
  have hj := e.right
  by_cases h₁ : t = 1
  · obtain ⟨h₂,h₃⟩ := e.fresh h₁
    unfold roll at h₂ h₃
    split at h₂ <;> split at h₃ <;> omega
  omega

theorem Ear.linear (e : G.Ear n v i j t w) (C : G.Circuit n v) (h : i < j) :
    G.HasCircuit (t + (j-i)) ∧ G.HasCircuit (t + (n+i-j)) := by
  obtain ⟨hl,hr⟩ := e.sizes h
  obtain ⟨x,hx,_⟩ := e.cut C (WheelArc.line h e.right).rev hl
  obtain ⟨y,hy,_⟩ := e.cut C (WheelArc.wrap h e.right) hr
  exact ⟨⟨x,hx⟩,y,hy⟩

theorem Ear.both (e : G.Ear n v i j t w) (C : G.Circuit n v) :
    G.HasCircuit (t + Nat.dist i j) ∧ G.HasCircuit (t + (n - Nat.dist i j)) := by
  have hi := e.left
  have hj := e.right
  have hd := e.ne
  unfold Nat.dist
  rcases lt_or_ge i j with h|h
  · rw [show i-j+(j-i)=j-i by omega,show n-(j-i)=n+i-j by omega]
    exact e.linear C h
  rw [show i-j+(j-i)=i-j by omega,show n-(i-j)=n+j-i by omega]
  exact e.swap.linear C (by omega)

theorem Ear.circuits (e : G.Ear n v i j t w) (C : G.Circuit n v) :
    G.HasCircuit (t + arcGap n i j) ∧ G.HasCircuit (t + (n - arcGap n i j)) := by
  have h := e.both C
  unfold arcGap
  rcases le_total (Nat.dist i j) (n - Nat.dist i j) with hl|hr
  · rw [min_eq_left hl]
    exact h
  have hi := e.left
  have hj := e.right
  rw [min_eq_right hr,show n-(n-Nat.dist i j) = Nat.dist i j by unfold Nat.dist; omega]
  exact h.symm

theorem Ear.short (e : G.Ear n v i j t w) (C : G.Circuit n v) (hn : 12 ≤ n)
    (htri : ¬ G.HasCircuit 3) (hmin : G.NoEvenBelow n) (ht : t ≤ 5) :
    5 ≤ t + arcGap n i j ∧ (t + arcGap n i j) % 2 = 1 := by
  have h := (e.circuits C).1
  have hl : t + arcGap n i j < n := by unfold arcGap; omega
  have hp : (t + arcGap n i j) % 2 ≠ 0 := fun h₁ => hmin _ hl h₁ h
  have h₃ : t + arcGap n i j ≠ 3 := fun h₁ => htri (h₁ ▸ h)
  obtain ⟨z,hz⟩ := h
  have := hz.size
  omega

theorem Ear.parity (e : G.Ear n v i j t w) (C : G.Circuit n v) (hn : 12 ≤ n)
    (he : n % 2 = 0) (htri : ¬ G.HasCircuit 3) (hmin : G.NoEvenBelow n) (ht : t ≤ 5) :
    (i+j+t) % 2 = 1 := by
  have h := (e.short C hn htri hmin ht).2
  have hg := arcGap_mod he e.left e.right
  omega

end Chroma.Frame
end

/- RingSeeds -/
section
namespace Chroma.Short
open Finset OS

/-- A new table names vertex i by a i in the old one. -/
def Renames (s t : Table) (a : ℕ → ℕ) : Prop :=
  s.length = t.length ∧ perm s.length a ∧
    ∀ i < t.length, typed s (a i) = (typed t i).image a

instance (s t : Table) (a : ℕ → ℕ) : Decidable (Renames s t a) := by
  unfold Renames
  infer_instance

end Chroma.Short

namespace Chroma.Frame
open Finset Short Short.Forest OS

variable {V : Type} [DecidableEq V] {H : Frame V} {x : V} {s t : Table} {f : ℕ → V}

theorem Models.rename (m : H.Models s f) {a : ℕ → ℕ} (h : Renames s t a) :
    H.Models t (f ∘ a) := by
  have l : Listing H s.length f := ⟨m.verts,m.inj⟩
  have l' : Listing H t.length (f ∘ a) := h.1 ▸ l.reindex h.2.1
  refine ⟨l'.verts,l'.inj,fun i hi => ?_⟩
  rw [Function.comp_apply,m.nb _ (h.2.1 i (h.1.symm ▸ hi)).1,h.2.2 i hi,image_image]

theorem Has.rename (m : H.Has s) (a : ℕ → ℕ) (h : Renames s t a) : H.Has t := by
  obtain ⟨f,hf⟩ := m
  exact ⟨_,hf.rename h⟩

private theorem ring_model (h : H.OddRing) (hl : H.Linked 2) :
    H.Has (cycleTile H.holes).table := by
  obtain ⟨l,p,hv,_⟩ := h
  rw [p.holes_len hv]
  exact cycle_model p (p.cover hl)

private theorem small_turns {n : ℕ} (hn : n = 3 ∨ n = 5) :
    ∀ i < n, Renames (cycleTile n).table (cycleTile n).table (fun j => (i+j) % n) := by
  rcases hn with rfl|rfl <;> decide +kernel

theorem OddRing.rooted_cycle (h : H.OddRing) (hl : H.Linked 2) (hm : 3 ≤ H.holes)
    (hu : H.holes ≤ 5) (hx : x ∈ H.verts) :
    ∃ f, H.Models (cycleTile H.holes).table f ∧ f 0 = x := by
  have := Nat.odd_iff.mp h.holes_odd
  have hn : H.holes = 3 ∨ H.holes = 5 := by omega
  obtain ⟨f,hf⟩ := ring_model h hl
  rw [hf.verts] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hi' : i < H.holes := by simpa [cycleTile] using hi
  exact ⟨_,hf.rename (small_turns hn i hi'),congrArg f (Nat.mod_eq_of_lt hi')⟩

theorem OddRing.seed (h : H.OddRing) (hl : H.Linked 2) {no4 : Bool}
    (hm : 3 ≤ H.holes) (hu : H.holes ≤ 10) :
    ∃ t ∈ forests no4 H.holes, H.Has t := by
  have := Nat.odd_iff.mp h.holes_odd
  have hh := ring_model h hl
  rcases (show H.holes = 3 ∨ H.holes = 5 ∨ H.holes = 7 ∨ H.holes = 9 by omega) with
    e|e|e|e <;> rw [e] at hh ⊢
  · exact ⟨w3_1,List.Mem.tail _ (.head _),hh.rename id (by decide +kernel)⟩
  · exact ⟨w5_0,List.Mem.head _,
      hh.rename (fun i => [0,1,4,2,3][i]?.getD 0) (by decide +kernel)⟩
  · exact ⟨w7_0,by cases no4 <;> exact List.Mem.head _,
      hh.rename (fun i => [0,1,6,2,5,3,4][i]?.getD 0) (by decide +kernel)⟩
  · exact ⟨w9_0,by cases no4 <;> exact List.Mem.head _,
      hh.rename (fun i => [0,1,8,2,7,3,6,4,5][i]?.getD 0) (by decide +kernel)⟩

theorem single_seed (h : H.verts.card = 1) : H.holes = 3 ∧ H.Has w3_0 := by
  obtain ⟨x,e⟩ := card_eq_one.mp h
  have he : H.nb x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact H.ne hy (mem_singleton.mp (e ▸ H.sub hy : y ∈ ({x} : Finset V))).symm
  refine ⟨by rw [holes,e,sum_singleton,he,card_empty],fun _ => x,?_,?_,?_⟩
  · change H.verts = (range 1).image (fun _ => x)
    rw [e,range_one,image_singleton]
  · intro i hi j hj _
    have : i < 1 := mem_range.mp hi
    have : j < 1 := mem_range.mp hj
    omega
  · intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    rw [he,show typed w3_0 0 = ∅ by decide,image_empty]

end Chroma.Frame
end

/- NearFacts -/
section
namespace Chroma.Frame
open Finset OS
variable {V : Type} {G : Frame V} {x y a b : V} {v w : ℕ → V}
  {n m i j L : ℕ}

theorem Circuit.tri_at (c : G.Circuit 3 v) (hi : i < 3) : G.HasTri (v i) := by
  have h := c.edge _ (roll_lt c.pos (roll 3 i))
  rw [show roll 3 (roll 3 (roll 3 i)) = i by interval_cases i <;> rfl] at h
  exact ⟨_,c.edge i hi,_,G.symm h,c.edge _ (roll_lt c.pos i)⟩

variable [DecidableEq V]

private theorem tri_boundary (xa : a ∈ G.nb x) (xb : b ∈ G.nb x) (ab : b ∈ G.nb a) :
    ({x,a,b} : Finset V) ⊆ G.verts ∧ ({x,a,b} : Finset V).card = 3 ∧
      G.boundary {x,a,b} = 3 := by
  have hx := G.ne xa
  have hy := G.ne xb
  have hz := G.ne ab
  refine ⟨insert_subset (G.src xa) (insert_subset (G.sub xa) (singleton_subset_iff.mpr (G.sub xb))),
    by rw [card_insert_of_notMem (by simp [hx,hy]),card_pair hz], ?_⟩
  have deg {p q r : V} (pq : q ∈ G.nb p) (pr : r ∈ G.nb p) (ne : q ≠ r) :
      (G.nb p ∩ {p,q,r}).card = 2 := by
    rw [inter_insert_of_notMem (G.loop _),
      inter_eq_right.mpr (insert_subset pq (singleton_subset_iff.mpr pr)),card_pair ne]
  have da := deg (G.symm xa) ab hy
  have db := deg (G.symm xb) (G.symm ab) hx
  rw [insert_comm a x] at da
  rw [insert_comm b x,pair_comm b a] at db
  rw [boundary,sum_insert (by simp [hx,hy]),sum_insert (by simp [hz]),sum_singleton,
    deg xa xb hz,da,db]
  decide

/-- Adjacent vertices lying in triangles are in the same triangle. -/
theorem LongStage.adj_triangle (h : G.LongStage) (he : y ∈ G.nb x)
    (hx : G.HasTri x) (hy : G.HasTri y) : ∃ z ∈ G.nb x, z ∈ G.nb y := by
  by_contra hno
  obtain ⟨a,xa,b,xb,ab⟩ := hx
  obtain ⟨p,yp,q,yq,pq⟩ := hy
  obtain ⟨ht,ct,bt⟩ := tri_boundary xa xb ab
  obtain ⟨hu,cu,bu⟩ := tri_boundary yp yq pq
  refine h.toLevel.no_triangle_pair ht hu ?_ ct cu bt bu (mem_insert_self ..) (mem_insert_self ..) he
  refine disjoint_left.mpr ?_
  intro z hz hw
  simp only [mem_insert,mem_singleton] at hz hw
  rcases hz with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl
  · exact G.loop _ he
  · exact hno ⟨_,pq,yq⟩
  · exact hno ⟨_,G.symm pq,yp⟩
  · exact hno ⟨_,xb,ab⟩
  · exact hno ⟨_,xa,yp⟩
  · exact hno ⟨_,xa,yq⟩
  · exact hno ⟨_,xa,G.symm ab⟩
  · exact hno ⟨_,xb,yp⟩
  exact hno ⟨_,xb,yq⟩

theorem mem_turns : i ∈ G.turns n v ↔ i < n ∧
    ∃ z ∈ G.nb (v i), z ∈ G.nb (v (roll n i)) := by
  simp only [turns,mem_filter,mem_range,Finset.Nonempty,mem_inter]

theorem Circuit.turn_left (c : G.Circuit n v) (hi : i ∈ G.turns n v) :
    G.HasTri (v i) := by
  obtain ⟨h,x,hx,hy⟩ := mem_turns.mp hi
  exact ⟨_,c.edge i h,x,hx,hy⟩

theorem Circuit.turn_right (c : G.Circuit n v) (hi : i ∈ G.turns n v) :
    G.HasTri (v (roll n i)) := by
  obtain ⟨h,x,hx,hy⟩ := mem_turns.mp hi
  exact ⟨_,G.symm (c.edge i h),x,hy,hx⟩

namespace Near
variable (c : G.Near n v) (h : G.LongStage)
include c

/-- A shorter cycle that hits a triangle must itself be a triangle. -/
theorem short_tri (d : G.Circuit m w) (hm : m < n) (ht : G.Touches m w) : m = 3 := by
  have hl : ¬ 4 ≤ m := fun he => c.least m he hm w d ht
  have := d.size
  omega

private theorem short_all (d : G.Circuit m w) (hm : m < n) (ht : G.Touches m w)
    (hi : i < m) : G.HasTri (w i) := by
  have := c.short_tri d hm ht
  subst m
  exact d.tri_at hi

include h

private theorem no_chord_lt (hij : i < j) (hj : j < n) (he : v j ∈ G.nb (v i))
    (hf : j ≠ roll n i ∧ i ≠ roll n j) : False := by
  have hn : n ≠ 4 := by
    rintro rfl
    exact h.four_free ⟨_,c.toCircuit⟩
  have e : G.Ear n v i j 1 (fun k => if k = 0 then v i else v j) := by
    refine ⟨by omega,hj,hij.ne,by decide,rfl,rfl,?_,?_,by intros; omega,fun _ => hf⟩
    · intro r hr s hs eq
      have hr' := mem_range.mp hr
      have hs' := mem_range.mp hs
      dsimp only at eq
      split_ifs at eq <;> first | omega | exact ((G.ne he) eq).elim | exact ((G.ne he).symm eq).elim
    intro k hk
    rw [show k = 0 by omega]
    exact he
  obtain ⟨hl,hr⟩ := e.sizes hij
  obtain ⟨u,du,lu,_⟩ := e.cut c.toCircuit (WheelArc.line hij hj).rev hl
  obtain ⟨w,dw,lw,_⟩ := e.cut c.toCircuit (WheelArc.wrap hij hj) hr
  obtain ⟨r,rr,er⟩ := lu i e.left ⟨le_rfl,hij.le⟩
  obtain ⟨s,ss,es⟩ := lw i e.left (.inr le_rfl)
  have hit : G.Touches (1+(j-i)) u ∨ G.Touches (1+(n+i-j)) w := by
    obtain ⟨k,hk,ht⟩ := c.hit
    by_cases hp : i ≤ k ∧ k ≤ j
    · obtain ⟨a,ha,ea⟩ := lu _ hk hp
      exact .inl ⟨a,ha,ea.symm ▸ ht⟩
    obtain ⟨a,ha,ea⟩ := lw _ hk (by omega)
    exact .inr ⟨a,ha,ea.symm ▸ ht⟩
  have ti : G.HasTri (v i) := by
    rcases hit with hu|hw
    · rw [← er]; exact c.short_all du (by omega) hu rr
    rw [← es]; exact c.short_all dw (by omega) hw ss
  have := c.short_tri du (by omega) ⟨r,rr,er.symm ▸ ti⟩
  have := c.short_tri dw (by omega) ⟨s,ss,es.symm ▸ ti⟩
  omega

/-- A chord cuts the selected cycle into two shorter cycles. A triangle on
either side would also force a triangle on the other side. -/
theorem no_chord (hi : i < n) (hj : j < n) (he : v j ∈ G.nb (v i)) :
    j = roll n i ∨ i = roll n j := by
  by_contra! hf
  rcases lt_trichotomy i j with hl|rfl|hl
  · exact c.no_chord_lt h hl hj he hf
  · exact G.loop _ he
  exact c.no_chord_lt h hl hi (G.symm he) hf.symm

theorem turn_out (hi : i < n) (hx : x ∈ G.nb (v i)) (hy : x ∈ G.nb (v (roll n i))) :
    ∀ j < n, x ≠ v j := by
  rintro j hj rfl
  have hp := c.no_chord h hi hj hx
  have hq := c.no_chord h (roll_lt c.pos i) hj hy
  have hn := c.big
  generalize hk : roll n i = k at hp hq
  unfold roll at hk hp hq
  split_ifs at hk hp hq <;> omega

/-- A triangle through the numbered point uses one and only one edge of the
circle. The alternative vertex is outside the entire circle. -/
theorem tri_edge (hi : i < n) (hx : x ∈ G.nb (v i)) (hy : y ∈ G.nb (v i))
    (hxy : y ∈ G.nb x) :
    ((x = v (roll n i) ∨ x = v (behind n i)) ∧ ∀ j < n, y ≠ v j) ∨
    ((y = v (roll n i) ∨ y = v (behind n i)) ∧ ∀ j < n, x ≠ v j) := by
  have hb : behind n i < n := by unfold behind; split <;> omega
  have hr : roll n (behind n i) = i := by unfold roll behind; split_ifs <;> omega
  have off {p q : V} (hq : q ∈ G.nb (v i)) (he : q ∈ G.nb p)
      (hl : p = v (roll n i) ∨ p = v (behind n i)) : ∀ j < n, q ≠ v j := by
    rcases hl with rfl|rfl
    · exact c.turn_out h hi hq he
    exact c.turn_out h hb he (by rw [hr]; exact hq)
  by_cases hp : x = v (roll n i) ∨ x = v (behind n i)
  · exact .inl ⟨hp,off hy hxy hp⟩
  have eb := c.edge _ hb
  rw [hr] at eb
  have hn := c.no_reverse hb hi (congrArg v hr)
  have eq := Board.SmallCore.full hx (c.edge _ hi) (G.symm eb)
    (fun e => hp (.inl e)) (fun e => hp (.inr e)) hn
  have he := hy
  rw [eq,mem_insert,mem_insert,mem_singleton] at he
  have hs := he.resolve_left (G.ne hxy).symm
  exact .inr ⟨hs,off hx (G.symm hxy) hs⟩

theorem turn_of_tri (hi : i < n) (ht : G.HasTri (v i)) :
    i ∈ G.turns n v ∨ behind n i ∈ G.turns n v := by
  have hb : behind n i < n := by unfold behind; split <;> omega
  have hr : roll n (behind n i) = i := by unfold roll behind; split_ifs <;> omega
  obtain ⟨u,hu,w,hw,he⟩ := ht
  rcases c.tri_edge h hi hu hw he with ⟨rfl|rfl,_⟩|⟨rfl|rfl,_⟩
  · exact .inl (mem_turns.mpr ⟨hi,_,hw,he⟩)
  · exact .inr (mem_turns.mpr ⟨hb,_,he,by rw [hr]; exact hw⟩)
  · exact .inl (mem_turns.mpr ⟨hi,_,hu,G.symm he⟩)
  exact .inr (mem_turns.mpr ⟨hb,_,G.symm he,by rw [hr]; exact hu⟩)

theorem turn_nonempty : (G.turns n v).Nonempty := by
  obtain ⟨i,hi,ht⟩ := c.hit
  rcases c.turn_of_tri h hi ht with he|he <;> exact ⟨_,he⟩

theorem turn_not_next (hi : i ∈ G.turns n v) : roll n i ∉ G.turns n v := by
  intro hj
  obtain ⟨ui,p,pa,pb⟩ := mem_turns.mp hi
  obtain ⟨uj,q,qb,qc⟩ := mem_turns.mp hj
  have po := c.turn_out h ui pa pb
  have qo := c.turn_out h uj qb qc
  have hn := c.no_reverse ui uj rfl
  have eq := Board.SmallCore.full pb (c.edge _ uj) (G.symm (c.edge _ ui))
    (po _ (roll_lt c.pos _)) (po _ ui) hn
  have he := qb
  rw [eq,mem_insert,mem_insert,mem_singleton] at he
  have hqp := he.resolve_right fun z => z.elim (qo _ (roll_lt c.pos _)) (qo _ ui)
  subst q
  exact h.four_free (Moore.four (c.edge _ ui) (c.edge _ uj) qc (G.symm pa) hn.symm (G.ne pb))

private theorem turn_dist (hi : i ∈ G.turns n v) (hj : j ∈ G.turns n v) (hne : i ≠ j) :
    i+3 ≤ j ∨ j < i ∧ i+3 ≤ n+j := by
  have ui := (mem_turns.mp hi).1
  have uj := (mem_turns.mp hj).1
  have ha : j ≠ roll n i := fun e => c.turn_not_next h hi (e ▸ hj)
  have hb : j ≠ roll n (roll n i) := by
    rintro rfl
    obtain ⟨p,hp,hq⟩ := h.adj_triangle (c.edge _ (roll_lt c.pos i))
      (c.turn_right hi) (c.turn_left hj)
    exact c.turn_not_next h hi (mem_turns.mpr ⟨roll_lt c.pos i,p,hp,hq⟩)
  generalize hk : roll n i = k at ha hb
  unfold roll at hk hb
  split_ifs at hk hb <;> omega

theorem turn_gap (hi : i ∈ G.turns n v) (hj : j ∈ G.turns n v) (hne : i ≠ j) :
    3 ≤ arcGap n i j := by
  have hp := c.turn_dist h hi hj hne
  have hq := c.turn_dist h hj hi hne.symm
  unfold arcGap Nat.dist
  omega

theorem turn_ear (hi : i ∈ G.turns n v) : G.HasEar n v i (roll n i) 2 := by
  obtain ⟨ui,p,pa,pb⟩ := mem_turns.mp hi
  have ho := c.turn_out h ui pa pb
  have hab := G.ne (c.edge _ ui)
  let l := [v i,p,v (roll n i)]
  have nd : l.Nodup := by simp [l,G.ne pa,hab,(G.ne pb).symm]
  refine ⟨fun k => (l[k]?).getD p,ui,roll_lt c.pos _,fun e => hab (congrArg v e),
    by decide,rfl,rfl,?_,?_,?_,by omega⟩
  · intro r hr s hs eq
    change (l[r]?).getD p = (l[s]?).getD p at eq
    rw [List.getElem?_eq_getElem (show r < l.length from mem_range.mp hr),
      List.getElem?_eq_getElem (show s < l.length from mem_range.mp hs),
      Option.getD_some,Option.getD_some] at eq
    exact nd.getElem_inj_iff.mp eq
  · intro k hk
    interval_cases k
    · exact pa
    exact G.symm pb
  intro k hk hk'
  rw [show k = 1 by omega]
  exact ho

theorem plus_one : G.HasCircuit (n+1) := by
  obtain ⟨i,hi⟩ := c.turn_nonempty h
  obtain ⟨w,hw⟩ := c.turn_ear h hi
  have hn := c.big
  have ui := hw.left
  have eq : 2 + (n - arcGap n i (roll n i)) = n+1 := by
    unfold arcGap Nat.dist roll
    split <;> omega
  rw [← eq]
  exact (hw.circuits c.toCircuit).2

theorem lower (hf : G.NoEvenBelow L) : L ≤ n+1 := by
  by_contra! hl
  by_cases he : n % 2 = 0
  · exact hf n (by omega) he ⟨v,c.toCircuit⟩
  exact hf (n+1) hl (by omega) (c.plus_one h)

end Near
end Chroma.Frame
end

/- GroveChecks -/
section
namespace Chroma.Short
open Finset OS

/-- Add one bridge from the open vertex i of s to vertex zero of t. -/
structure Graft where
  s : Table
  i : ℕ
  t : Table

namespace Graft

def count (a : Graft) := a.s.length + a.t.length

def row (a : Graft) (k : ℕ) : List ℕ :=
  let n := a.s.length
  if k < n then
    let r := a.s[k]?.getD []
    if k = a.i then n :: r else r
  else
    let r := (a.t[k-n]?.getD []).map (n + ·)
    if k = n then a.i :: r else r

def copy (a : Graft) (u : Table) (p : ℕ → ℕ) : Prop :=
  a.count = u.length ∧ ∀ i < u.length,
    p i < a.count ∧ (a.row (p i)).Perm ((u[i]?.getD []).map p)

instance (a : Graft) (u : Table) (p : ℕ → ℕ) : Decidable (a.copy u p) := by
  unfold copy
  infer_instance

def twin (a : Graft) (p : ℕ → ℕ) : Prop :=
  ∀ i < 6, p i < a.count ∧ (∀ j < i, p j ≠ p i) ∧
    (a.row (p i)).toFinset ∩ (range 6).image p = (typed House.tt i).image p

instance (a : Graft) (p : ℕ → ℕ) : Decidable (a.twin p) := by
  unfold twin
  infer_instance

def fill (a : Graft) (c : ℕ → Hue) : Prop :=
  ∀ k < a.count, let r := (a.row k).toFinset
    c k ∉ r.image c ∧ if r.card = 3 then (r.image c).card = 2
    else c k ≠ topHue ∧ (insert topHue (r.image c)).card = 2

instance (a : Graft) (c : ℕ → Hue) : Decidable (a.fill c) := by
  unfold fill
  infer_instance

def digit (x i : ℕ) := (x >>> (5*i)) % 32

def hue (x i : ℕ) : Hue := ⟨(x >>> (2*i)) % 4, Nat.mod_lt _ (by decide)⟩

def out (b : ℕ) := forests (decide (b=10)) b

def check (a : Graft) (b z : ℕ) : Bool :=
  if z % 256 = 255 then
    if z % 512 = 511 then decide (a.twin (digit (z / 512)))
    else decide (a.fill (hue (z / 512)))
  else
    match (out b)[z % 256]? with
    | none => false
    | some t => decide (a.copy t (digit (z / 256)))

def openSites (s : Table) := (List.range s.length).filter fun i => (typed s i).card < 3

def grow (b : ℕ) (t : Table) : List Graft :=
  (forests (decide (b=10)) (b+2-max 3 t.length)).flatMap fun s =>
    (openSites s).map fun i => ⟨s,i,t⟩

def work (b : ℕ) :=
  grow b oneTile.table ++ grow b (cycleTile 3).table ++
    (if 8 ≤ b then grow b (cycleTile 5).table else [])

def audit (b : ℕ) : List Graft → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | a::l, z::zs => a.check b z && audit b l zs

end Graft
end Chroma.Short
end

/- ShortMask -/
section
/-! Use a separate trit for every selected exit, in the order specified by p.
The bits are the assignments of the exterior sums at those exits. -/
namespace Chroma.Short
open Finset PortAtlas

def checksWord (s : Table) (p : List ℕ) (w : ℕ) : Bool :=
  PaintTest.rows (PaintTest.row (pickHue w)) 0 s &&
    p.all (fun i => bitPair w i == topHue.val)

def forms (s : Table) (p : List ℕ) (w : ℕ) : List ℕ :=
  (List.range p.length).map fun j =>
    let i := p[j]?.getD 0
    ((s[i]?.getD []).map (bitPair w)).sum % 3 + Plan.unitCode j

def mask (s : Table) (p : List ℕ) (w : ℕ) := formBits p.length (forms s p w)

def masks (s : Table) (p : List ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => mask s p w ||| masks s p ws

def checksTable (s : Table) : Bool :=
  s.all fun row => decide row.Nodup && row.all (fun j => j < s.length)

def checkStart (s : Table) (p ws : List ℕ) : Bool :=
  checksTable s &&
  PaintTest.rows (fun i row => row.length == 3 || p.contains i) 0 s &&
  ws.all (checksWord s p) &&
  (masks s p ws == (1 <<< (3^p.length)) - 1)

variable {s : Table} {p ws : List ℕ} {w z : ℕ}

theorem table_ok (h : checksTable s = true) :
    WellFormed s ∧ ∀ i : ℕ, (s[i]?.getD []).Nodup := by
  have row (i : ℕ) (hi : i < s.length) :
      (s[i]?.getD []).Nodup ∧ ∀ j ∈ s[i]?.getD [], j < s.length := by
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    simpa [List.all_eq_true] using List.all_eq_true.mp h _ (List.getElem_mem hi)
  refine ⟨fun i hi j hj => mem_range.mpr ((row i hi).2 j (List.mem_toFinset.mp hj)),?_⟩
  intro i
  by_cases hi : i < s.length
  · exact (row i hi).1
  simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem word_ok (h : checksWord s p w = true) :
    LegalOn s (pickHue w) ∧ ∀ i ∈ p, pickHue w i = topHue := by
  rw [checksWord,Bool.and_eq_true] at h
  obtain ⟨ha,hb⟩ := h
  refine ⟨fun i hi => ?_,fun i h => Fin.ext (beq_iff_eq.mp (List.all_eq_true.mp hb i h))⟩
  have hr := PaintTest.rows_sound ha i hi
  rw [Nat.zero_add] at hr
  exact PaintTest.row_sound hr

theorem mask_iff (h : checksTable s = true) (r : ℕ → ℕ) :
    (mask s p w).testBit (project r p) = true ↔
      ∀ i ∈ p, (innerSum s (pickHue w) i + r i) % 3 ≠ 0 := by
  have step (j : ℕ) (hj : j < p.length) :
      affineValue p.length (((s[p[j]?.getD 0]?.getD []).map (bitPair w)).sum % 3 +
        Plan.unitCode j) (project r p) =
      (innerSum s (pickHue w) p[j] + r p[j]) % 3 := by
    rw [List.getElem?_eq_getElem hj,Option.getD_some,Plan.valueSingle hj,
      digit3,← project_digit r p j hj,Nat.add_mod_mod]
    unfold innerSum typed
    rw [List.sum_toFinset _ ((table_ok h).2 _)]
    rfl
  rw [mask,formBits_iff (project_lt r p)]
  constructor
  · intro hm i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    rw [← step j hj]
    exact hm _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  intro hr a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  have hj' := List.mem_range.mp hj
  rw [step j hj']
  exact hr _ (List.getElem_mem hj')

theorem masks_iff :
    (masks s p ws).testBit z = true ↔ ∃ w ∈ ws, (mask s p w).testBit z = true := by
  induction ws with
  | nil => simp [masks]
  | cons w ws ih => simp [masks,Nat.testBit_or,ih]

theorem masks_sound (h : checksTable s = true) (hw : ws.all (checksWord s p) = true)
    {r : ℕ → ℕ} (hm : (masks s p ws).testBit (project r p) = true) :
    ∃ w ∈ ws, LegalOn s (pickHue w) ∧ ∀ i ∈ p, pickHue w i = topHue ∧
      (innerSum s (pickHue w) i + r i) % 3 ≠ 0 := by
  obtain ⟨w,hw',hb⟩ := masks_iff.mp hm
  obtain ⟨hl,ht⟩ := word_ok (List.all_eq_true.mp hw w hw')
  exact ⟨w,hw',hl,fun i hi => ⟨ht i hi,(mask_iff h r).mp hb i hi⟩⟩

theorem starts_of_check (h : checkStart s p ws = true) : Starts s := by
  simp only [checkStart,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨ht,hp⟩,hw⟩,hm⟩ := h
  refine ⟨(table_ok ht).1,fun r => ?_⟩
  have hb : (masks s p ws).testBit (project r p) = true := by
    rw [hm,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (project_lt r p)
  obtain ⟨w,_,hl,ho⟩ := masks_sound ht hw hb
  refine ⟨pickHue w,hl,fun i hi hd => ho i ?_⟩
  have hr := PaintTest.rows_sound hp i hi
  rw [Nat.zero_add,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hr
  exact hr.resolve_left (fun e => hd ((List.toFinset_card_of_nodup ((table_ok ht).2 i)).trans e))

end Chroma.Short
end

/- TriWord -/
section
namespace Chroma.TriWord
open Finset OS

/-- Letters in order around the main circuit. Hook marks the first vertex
of an iT triangle. Lower-case a, b and v denote the finite triangle roles. -/
inductive Letter
  | i | y | f | hook | t | a | b | v | s | r
  deriving DecidableEq, Repr

inductive Part
  | yy | five | tip | apex | bend | plain | outer
  deriving DecidableEq, Repr

def Part.letters : Part → List Letter
  | .yy => [.i,.y,.y]
  | .five => [.i,.y,.y,.i,.f]
  | .tip => [.hook,.t]
  | .apex => [.i,.a,.v]
  | .bend => [.i,.y,.b,.v]
  | .plain => [.i,.s]
  | .outer => [.i,.r]

def Part.width (p : Part) := p.letters.length

def Part.ordinary (p : Part) : Prop := p ≠ .plain ∧ p ≠ .outer
def Part.release (p : Part) : Prop := p = .five ∨ p = .tip ∨ p = .apex

def Letter.corner (letter : Letter) : Prop := letter = .hook ∨ letter = .a ∨ letter = .b

def Letter.depth : Letter → ℕ
  | .i | .hook => 0
  | .y | .a | .b | .v => 1
  | .f | .t | .s => 2
  | .r => 3

abbrev Script := List Part

def script (s : Script) := s.flatMap Part.letters
def partAt (s : Script) (k : ℕ) := s.getD k .yy
def role (s : Script) (i : ℕ) := (script s).getD i .i
def offset (s : Script) (k : ℕ) := (script (s.take k)).length

def Unlocked (s : Script) : Prop :=
  (script s).length % 2 = 0 ∨ ∃ p ∈ s, p.release

/-- First vertices of parts have colour infinity. The preceding
finite colour enters at 0 and the following infinity at width - 1. -/
def Part.rows : Part → Table
  | .yy => [[1],[0,2,3],[1,4],[1],[2]]
  | .five => [[1],[0,2,5],[1,3,6],[2,4],[3,7],[1],[2,7],[4,6,8],[7]]
  | .tip => [[1,2],[0,2],[0,1,3],[2]]
  | .apex => [[1],[0,2,3],[1,3],[1,2]]
  | .bend => [[1],[0,2,4],[1,3,5],[2,5],[1],[2,3]]
  | .plain => [[1],[0,2],[1,3,4],[2],[2]]
  | .outer => [[1],[0,2],[1,3,4],[2,4],[2,3,5],[4]]

def Part.tops : Part → List ℕ
  | .yy => [0,3,4]
  | .five => [0,3,5,6,8]
  | .tip => [0,3]
  | .apex => [0,3]
  | .bend => [0,4,5]
  | .plain => [0,3,4]
  | .outer => [0,3,5]

def Part.inner (p : Part) (i : ℕ) := typed p.rows i

def Part.room (p : Part) (i : ℕ) :=
  3 - ((p.inner i).card + (if i=0 then 1 else 0) + (if i+1=p.width then 1 else 0))

def Part.Works (p : Part) (e : ℕ → ℕ) (x : Fin 3) (c : ℕ → Hue) : Prop :=
  ∀ i < p.rows.length,
    (c i = topHue ↔ i ∈ p.tops) ∧ c i ∉ (p.inner i).image c ∧
    (if i ∈ p.tops then
      (Short.innerSum p.rows c i + (if i=0 then x.val else 0) + e i) % 3 ≠ 0
    else
      (((p.inner i).image c) ∪ (if i+1=p.width then {topHue} else ∅)).card = 2)

def Part.Step (p : Part) (e : ℕ → ℕ) (x y : Fin 3) : Prop :=
  ∃ c, p.Works e x c ∧ c (p.width-1) = y.castSucc

def Chain (s : Script) (e : ℕ → ℕ → ℕ) : Prop :=
  ∃ x : ℕ → Fin 3, ∀ i < s.length,
    (partAt s i).Step (e i) (x i) (x (roll s.length i))

end Chroma.TriWord
end

/- TriArea -/
section
namespace Chroma.TriWord
open Finset OS
variable {V : Type} [DecidableEq V]

def cells (s : Script) : Finset (ℕ × ℕ) :=
  (range s.length).biUnion fun i =>
    (range (partAt s i).rows.length).image (Prod.mk i)

def backCell (s : Script) (i : ℕ) :=
  (behind s.length i,(partAt s (behind s.length i)).width - 1)

def inside (s : Script) (f : ℕ × ℕ → V) (i j : ℕ) : Finset V :=
  ((partAt s i).inner j).image (fun k => f (i,k)) ∪
    (if j = 0 then {f (backCell s i)} else ∅) ∪
    (if j + 1 = (partAt s i).width then {f (roll s.length i,0)} else ∅)

structure Area (G : Frame V) (s : Script) (S : Finset V) (f : ℕ × ℕ → V) : Prop where
  long : 2 ≤ s.length
  sub : S ⊆ G.verts
  cover : S = (cells s).image f
  inj : Set.InjOn f (↑(cells s) : Set (ℕ × ℕ))
  adj : ∀ i < s.length, ∀ j < (partAt s i).rows.length,
    G.nb (f (i,j)) ∩ S = inside s f i j

end Chroma.TriWord
end

/- TriPlan -/
section
namespace Chroma.TriWord
open Finset OS

def Join (s : Script) (i j t : ℕ) : Prop :=
  (t = 2 ∧ j = i+1 ∧ (role s i).corner) ∨
    (t = 3 ∧ j = i+2 ∧ role s j = .f)

def OpenAt (s : Script) (i j t : ℕ) : Prop :=
  (role s i).depth + (role s j).depth + 2 ≤ t ∨ Join s i j t ∨ Join s j i t

def Rim {V : Type} (G : Frame V) (n : ℕ) (v : ℕ → V) (i : ℕ) (x : V) : Prop :=
  x ∈ G.nb (v i) ∧ ∀ j < n, x ≠ v j

structure Plan {V : Type} [DecidableEq V] (G : Frame V) (n : ℕ) (v : ℕ → V)
    (s : Script) : Prop where
  near : G.Near n v
  size : 9 ≤ n
  total : (script s).length = n
  active : Unlocked s
  corner : ∀ i < n, (role s i).corner ↔ i ∈ G.turns n v
  pent : ∀ i < n, role s i = .f → G.HasEar n v (i-2) i 3
  gap : ∀ {i j t}, G.HasEar n v i j t → OpenAt s i j t
  plain : ∀ i < n, ∀ x, Rim G n v i x →
    (role s i = .f ∨ role s i = .s) → ¬ G.HasTri x
  outer : ∀ i < n, ∀ x, Rim G n v i x → role s i = .r → G.HasTri x

def Regular (s : Script) : Prop := ∀ u ∈ s, u.ordinary

end Chroma.TriWord
end

/- WindowDef -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V]

def Contact (H : Frame V) (x y : V) : Prop :=
  (x = y ∧ (H.nb x).card = 2) ∨
    (y ∈ H.nb x ∧ (H.nb x).card = 3 ∧ (H.nb y).card = 1)

structure Pane (H : Frame V) (k : ℕ) (v w : ℕ → V) : Prop where
  mem : ∀ i < k, v i ∈ H.verts
  inj : Set.InjOn v (↑(range k) : Set ℕ)
  edge : ∀ i, i+1 < k → v (i+1) ∈ H.nb (v i)
  contact : ∀ i < k, H.Contact (v i) (w i)

def MarkWindow (H : Frame V) (k : ℕ) : Prop :=
  ∃ v w, H.Pane k v w

def RingEnd (H : Frame V) (T E : Finset V) : Prop :=
  ∃ (q : ℕ) (v w : ℕ → V), Odd q ∧ H.Circuit q v ∧ T = (range q).image v ∧
    H.Pane (q - E.card) v w

end Chroma.Frame
end

/- LongSpace -/
section
namespace Chroma.Space
structure Tag where
  root : ℕ
  height : ℕ
  deriving DecidableEq

def RangeOK (n : ℕ) (a : Tag) : Prop :=
  a.root < n ∧ 1 ≤ a.height ∧ a.height ≤ 3

def Spaced (n : ℕ) (a b : Tag) (t : ℕ) : Prop :=
  let z := a.height + b.height + t + arcGap n a.root b.root
  z % 2 = 1 ∨ n ≤ z

structure Trace (n k : ℕ) (e : ℕ → ℕ) (tags : ℕ → ℕ → Tag) : Prop where
  width : ∀ i < k, e i ≤ 1
  legal : ∀ i < k, ∀ s ≤ e i, RangeOK n (tags i s)
  twins : ∀ i < k, e i = 1 → Spaced n (tags i 0) (tags i 1) 0
  line : ∀ i < k, ∀ j < k, i < j → ∀ s ≤ e i, ∀ t ≤ e j,
    Spaced n (tags i s) (tags j t) (j-i + e i + e j)

def Around (n k : ℕ) (e : ℕ → ℕ) (tags : ℕ → ℕ → Tag) : Prop :=
  ∀ i < k, ∀ j < k, i < j → ∀ s ≤ e i, ∀ t ≤ e j,
    Spaced n (tags i s) (tags j t) (5+i-j + e i + e j)

end Chroma.Space
end
