import Conjectures.ArxivProblems.FourHomogeneous.Part05
import Conjectures.ArxivProblems.FourHomogeneous.Part10
import Conjectures.ArxivProblems.FourHomogeneous.Part12
import Conjectures.ArxivProblems.FourHomogeneous.Part23
import Conjectures.ArxivProblems.FourHomogeneous.Part30
import Conjectures.ArxivProblems.FourHomogeneous.Part31
import Conjectures.ArxivProblems.FourHomogeneous.Part32
import Conjectures.ArxivProblems.FourHomogeneous.Part33

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OpenPairReject -/
section
namespace Chroma.Short.PairTest
open Finset OS

/-- The first pattern is a square. Next are the three ways a six-cycle
can share an exterior neighbour. All the others have six vertices and
seven edges. Extra edges in the ambient graph do not affect exclusion. -/
def stamp : ℕ → Table
  | 0 => [[1,3],[0,2],[1,3],[0,2]]
  | 1 => [[1,5,6],[0,2,6],[1,3],[2,4],[3,5],[4,0],[0,1]]
  | 2 => [[1,5,6],[0,2],[1,3,6],[2,4],[3,5],[4,0],[0,2]]
  | 3 => [[1,5,6],[0,2],[1,3],[2,4,6],[3,5],[4,0],[0,3]]
  | 4 => [[1,2],[0,4],[0,5],[4,5],[1,3,5],[2,3,4]]
  | 5 => [[1],[0,3],[4,5],[1,4,5],[2,3,5],[2,3,4]]
  | 6 => [[1,4],[0,5],[4,5],[4,5],[0,2,3],[1,2,3]]
  | 7 => [[3],[3,4],[4,5],[0,1,5],[1,2,5],[2,3,4]]
  | 8 => [[2,4],[3,4],[0,5],[1,5],[0,1,5],[2,3,4]]
  | 9 => [[3],[2,4],[1,5],[0,4,5],[1,3,5],[2,3,4]]
  | _ => [[1,4],[0,4],[3,5],[2,5],[0,1,5],[2,3,4]]

private theorem shapes : ∀ k < 11, WellFormed (stamp k) ∧
    ((k = 0 ∧ (stamp k).length = 4 ∧ ∀ i < 4, roll 4 i ∈ typed (stamp k) i) ∨
     ((stamp k).length = 7 ∧ (∀ i < 6, roll 6 i ∈ typed (stamp k) i) ∧
       0 < k ∧ k < 6 ∧ 6 ∈ typed (stamp k) 0 ∧ 6 ∈ typed (stamp k) k) ∨
     ((stamp k).length = 6 ∧ (∑ i ∈ range (stamp k).length, (3 - (typed (stamp k) i).card)) ≤ 4)) := by
  unfold WellFormed
  decide +kernel

variable {V : Type} [DecidableEq V] {G : Frame V} {B T : Table}
  {f : ℕ → V} {no4 : Bool} {t : ℕ}

structure Rules (G : Frame V) (no4 : Bool) : Prop extends G.High where
  avoid : G.Avoids [early5,early6,early7,early8,early9,early10]
  square : no4 = true → ¬ G.HasCircuit 4

private theorem dense (h : G.High) (m : G.Copy T f)
    (ht : WellFormed T) (hs : T.length = 6)
    (hb : (∑ i ∈ range T.length, (3 - (typed T i).card)) ≤ 4) : False := by
  let S := (range T.length).image f
  have hn : S.card = 6 := by
    unfold S
    rw [card_image_of_injOn m.inj,card_range,hs]
  have h₀ := (h.tight S m.verts hn.ge (by omega)).trans (G.cross_le_boundary S)
  change 5 ≤ (∑ x ∈ (range T.length).image f, (3 - (G.nb x ∩ S).card)) at h₀
  rw [sum_image m.inj] at h₀
  have h₁ : (5:ℕ) ≤ 4 := by
    refine h₀.trans ((sum_le_sum ?_).trans hb)
    intro i hi
    apply Nat.sub_le_sub_left
    rw [← m.card (mem_range.mp hi) ht]
    exact card_le_card (subset_inter (m.nb i (mem_range.mp hi))
      (image_mono f (ht i (mem_range.mp hi))))
  exact absurd h₁ (by decide)

private theorem forbidden (h : Rules G no4) (m : G.Copy (stamp t) f)
    (ht : t < 11) (hz : t = 0 → no4 = true) : False := by
  have e (i) (hi : i < (stamp t).length) (j) (hj : j ∈ typed (stamp t) i) : f j ∈ G.nb (f i) :=
    m.nb i hi (mem_image_of_mem f hj)
  obtain ⟨hw,h₀|h₁|h₂⟩ := shapes t ht
  · obtain ⟨h0,hs,he⟩ := h₀
    refine h.square (hz h0) ⟨f,by decide,?_,fun i hi => e i (hs.symm ▸ hi) _ (he i hi)⟩
    exact hs ▸ m.inj
  · obtain ⟨hs,he,hp,hq,ha,hb⟩ := h₁
    have c : G.Circuit 6 f := by
      refine ⟨by decide,?_,fun i hi => e i (by omega) _ (he i hi)⟩
      exact m.inj.mono (show ↑(range 6) ⊆ (↑(range (stamp t).length) : Set ℕ)
        from range_mono (by omega))
    refine h.six_no_share h.avoid c (by decide : 0 < 6) hq hp.ne ?_
      (e 0 (by omega) _ ha) (e t (by omega) _ hb)
    intro hx
    obtain ⟨i,hi,ee⟩ := mem_image.mp hx
    have hh := mem_range.mp hi
    have := m.inj (mem_range.mpr (by omega : i < (stamp t).length))
      (mem_range.mpr (by omega : 6 < (stamp t).length)) ee
    omega
  exact dense h.toHigh m hw h₂.1 h₂.2

def place (z i : ℕ) := (z >>> (5*i)) % 32

def fits (B T : Table) (p : ℕ → ℕ) : Prop :=
  ∀ i < T.length, p i < B.length ∧ (∀ j < i, p j ≠ p i) ∧
    ∀ j ∈ T.getD i [], min (p i) (p j) ∈ B.getD (max (p i) (p j)) []

instance (B T : Table) (p : ℕ → ℕ) : Decidable (fits B T p) := by
  unfold fits
  infer_instance

def reject (no4 : Bool) (B : Table) (z : ℕ) : Bool :=
  let k := z % 16
  decide (k < 11 ∧ (k = 0 → no4 = true) ∧ fits B (stamp k) (place (z / 16)))

private theorem liftFits (m : G.Copy B f) {p : ℕ → ℕ} (hp : fits B T p) (hw : WellFormed T) :
    G.Copy T (f ∘ p) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact m.verts (mem_image_of_mem f (mem_range.mpr (hp i (mem_range.mp hi)).1))
  · intro i hi j hj he
    replace hi := mem_range.mp hi
    replace hj := mem_range.mp hj
    have ee := m.inj (mem_range.mpr (hp i hi).1) (mem_range.mpr (hp j hj).1) he
    rcases lt_trichotomy i j with a|a|a
    · exact ((hp j hj).2.1 i a ee).elim
    · exact a
    exact ((hp i hi).2.1 j a ee.symm).elim
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hj' := mem_range.mp (hw i hi hj)
  have hk : min (p i) (p j) ∈ typed B (max (p i) (p j)) := by
    apply List.mem_toFinset.mpr
    exact (hp i hi).2.2 j (List.mem_toFinset.mp hj)
  have he := m.nb _ (max_lt (hp i hi).1 (hp j hj').1) (mem_image_of_mem f hk)
  rcases le_total (p i) (p j) with a|a
  · rw [max_eq_right a,min_eq_left a] at he
    exact G.symm he
  rw [max_eq_left a,min_eq_right a] at he
  exact he

theorem reject_sound (h : Rules G no4) (m : G.Copy B f) {z : ℕ}
    (hz : reject no4 B z) : False := by
  unfold reject at hz
  obtain ⟨ht,h0,hf⟩ := of_decide_eq_true hz
  exact forbidden h (liftFits m hf (shapes _ ht).1) ht h0

end Chroma.Short.PairTest
end

/- EarlyFold -/
section
namespace Chroma.Short.Early
open Forest

def foldSheet : Sheet := ⟨2,3,[0,1,1,2,2],
  [([1],0x7e2d1f8),
   ([1,2],0x7e3f1f8),
   ([1,3],0x363f1f8),
   ([2],0x363f1f8),
   ([2,3],0x7e2d1f8),
   ([3],0x7e3f1f8)]⟩

theorem foldSheet_1 : Front early1 6 [5,7,8] foldSheet :=
  front_of_check (ws := [248915,248999,248971,248903,248995,248935]) (by decide +kernel)

theorem check_foldSheet_2 : Checked false foldSheet w7_2 :=
  checked (data := [
    [1958953,1958185],[840817,840049],[840787,840019],[807763,1255265],
    [810067,1256801],[455703,454935],[840825,1958324,840057],[840796,840028],
    [562012,1779548],[564316,1781084],[513037,1630556],[2545908,2544372],
    [807793,3068436],[810097,3069972],[2553908,2552372,910449],[1294804,1771457],
    [1295572,1772993],[780481,778945,652393],[1256769,1771881],[1849108,3384129],
    [1850644,3386433]]) (by decide +kernel)

theorem check_foldSheet_3 : Checked false foldSheet w7_3 :=
  checked (data := [
    [3606825,3606633],[2316833,2316449,1295665],[3409351,2016481],[3409735,2017057],
    [3623209,3623017],[1816083,1815699],[512308,2611508,512116],[807388,2008284],
    [807772,2008860],[3623181,3361308,3360924],[3383836,3383452,1287708],[315892,3867796],
    [316276,3868180],[1295665,2562164],[2611508,2586737],[840532,1886081],
    [1191124,941249],[3029204,3045569],[1191700,941825],[3029780,3046145],
    [3349780,3349588]]) (by decide +kernel)

theorem check_foldSheet_4 : Checked false foldSheet w7_4 :=
  checked (data := [
    [1298701,1295437],[512305,509041],[2564563,2558419],[2564947,2558803],
    [1629703,1629319],[1635847,1635463],[1823284,1820212,1822900],[987604,984532],
    [987988,984916],[708124,1105453],[717340,1111597],[2334964,467449],
    [2335540,467833],[3202324,3202132],[3208468,3208276],[987988,984916],
    [3202132,984532],[3208276,987604],[3202324,984916],[3208468,987988],
    [3208468,3208276]]) (by decide +kernel)

theorem check_foldSheet_5 : Checked false foldSheet w7_5 :=
  checked (data := [
    [988237,988189],[3458161,2031895],[3458257,2031943],[251713,251665],
    [253249,253201],[472135,472087],[3458164,2031901],[3458260,2031949],
    [251716,251668],[253252,253204],[472141,472093],[3199444,3199441],
    [251668,251665],[253204,253201],[1110388,1110385],[251716,251713],
    [253252,253249],[1110484,1110481],[253252,253204],[1308996,1308945],
    [521796,521745]]) (by decide +kernel)

theorem check_foldSheet_6 : Checked false foldSheet w7_6 :=
  checked (data := [
    [3085641],[3458161,2031895],[3458257,2031943],[2091393,2091297],
    [3922305,3922209],[1257799,1257751],[3458164,2031901],[3458260,2031949],
    [2091396,2091300],[3922308,3922212],[1257805,1257757],[3724692],
    [2091300,2091297],[3922212,3922209],[324724,324721],[2091396,2091393],
    [3922308,3922305],[324820,324817],[1037716,3402377],[1302852,1302801],
    [517188,517137]]) (by decide +kernel)

theorem check_foldSheet_7 : Checked false foldSheet w7_7 :=
  checked (data := [
    [988189,3416157],[3182963,3523633],[894403,1991379],[3167059,2058819],
    [2956551,2058819],[988183,1274179],[3182972,3523636],[894412,1991388],
    [3167068,2058828],[2956557,2058828],[988189,1274188],[1370836,1370833],
    [3199828,3199825],[1493108,1502740],[3199348,3199345],[1493972,1493825],
    [253252,253249],[2355844,2355841,1243716],[124836,187217],[3199828,3199825],
    [1570836,2356740,2356737]]) (by decide +kernel)

theorem check_foldSheet_14 : Checked false foldSheet w7_14 :=
  checked (data := [
    [1017101,1016909],[1017137,1016945],[967889,967877],[968465,968453],
    [510225,510033],[1017101,1016909],[1017137,1016945],[967889,967877],
    [968465,968453],[510225,510033],[2041125],[1893829],
    [1894213],[510213,510021],[1893841],[1894225],
    [510225,510033],[1893969],[510033,510021],[510225,510213]]) (by decide +kernel)

theorem fold_checked {W : Table} (hw : W ∈ Chroma.Short.forests false 7) (hl : W.length = 11) :
    Checked false foldSheet W := by
  have hm : W ∈ (forests false 7).filter (fun w => w.length == 11) :=
    List.mem_filter.mpr ⟨hw,beq_iff_eq.mpr hl⟩
  change W ∈ [w7_2,w7_3,w7_4,w7_5,w7_6,w7_7,w7_14] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_foldSheet_2
  · exact check_foldSheet_3
  · exact check_foldSheet_4
  · exact check_foldSheet_5
  · exact check_foldSheet_6
  · exact check_foldSheet_7
  · exact check_foldSheet_14

end Chroma.Short.Early

namespace Chroma.Frame
open Finset Short

theorem Level.early1_block {V : Type} [DecidableEq V] {G : Frame V} (h : G.Level)
    {S : Finset V} (hs : S ⊆ G.verts) (hr : (G.restrict S).Has early1)
    (hn : G.verts.card = 20) {W : Table} (hw : W ∈ Chroma.Short.forests false 7)
    (hm : (G.restrict (G.verts \ S)).Has W) : False := by
  have he := Early.order_eq hs hr hm
  change G.verts.card = W.length + 9 at he
  exact Early.foldSheet_1.reject (Early.fold_checked hw (by omega)) h (by simp) hs hr hm

end Chroma.Frame
end

/- ITubeFour -/
section
namespace Chroma.Short
open Mix Mix.Tile

def tube0Book : Book := ⟨16,10,
  14608322189092325713774513932848282989972817373679177371234445330643506385805757760111543968424874754545799563953524367368836285590236472282661410450279933131570695096655665681903161401810452615869612754302961012885105355289421354669864166154665075492425092977291423750096744207794338276⟩

theorem tube0_ready : Ready tube0 (![0,1,2,3] : Fin 4 → ℕ) := by decide +kernel
theorem tube0_good : tube0Book.good tube0 (![0,1,2,3] : Fin 4 → ℕ) = true := by
  decide +kernel
theorem tube0_direct : tube0Book.direct (0 : Fin 4) 1 = true := by decide +kernel

theorem tube0_rows : tube0Book.Rows (groups 4) :=
  Book.of_batch (zs := [806750723,1008471299,246600380712454,2305,447348738308,2305,176197746558725,134146,2305,135143551687855110,134146,2305,2561])
    (by decide +kernel)

theorem tube0_strong : Strong tube0 :=
  Book.strong tube0_ready tube0_good (by decide) tube0_direct (by decide) tube0_rows

def tube1Book : Book := ⟨15,10,
  18886848210003242326215820736893657128473714379344170634471314991026708283987602679606365303410020473005354558418461395045774649367608068036663932877695272006509228438290484371890657209244983134179712201715845232560221943599106742044762169728617927910593209701582781924⟩

theorem tube1_ready : Ready tube1 (![0,1,2,3] : Fin 4 → ℕ) := by decide +kernel
theorem tube1_good : tube1Book.good tube1 (![0,1,2,3] : Fin 4 → ℕ) = true := by
  decide +kernel
theorem tube1_direct : tube1Book.direct (0 : Fin 4) 1 = true := by decide +kernel

theorem tube1_rows : tube1Book.Rows (groups 4) :=
  Book.of_batch (zs := [269879812,18207913092974854,941231107,2049,108262622692772614,2817,117181861218094598,3585,2049,240786868229,2050,2049,2817])
    (by decide +kernel)

theorem tube1_strong : Strong tube1 :=
  Book.strong tube1_ready tube1_good (by decide) tube1_direct (by decide) tube1_rows

def tube6Book : Book := ⟨15,9,
  8364352353109822805936494977417352170230688210252789190413608262691095951503880709297408431752559456200048293429837054019733074964601585723124391894459415614370295558067143921989008392572313536249262007303203833057482996393916018095287865018725456650367715550838167524⟩

theorem tube6_ready : Ready tube6 (![0,1,2,3] : Fin 4 → ℕ) := by decide +kernel
theorem tube6_good : tube6Book.good tube6 (![0,1,2,3] : Fin 4 → ℕ) = true := by
  decide +kernel
theorem tube6_direct : tube6Book.direct (0 : Fin 4) 1 = true := by decide +kernel

theorem tube6_rows : tube6Book.Rows (groups 4) :=
  Book.of_batch (zs := [739510531,50764698179986917383,99097025043891206,1793,941231107,1313026,108104292750329606,1025,1025,246324966066181,2049,1025,2049])
    (by decide +kernel)

theorem tube6_strong : Strong tube6 :=
  Book.strong tube6_ready tube6_good (by decide) tube6_direct (by decide) tube6_rows

def tube7Book : Book := ⟨21,9,
  8982511205689847963675423998824157662628434414652588974097426902660133189774033501054477501615523948642073915745127110504697890196461703863636571745230748558630329559940699187646906230371557879677842858659844813834360750783570458857850226572974857352658293663071069521147842044020094186944246046256080491907276564242704028898408495571960759922050637105092223099800054103316452⟩

theorem tube7_ready : Ready tube7 (![0,1,2,3] : Fin 4 → ℕ) := by decide +kernel
theorem tube7_good : tube7Book.good tube7 (![0,1,2,3] : Fin 4 → ℕ) = true := by
  decide +kernel
theorem tube7_direct : tube7Book.direct (0 : Fin 4) 1 = true := by decide +kernel

theorem tube7_rows : tube7Book.Rows (groups 4) :=
  Book.of_batch (zs := [739510531,941231107,1142951684,1281,1344672259,527106,211451105512197,133890,2305,158467114796293,1281,1281,1281])
    (by decide +kernel)

theorem tube7_strong : Strong tube7 :=
  Book.strong tube7_ready tube7_good (by decide) tube7_direct (by decide) tube7_rows

end Chroma.Short
end

/- IPass -/
section
namespace Chroma.Mix
open Finset

/-- A table admits all borders of a given kind. Its port order is
internal to the certificate, independent of the embedding into a frame. -/
def Pass (s : Table) (k : Kind) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ b : Fin n → ℕ, Ready s b ∧
    ∃ cs, checkTable s b (fun _ => k) cs = true

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {s : Table}

theorem Pass.fill_M (p : Pass s .M) (m : (G.restrict S).Has s)
    (hs : S ⊆ G.verts) (hc : G.Cubic) (ho : ∀ x ∈ G.verts \ S, (G.nb x ∩ S).card ≤ 1)
    (hf : (G.restrict (G.verts \ S)).Filled) : G.Filled := by
  obtain ⟨n,hn,b,r,cs,h⟩ := p
  obtain ⟨f,m⟩ := m
  obtain ⟨y,cut⟩ := r.portCut m hs hc ho
  exact cut.fill_M (r.covers m ⟨hn,.inl rfl⟩ h) hf

theorem Pass.fill_A (p : Pass s .A) (m : (G.restrict S).Has s)
    (hs : S ⊆ G.verts) (hc : G.Cubic) (ho : ∀ x ∈ G.verts \ S, (G.nb x ∩ S).card ≤ 1)
    (hf : (G.restrict (G.verts \ S)).Paint) : G.Filled := by
  obtain ⟨n,hn,b,r,cs,h⟩ := p
  obtain ⟨f,m⟩ := m
  obtain ⟨y,cut⟩ := r.portCut m hs hc ho
  exact cut.fill_A (r.covers m ⟨hn,.inr fun _ _ => rfl⟩ h) hc hf

end Chroma.Mix
end

/- IHex -/
section
namespace Chroma.Short
open Mix

theorem hexY_M : Pass hexY .M :=
  ⟨5,by decide,![1,3,5,6,8],by decide +kernel,
    [35601,34610,18723,36369,35089,36402,36113,19235],by decide +kernel⟩

theorem hexR46_M : Pass hexR46 .M :=
  ⟨5,by decide,![2,5,7,8,10],by decide +kernel,
    [529222,528966,537486,2634125,2917262,2750664,3015751],by decide +kernel⟩

theorem hexR47_M : Pass hexR47 .M :=
  ⟨5,by decide,![2,5,6,8,10],by decide +kernel,
    [295494,295750,573899],by decide +kernel⟩

theorem hexR58_M : Pass hexR58 .M :=
  ⟨5,by decide,![2,4,6,7,10],by decide +kernel,
    [394310,2952334,735373,1444041,595086,2819142,403527,2626375,2626119],by decide +kernel⟩

theorem hexP2478_M : Pass hexP2478 .M :=
  ⟨4,by decide,![5,6,10,13],by decide +kernel,
    [25559321,25624857],by decide +kernel⟩

theorem hexP2748_M : Pass hexP2748 .M :=
  ⟨4,by decide,![5,6,10,13],by decide +kernel,
    [38666525,38142233],by decide +kernel⟩

theorem hexT00_M : Pass hexT00 .M :=
  ⟨4,by decide,![12,13,14,15],by decide +kernel,
    [12411240,11362664],by decide +kernel⟩

theorem hexT01_M : Pass hexT01 .M :=
  ⟨4,by decide,![12,13,14,15],by decide +kernel,
    [11362664,10314600],by decide +kernel⟩

theorem hexT10_M : Pass hexT10 .M :=
  ⟨4,by decide,![12,13,14,15],by decide +kernel,
    [12411240,6018004],by decide +kernel⟩

theorem hexT11_M : Pass hexT11 .M :=
  ⟨4,by decide,![12,13,14,15],by decide +kernel,
    [12411240,6018004],by decide +kernel⟩

theorem hexExtra_M : ∀ s ∈ hexExtra, Pass s .M := by
  simp only [hexExtra,List.forall_mem_cons]
  exact ⟨hexY_M,hexR46_M,hexR47_M,hexR58_M,hexP2478_M,
    hexP2748_M,hexT00_M,hexT01_M,hexT10_M,hexT11_M,by simp⟩

end Chroma.Short
end

/- DistinctFill -/
section
namespace Chroma.Mix
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {s : Table}

/-- A matching cut gives two different deficient exterior vertices at
the specified indices, so we can require different colours there. -/
theorem Distinct.fill (p : Distinct s) (m : (G.restrict S).Has s) (hs : S ⊆ G.verts)
    (hc : G.Cubic) (hp : (G.restrict (G.verts \ S)).Paired)
    (ho : ∀ x ∈ G.verts \ S, (G.nb x ∩ S).card ≤ 1) : G.Filled := by
  obtain ⟨n,b,r,i,j,hne,h⟩ := p
  obtain ⟨f,m⟩ := m
  obtain ⟨y,cut⟩ := r.portCut m hs hc ho
  have hd (k) : ((G.restrict (G.verts \ S)).nb (y k)).card < 3 := by
    rw [cut.swap.port_card]
    decide
  obtain ⟨d,hv,hdiff⟩ := hp.2 _ (cut.swap.shore.left i) (hd i)
    _ (cut.swap.shore.left j) (hd j) (cut.injB.ne hne)
  obtain ⟨w,hw⟩ := Frame.exists_realizes hv.1 (fun x hx hn => by
    have h3 := cut.swap.full_else hc _ hx hn
    rw [Frame.Local,ite_eq_left h3]
    exact hv.2 _ hx h3) cut.swap.port_card
  have hw' : (w i).1 ≠ (w j).1 := by rwa [← hw.hue,← hw.hue]
  obtain ⟨q,hq,hf⟩ := h _ _ m w hw.good hw'
  exact cut.filled_iff.mpr ⟨q,w,hq,⟨d,hw⟩,hf.symm⟩

end Chroma.Mix
end

/- ShortGateEnds -/
section
namespace Chroma.Short
open Finset OS

/-- Exterior endpoints of the wires of label y. -/
def gateEnds (W : Table) (p : List ℕ) (y : ℕ) : Finset ℕ :=
  (gateSet p y).image (fun k => (slots W).getD k 0)

namespace Wiring
variable {R W : Table} {p ys : List ℕ} {y a b : ℕ} {A : List (ℕ × ℕ)}

theorem mem_ends (hw : Wiring R W p) :
    a ∈ gateEnds W p y ↔ (a,y) ∈ (slots W).zip p := by
  rw [gateEnds,mem_image,gate_zip hw.len]
  exact ⟨fun ⟨k,hk,e⟩ => ⟨k,(mem_gateSet.mp hk).1,e,(mem_gateSet.mp hk).2⟩,
    fun ⟨k,hk,e,hy⟩ => ⟨k,mem_gateSet.mpr ⟨hk,hy⟩,e⟩⟩

theorem ends_count (hw : Wiring R W p) (y : ℕ) :
    (gateEnds W p y).card = (slots R).count y := by
  rw [gateEnds,card_image_of_injOn (hw.gate_inj _),gateSet_card,hw.perm.count_eq]

theorem double (hw : Wiring R W p) (h : (slots R).count y = 2) :
    ∃ a b, a < b ∧ (a,y) ∈ (slots W).zip p ∧ (b,y) ∈ (slots W).zip p := by
  obtain ⟨a,b,hne,he⟩ := card_eq_two.mp ((hw.ends_count y).trans h)
  have ha := hw.mem_ends.mp (show a ∈ gateEnds W p y by rw [he]; simp)
  have hb := hw.mem_ends.mp (show b ∈ gateEnds W p y by rw [he]; simp)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨a,b,hlt,ha,hb⟩
  exact ⟨b,a,hgt,hb,ha⟩

theorem ends_pair (hw : Wiring R W p) (h : (slots R).count y = 2) (hab : a ≠ b)
    (ha : (a,y) ∈ (slots W).zip p) (hb : (b,y) ∈ (slots W).zip p) :
    gateEnds W p y = {a,b} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset (hw.mem_ends.mpr ha)
    (singleton_subset_iff.mpr (hw.mem_ends.mpr hb)))
  rw [hw.ends_count,h,card_pair hab]

/-- A chosen family of exits accounts for a subfamily of wire positions.
Repeated labels on the exterior still contribute once per wire. -/
theorem weight_le (hw : Wiring R W p) (I : Finset ℕ) (wt : ℕ → ℕ) :
    (∑ y ∈ I, ∑ a ∈ gateEnds W p y, wt a) ≤ ((slots W).map wt).sum := by
  have hd : (↑I : Set ℕ).PairwiseDisjoint (gateSet p) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij ((mem_gateSet.mp hi).2.symm.trans (mem_gateSet.mp hj).2)
  have hsub : I.biUnion (gateSet p) ⊆ range (slots W).length := by
    intro k hk
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hk
    exact mem_range.mpr (hw.len ▸ (mem_gateSet.mp hi).1)
  calc
    _ = ∑ k ∈ I.biUnion (gateSet p), wt ((slots W).getD k 0) := by
      rw [sum_biUnion hd]
      exact sum_congr rfl fun i _ => sum_image (hw.gate_inj i)
    _ ≤ ∑ k ∈ range (slots W).length, wt ((slots W).getD k 0) :=
      sum_le_sum_of_subset hsub
    _ = _ := by
      rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
      exact congrArg List.sum ((List.map_map (g := wt)
        (f := fun k => (slots W).getD k 0)).symm.trans
          (congrArg (List.map wt) (gate_list (slots W))))

theorem known_weight (hw : Wiring R W p) (wt : ℕ → ℕ)
    (ynod : ys.Nodup) (ytwo : ∀ y ∈ ys, (slots R).count y = 2)
    (known : List.Forall₂ (fun y ab => ab.1 < ab.2 ∧
      (ab.1,y) ∈ (slots W).zip p ∧ (ab.2,y) ∈ (slots W).zip p) ys A) :
    (∑ y ∈ ys.toFinset, ∑ a ∈ gateEnds W p y, wt a) =
      (A.map (fun ab => wt ab.1 + wt ab.2)).sum := by
  rw [List.sum_toFinset _ ynod]
  clear ynod
  induction known with
  | nil => rfl
  | @cons y ab l t h _ ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      hw.ends_pair (ytwo y List.mem_cons_self) h.1.ne h.2.1 h.2.2,sum_pair h.1.ne,
      ih (fun i hi => ytwo i (List.mem_cons_of_mem _ hi))]

private theorem count_weight (a : ℕ) (l : List ℕ) :
    (l.map (fun i => if i = a then 1 else 0)).sum = l.count a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq,ih,Nat.add_comm]

private theorem count_ends (a : ℕ) (A : List (ℕ × ℕ)) :
    (A.map (fun ab => (if ab.1 = a then 1 else 0) + if ab.2 = a then 1 else 0)).sum =
      (A.flatMap (fun ab => [ab.1,ab.2])).count a := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.count_append,
      List.count_cons,List.count_nil,beq_iff_eq,Nat.zero_add,ih]
    omega

theorem free_end (hw : Wiring R W p) (ynod : ys.Nodup)
    (ytwo : ∀ y ∈ ys, (slots R).count y = 2)
    (known : List.Forall₂ (fun y ab => ab.1 < ab.2 ∧
      (ab.1,y) ∈ (slots W).zip p ∧ (ab.2,y) ∈ (slots W).zip p) ys A)
    (hy : y ∉ ys) (ha : (a,y) ∈ (slots W).zip p) :
    a ∈ (slots W).diff (A.flatMap (fun ab => [ab.1,ab.2])) := by
  have hs := hw.weight_le (insert y ys.toFinset) (fun i => if i = a then 1 else 0)
  rw [sum_insert (by simpa using hy),hw.known_weight _ ynod ytwo known,
    count_ends,count_weight] at hs
  have hu := single_le_sum (f := fun i => if i = a then 1 else 0)
    (fun _ _ => Nat.zero_le _) (hw.mem_ends.mpr ha)
  rw [ite_eq_left rfl] at hu
  rw [← List.count_pos_iff,List.count_diff]
  omega

end Wiring
end Chroma.Short
end

/- ShortGateHeavy -/
section
namespace Chroma.Short.Wiring
open Finset OS

variable {R W : Table} {p : List ℕ}

private theorem total_two (l : List ℕ) (wt : ℕ → ℕ) (wle : ∀ a, wt a ≤ 2) :
    (l.map wt).sum + (l.map (fun a => 2 - wt a)).sum = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have := wle a
    omega

private theorem double_total (hw : Wiring R W p) (D : List ℕ) (wt : ℕ → ℕ)
    (Dnod : D.Nodup) (Dtwo : ∀ i ∈ D, (slots R).count i = 2)
    (wle : ∀ i, wt i ≤ 2) :
    (∑ y ∈ D.toFinset, ∑ a ∈ gateEnds W p y, wt a) +
    (∑ y ∈ D.toFinset, ∑ a ∈ gateEnds W p y, (2 - wt a)) = D.length * 4 := by
  rw [← sum_add_distrib,← List.toFinset_card_of_nodup Dnod]
  refine sum_const_nat fun y hy => ?_
  rw [← sum_add_distrib,sum_const_nat (m := 2) (fun a _ => Nat.add_sub_of_le (wle a)),
    hw.ends_count,Dtwo y (List.mem_toFinset.mp hy)]

/-- Among double exits still unassigned, one must see two endpoints of
total weight above two. The complement weight charges each unused wire
separately, even when its exterior vertex has several wires. -/
theorem heavy_pair_basic (hw : Wiring R W p) (D ys : List ℕ) (A : List (ℕ × ℕ)) (wt : ℕ → ℕ)
    (Dnod : D.Nodup) (Dtwo : ∀ i ∈ D, (slots R).count i = 2)
    (ynod : ys.Nodup) (ysub : ys ⊆ D)
    (known : List.Forall₂ (fun y ab => ab.1 < ab.2 ∧
      (ab.1,y) ∈ (slots W).zip p ∧ (ab.2,y) ∈ (slots W).zip p) ys A)
    (wle : ∀ i, wt i ≤ 2)
    (excess : 2 * ((slots W).length - D.length - A.length) +
      (A.map (fun ab => wt ab.1 + wt ab.2)).sum < ((slots W).map wt).sum) :
    ∃ y a b, y ∈ D ∧ y ∉ ys ∧ a < b ∧
      (a,y) ∈ (slots W).zip p ∧ (b,y) ∈ (slots W).zip p ∧ 2 < wt a + wt b := by
  by_contra hn
  have sub : ys.toFinset ⊆ D.toFinset := fun _ hy =>
    List.mem_toFinset.mpr (ysub (List.mem_toFinset.mp hy))
  have bound : (∑ y ∈ D.toFinset \ ys.toFinset, ∑ a ∈ gateEnds W p y, wt a) ≤
      (D.length - A.length) * 2 := by
    rw [← known.length_eq,← List.toFinset_card_of_nodup ynod,
      ← List.toFinset_card_of_nodup Dnod,← card_sdiff_of_subset sub]
    refine le_trans (b := ∑ _y ∈ D.toFinset \ ys.toFinset, 2) (sum_le_sum ?_)
      (sum_const_nat (fun _ _ => rfl)).le
    intro y hy
    obtain ⟨hd,hu⟩ := mem_sdiff.mp hy
    have hmem := List.mem_toFinset.mp hd
    have hne : y ∉ ys := fun h => hu (List.mem_toFinset.mpr h)
    have hc := Dtwo y hmem
    obtain ⟨a,b,hab,ha,hb⟩ := hw.double hc
    rw [hw.ends_pair hc hab.ne ha hb,sum_pair hab.ne]
    exact le_of_not_gt fun h => hn ⟨y,a,b,hmem,hne,hab,ha,hb,h⟩
  have count := card_le_card sub
  rw [List.toFinset_card_of_nodup ynod,List.toFinset_card_of_nodup Dnod,known.length_eq] at count
  have parts := sum_sdiff (f := fun y => ∑ a ∈ gateEnds W p y, wt a) sub
  rw [hw.known_weight wt ynod (fun i hi => Dtwo i (ysub hi)) known] at parts
  have full := total_two (slots W) wt wle
  have both := hw.double_total D wt Dnod Dtwo wle
  have small := hw.weight_le D.toFinset (fun a => 2 - wt a)
  omega

theorem heavy_pair (hw : Wiring R W p) (D ys : List ℕ) (A : List (ℕ × ℕ)) (wt : ℕ → ℕ)
    (Dnod : D.Nodup) (Dtwo : ∀ i ∈ D, (slots R).count i = 2)
    (ynod : ys.Nodup) (ysub : ys ⊆ D)
    (known : List.Forall₂ (fun y ab => ab.1 < ab.2 ∧
      (ab.1,y) ∈ (slots W).zip p ∧ (ab.2,y) ∈ (slots W).zip p) ys A)
    (wle : ∀ i, wt i ≤ 2)
    (excess : 2 * ((slots W).length - D.length - A.length) +
      (A.map (fun ab => wt ab.1 + wt ab.2)).sum < ((slots W).map wt).sum) :
    ∃ y a b, y ∈ D ∧ y ∉ ys ∧ a < b ∧
      (a,y) ∈ (slots W).zip p ∧ (b,y) ∈ (slots W).zip p ∧ 2 < wt a + wt b ∧
      a ∈ (slots W).diff (A.flatMap (fun ab => [ab.1,ab.2])) ∧
      b ∈ (slots W).diff (A.flatMap (fun ab => [ab.1,ab.2])) := by
  obtain ⟨y,a,b,hy,hn,hab,ha,hb,hwt⟩ :=
    hw.heavy_pair_basic D ys A wt Dnod Dtwo ynod ysub known wle excess
  have yt : ∀ i ∈ ys, (slots R).count i = 2 := fun i hi => Dtwo i (ysub hi)
  exact ⟨y,a,b,hy,hn,hab,ha,hb,hwt,
    hw.free_end ynod yt known hn ha,hw.free_end ynod yt known hn hb⟩

end Chroma.Short.Wiring
end

/- HexTurns -/
section
/-! Coordinates and symmetries of an induced six-cycle with distinct spokes. -/
namespace Chroma.Frame
open Finset OS Hex
variable {V : Type} [DecidableEq V] {G : Frame V} {v y : ℕ → V}

namespace Hexagon

variable (b : G.Hexagon v y)
include b

theorem inward {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    y j ∈ G.nb (v i) ↔ i = j := by
  constructor
  · intro he
    exact b.inj (mem_range.mpr hi) (mem_range.mpr hj)
      (b.unique i hi _ he (b.fresh j hj)).symm
  · rintro rfl
    exact b.outer _ hi

theorem separate {i j : ℕ} (hi : i < 6) (hj : j < 6) : v i ≠ y j :=
  fun e => b.fresh j hj (mem_image.mpr ⟨i,mem_range.mpr hi,e⟩)

theorem reverse_mem {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    v j ∈ G.nb (y i) ↔ i = j :=
  G.mem_swap.trans ((b.inward hj hi).trans eq_comm)

theorem symm (r : ℕ → ℕ) (hr : ∀ i < 6, r i < 6)
    (hi : ∀ i < 6, ∀ j < 6, r i = r j → i = j)
    (he : ∀ i < 6, ∀ j < 6,
      (r j = roll 6 (r i) ∨ r i = roll 6 (r j)) ↔ (j = roll 6 i ∨ i = roll 6 j)) :
    G.Hexagon (v ∘ r) (y ∘ r) := by
  have hm : Set.InjOn r (↑(range 6) : Set ℕ) :=
    fun i ei j ej => hi i (mem_range.mp ei) j (mem_range.mp ej)
  have hs : (range 6).image r = range 6 := by
    apply eq_of_subset_of_card_le
    · intro i h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (hr j (mem_range.mp hj))
    rw [card_image_of_injOn hm]
  have hv : (range 6).image (v ∘ r) = (range 6).image v := by rw [← image_image,hs]
  have hc (i) (ei : i < 6) (j) (ej : j < 6) :
      (v ∘ r) j ∈ G.nb ((v ∘ r) i) ↔ j = roll 6 i ∨ i = roll 6 j :=
    (b.clean _ (hr _ ei) _ (hr _ ej)).trans (he _ ei _ ej)
  have ht : Set.MapsTo r (↑(range 6) : Set ℕ) (↑(range 6) : Set ℕ) :=
    fun i ei => mem_range.mpr (hr i (mem_range.mp ei))
  refine ⟨⟨b.cycle.size,b.cycle.inj.comp hm ht,fun i ei =>
    (hc i ei _ (roll_lt b.cycle.pos i)).mpr (.inl rfl)⟩,hc,
    fun i ei => b.outer _ (hr _ ei),?_,?_,b.inj.comp hm ht⟩
  · rw [hv]
    exact fun i ei => b.fresh _ (hr _ ei)
  rw [hv]
  exact fun i ei => b.unique _ (hr _ ei)

theorem rot (k : ℕ) (hk : k < 6) : G.Hexagon (turn k v) (turn k y) := by
  refine b.symm (fun i => (i+k) % 6) (fun _ _ => Nat.mod_lt _ (by decide))
    (fun _ _ _ _ _ => by omega) ?_
  have hh (i) (ei : i < 6) (j) (ej : j < 6) :
      (j+k) % 6 = roll 6 ((i+k) % 6) ↔ j = roll 6 i := by
    have hk' : ∀ a < 6, ∀ k < 6, roll 6 ((a+k) % 6) = (roll 6 a + k) % 6 := by decide +kernel
    rw [hk' i ei k hk]
    have := roll_lt b.cycle.pos i
    omega
  exact fun i ei j ej => or_congr (hh i ei j ej) (hh j ej i ei)

theorem flip : G.Hexagon (v ∘ fun i => (6-i) % 6) (y ∘ fun i => (6-i) % 6) :=
  b.symm _ (fun _ _ => Nat.mod_lt _ (by decide)) (by decide +kernel) (by decide +kernel)

end Hexagon
end Chroma.Frame
end

/- HexPlot -/
section
/-! Projecting labelled configurations onto new cycles. -/
namespace Chroma.Frame
open Finset Short OS
variable {V : Type} [DecidableEq V] {G : Frame V} {v y f : ℕ → V}
  {n : ℕ} {x z : V}

namespace Hex

def posAt (l : List ℕ) (i : ℕ) : ℕ := l[i]?.getD 0

def Fits (n : ℕ) (l : List ℕ) : Prop :=
  (∀ i < l.length, posAt l i < n) ∧
  (∀ i < l.length, ∀ j < l.length, posAt l i = posAt l j → i = j)

omit [DecidableEq V] in
theorem pull_inj {l : List ℕ} (hi : Set.InjOn f (↑(range n) : Set ℕ)) (h : Fits n l) :
    Set.InjOn (f ∘ posAt l) (↑(range l.length) : Set ℕ) := by
  intro i ei j ej he
  have ha := mem_range.mp ei
  have hb := mem_range.mp ej
  exact h.2 _ ha _ hb (hi (mem_range.mpr (h.1 _ ha)) (mem_range.mpr (h.1 _ hb)) he)

theorem pull_out {l : List ℕ} (hi : Set.InjOn f (↑(range n) : Set ℕ)) (h : Fits n l)
    {r : ℕ} (hr : r < n) (ho : ∀ i < l.length, posAt l i ≠ r) :
    f r ∉ (range l.length).image (f ∘ posAt l) := by
  intro he
  obtain ⟨i,ei,he⟩ := mem_image.mp he
  exact ho _ (mem_range.mp ei)
    (hi (mem_range.mpr (h.1 _ (mem_range.mp ei))) (mem_range.mpr hr) he)

omit [DecidableEq V] in
theorem circle_six (hi : Set.InjOn f (↑(range 6) : Set ℕ))
    (a : f 1 ∈ G.nb (f 0)) (b : f 2 ∈ G.nb (f 1)) (c : f 3 ∈ G.nb (f 2))
    (d : f 4 ∈ G.nb (f 3)) (e : f 5 ∈ G.nb (f 4)) (g : f 0 ∈ G.nb (f 5)) :
    G.Circuit 6 f := by
  refine ⟨by decide,hi,?_⟩
  intro i h
  interval_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  exact g

theorem square {a b c d : V} (e₁ : b ∈ G.nb a) (e₂ : c ∈ G.nb b)
    (e₃ : d ∈ G.nb c) (e₄ : a ∈ G.nb d) (ac : a ≠ c) (bd : b ≠ d) : G.HasCircuit 4 := by
  let p : ℕ → V := fun i => [a,b,c,d][i]?.getD a
  have hp : (range 4).image p = {a,b,c,d} := by
    rw [show range 4 = {0,1,2,3} by decide,image_insert,image_insert,image_insert,image_singleton]
    rfl
  have hi : Set.InjOn p (↑(range 4) : Set ℕ) := by
    apply card_image_iff.mp
    rw [hp,card_insert_of_notMem (by simp [G.ne e₁,ac,(G.ne e₄).symm]),
      card_insert_of_notMem (by simp [G.ne e₂,bd]),card_pair (G.ne e₃),card_range]
  refine ⟨p,by decide,hi,?_⟩
  intro i hi
  interval_cases i
  · exact e₁
  · exact e₂
  · exact e₃
  exact e₄

def spokeAt (v y : ℕ → V) (i : ℕ) : V := if i < 6 then v i else y (i-6)

end Hex

open Hex
namespace Hexagon
variable (b : G.Hexagon v y)
include b

theorem deck_inj : Set.InjOn (spokeAt v y) (↑(range 12) : Set ℕ) := by
  intro i hi j hj he
  have := mem_range.mp hi
  have := mem_range.mp hj
  unfold spokeAt at he
  split at he <;> split at he
  · exact b.cycle.inj (mem_range.mpr (by assumption)) (mem_range.mpr (by assumption)) he
  · exact (b.separate (by omega) (by omega) he).elim
  · exact (b.separate (by omega) (by omega) he.symm).elim
  · have he' := b.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) he
    omega

theorem deck_mem {i : ℕ} (hi : i < 12) : spokeAt v y i ∈ G.verts := by
  unfold spokeAt
  split
  · exact G.src (b.outer _ (by assumption))
  exact G.sub (b.outer _ (by omega))

theorem no_next (h4 : ¬ G.HasCircuit 4) {i j : ℕ} (hi : i < 6) (hj : j < 6)
    (he : v j ∈ G.nb (v i)) : y j ∉ G.nb (y i) :=
  fun e => h4 (square he (b.outer j hj) (G.symm e) (G.symm (b.outer i hi))
    (b.separate hi hj) (b.separate hj hi))

theorem lift_six (l : List ℕ) (hl : l.length = 6) (hf : Fits 12 l)
    (a : spokeAt v y (posAt l 1) ∈ G.nb (spokeAt v y (posAt l 0)))
    (c : spokeAt v y (posAt l 2) ∈ G.nb (spokeAt v y (posAt l 1)))
    (d : spokeAt v y (posAt l 3) ∈ G.nb (spokeAt v y (posAt l 2)))
    (e : spokeAt v y (posAt l 4) ∈ G.nb (spokeAt v y (posAt l 3)))
    (g : spokeAt v y (posAt l 5) ∈ G.nb (spokeAt v y (posAt l 4)))
    (k : spokeAt v y (posAt l 0) ∈ G.nb (spokeAt v y (posAt l 5))) :
    G.Circuit 6 (spokeAt v y ∘ posAt l) :=
  circle_six (hl ▸ pull_inj b.deck_inj hf) a c d e g k

end Hexagon
end Chroma.Frame
end

/- HexProjection -/
section
/-! The same coordinates handle arbitrary selections of the six spokes.
An induced drawing needs both directions on the selected exterior vertices.
For a tight shore we need only the forward direction. -/
namespace Chroma.Frame
open Finset Short OS
variable {V : Type} [DecidableEq V] {G : Frame V} {v y : ℕ → V}

namespace Hex

def joinedBy (e : List (ℕ × ℕ)) (i j : ℕ) : Prop := (i,j) ∈ e ∨ (j,i) ∈ e

def near (e : List (ℕ × ℕ)) (i j : ℕ) : Prop :=
  if i < 6 then
    if j < 6 then j = roll 6 i ∨ i = roll 6 j else i = j-6
  else
    if j < 6 then i-6 = j else joinedBy e (i-6) (j-6)

instance decNear (e : List (ℕ × ℕ)) (i j : ℕ) : Decidable (near e i j) := by
  unfold near joinedBy
  split <;> split <;> infer_instance

structure Pattern (s : Table) (l : List ℕ) (e : List (ℕ × ℕ)) : Prop where
  form : WellFormed s
  len : l.length = s.length
  fit : Fits 12 l
  edge : ∀ i < s.length, ∀ j < s.length,
    near e (posAt l i) (posAt l j) ↔ j ∈ typed s i

def selection (v y : ℕ → V) (l : List ℕ) := spokeAt v y ∘ posAt l

def vertsOf (f : ℕ → V) (s : Table) := (range s.length).image f

def normal := [0,1,2,3,4,5,6,7,9,10]
def yForm := [0,1,2,3,4,5,6,8,10]
def tubesForm := [0,3,1,2,5,4,6,9]

theorem normal_pattern : Pattern start6 normal [] := by
  constructor
  · unfold WellFormed; decide
  · rfl
  · unfold Fits; decide +kernel
  · decide +kernel

theorem y_pattern : Pattern hexY yForm [(0,2),(2,4)] := by
  constructor
  · unfold WellFormed; decide
  · rfl
  · unfold Fits; decide +kernel
  · decide +kernel

theorem tubes_pattern : Pattern hexTubes tubesForm [(0,3)] := by
  constructor
  · unfold WellFormed; decide
  · rfl
  · unfold Fits; decide +kernel
  · decide +kernel

end Hex

open Hex
namespace Hexagon
variable {s : Table} {l : List ℕ} {e : List (ℕ × ℕ)} (b : G.Hexagon v y)
include b

theorem known {i j : ℕ} (hi : i < 12) (hj : j < 12)
    (he : ∀ a b, joinedBy e a b → y b ∈ G.nb (y a))
    (h : near e i j) : spokeAt v y j ∈ G.nb (spokeAt v y i) := by
  unfold near at h
  unfold spokeAt
  split at h <;> rename_i ei <;> split at h <;> rename_i ej <;>
    simp only [ei,ej,ite_true,ite_false]
  · exact (b.clean i ei j ej).mpr h
  · exact (b.inward ei (by omega)).mpr h
  · exact (b.reverse_mem (by omega) ej).mpr h
  exact he _ _ h

theorem reflected {i j : ℕ} (hi : i < 12) (hj : j < 12)
    (he : 6 ≤ i → 6 ≤ j → y (j-6) ∈ G.nb (y (i-6)) → joinedBy e (i-6) (j-6))
    (h : spokeAt v y j ∈ G.nb (spokeAt v y i)) : near e i j := by
  unfold near
  unfold spokeAt at h
  split <;> rename_i ei <;> split <;> rename_i ej <;>
    simp only [ei,ej,ite_true,ite_false] at h
  · exact (b.clean i ei j ej).mp h
  · exact (b.inward ei (by omega)).mp h
  · exact (b.reverse_mem (by omega) ej).mp h
  exact he (by omega) (by omega) h

theorem copy_pattern (p : Pattern s l e)
    (he : ∀ a b, joinedBy e a b → y b ∈ G.nb (y a)) :
    G.Copy s (selection v y l) := by
  have hr (i) (hi : i < s.length) := p.fit.1 i (p.len.symm ▸ hi)
  refine ⟨?_,p.len ▸ pull_inj b.deck_inj p.fit,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact b.deck_mem (hr i (mem_range.mp hi))
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hj' := mem_range.mp (p.form i hi hj)
  exact b.known (hr _ hi) (hr _ hj') he ((p.edge i hi j hj').mpr hj)

theorem site_pattern (p : Pattern s l e)
    (he : ∀ a b, joinedBy e a b → y b ∈ G.nb (y a))
    (exactly : ∀ a ∈ l, ∀ b ∈ l, 6 ≤ a → 6 ≤ b →
      y (b-6) ∈ G.nb (y (a-6)) → joinedBy e (a-6) (b-6)) :
    Site G (vertsOf (selection v y l) s) s (selection v y l) := by
  have cp := b.copy_pattern p he
  have hr (i) (hi : i < s.length) := p.fit.1 i (p.len.symm ▸ hi)
  have hm (i) (hi : i < s.length) : posAt l i ∈ l := by
    have hh : i < l.length := p.len.symm ▸ hi
    simp [posAt,hh]
  refine ⟨cp.verts,⟨G.restrict_verts cp.verts,cp.inj,?_⟩,p.form⟩
  intro i hi
  rw [vertsOf,G.restrict_nb (mem_image_of_mem _ (mem_range.mpr hi))]
  apply Subset.antisymm _ (subset_inter (cp.nb i hi) (image_mono _ (p.form i hi)))
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz'
  have hj' := mem_range.mp hj
  exact mem_image_of_mem _ ((p.edge _ hi _ hj').mp
    (b.reflected (hr _ hi) (hr _ hj') (exactly _ (hm _ hi) _ (hm _ hj')) hz))

end Hexagon
end Chroma.Frame
end

/- HexSpokes -/
section
/-! With squares excluded, the only branching among the six exterior
vertices would force Y, or a repeated neighbour on a different six-cycle. -/
namespace Chroma.Frame
open Finset Short OS Hex
variable {V : Type} [DecidableEq V] {G : Frame V} {v y : ℕ → V}

structure SixStage (G : Frame V) : Prop extends G.High where
  early : G.Avoids [early5,early6,early7,early8,early9,early10]
  no4 : ¬ G.HasCircuit 4
  noY : ¬ G.Appears hexY

namespace Hexagon
variable (b : G.Hexagon v y)
include b

theorem y_site (h : G.High) (e : y 2 ∈ G.nb (y 0)) (e' : y 4 ∈ G.nb (y 2)) :
    Site G (vertsOf (selection v y yForm) hexY) hexY (selection v y yForm) := by
  have cp := b.copy_pattern y_pattern (by
    intro a c he
    simp only [joinedBy,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
    rcases he with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact e
    · exact e'
    · exact G.symm e
    exact G.symm e')
  apply site_of_tight h cp y_pattern.form
  all_goals decide +kernel

theorem tubes_site (e : y 3 ∈ G.nb (y 0)) :
    Site G (vertsOf (selection v y tubesForm) hexTubes) hexTubes (selection v y tubesForm) := by
  apply b.site_pattern tubes_pattern
  · intro a c he
    simp only [joinedBy,List.mem_singleton,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    exact G.symm e
  intro a ha c hc ea ec he
  have hl : ∀ i ∈ tubesForm, 6 ≤ i → i = 6 ∨ i = 9 := by decide
  rcases hl a ha ea with rfl|rfl <;> rcases hl c hc ec with rfl|rfl
  · exact (G.loop _ he).elim
  · unfold joinedBy; decide
  · unfold joinedBy; decide
  exact (G.loop _ he).elim

theorem no_mix (h : SixStage G) (e : y 3 ∈ G.nb (y 0)) : y 2 ∉ G.nb (y 0) := by
  intro he
  have hf : Fits 12 [0,1,2,3,9,6] := by unfold Fits; decide +kernel
  have c := b.lift_six [0,1,2,3,9,6] rfl hf (b.cycle.edge 0 (by decide))
    (b.cycle.edge 1 (by decide)) (b.cycle.edge 2 (by decide))
    (b.outer 3 (by decide)) (G.symm e) (G.symm (b.outer 0 (by decide)))
  have hx := pull_out b.deck_inj hf (r := 8) (by decide) (by decide)
  exact h.six_no_share h.early c (i := 2) (j := 5) (by decide) (by decide) (by decide)
    hx (b.outer 2 (by decide)) he

theorem no_fan (h : SixStage G) (e : y 2 ∈ G.nb (y 0)) : y 4 ∉ G.nb (y 0) :=
  fun he => h.noY ((b.rot 4 (by decide)).y_site h.toHigh (G.symm he) e).appears

theorem only_zero (h : SixStage G) {j : ℕ} (hj : j < 6)
    (he : y j ∈ G.nb (y 0)) : j = 2 ∨ j = 3 ∨ j = 4 := by
  interval_cases j
  · exact (G.loop _ he).elim
  · exact (b.no_next h.no4 (by decide) (by decide) (b.cycle.edge 0 (by decide)) he).elim
  · decide
  · decide
  · decide
  exact (b.no_next h.no4 (by decide) (by decide)
    (G.symm (b.cycle.edge 5 (by decide))) he).elim

theorem match_zero (h : SixStage G) {i j : ℕ} (hi : i < 6) (hj : j < 6)
    (e : y i ∈ G.nb (y 0)) (e' : y j ∈ G.nb (y 0)) : i = j := by
  rcases b.only_zero h hi e with rfl|rfl|rfl <;>
    rcases b.only_zero h hj e' with rfl|rfl|rfl
  · rfl
  · exact (b.no_mix h e' e).elim
  · exact (b.no_fan h e e').elim
  · exact (b.no_mix h e e').elim
  · rfl
  · exact (b.flip.no_mix h e e').elim
  · exact (b.no_fan h e' e).elim
  · exact (b.flip.no_mix h e' e).elim
  rfl

theorem matching (h : SixStage G) {i j k : ℕ} (hi : i < 6) (hj : j < 6) (hk : k < 6)
    (e : y j ∈ G.nb (y i)) (e' : y k ∈ G.nb (y i)) : j = k := by
  have hr (a) (ha : a < 6) : turn i y ((a+6-i) % 6) = y a := by
    unfold turn
    congr 1
    omega
  have hh : turn i y 0 = y i := by simp [turn,Nat.mod_eq_of_lt hi]
  have he := (b.rot i hi).match_zero h (i := (j+6-i) % 6) (j := (k+6-i) % 6)
    (by omega) (by omega) (by rwa [hr _ hj,hh]) (by rwa [hr _ hk,hh])
  omega

end Hexagon
end Chroma.Frame
end

/- TubeCuts -/
section
/-! Three consecutive exterior edges are impossible. Their endpoints,
together with the two ends and six internal vertices of the paths,
would form a shore of at most twelve vertices with too few exits. -/
namespace Chroma.Frame.ThreeTubes
open Finset Short Hex

variable {V : Type} [DecidableEq V] {G : Frame V} {w : ℕ → V}
  {S T : Finset V} {x y z t : V}

private def Tip (G : Frame V) (S : Finset V) (x : V) : Prop :=
  x ∉ S ∧ ∃ p ∈ S, p ∈ G.nb x

private theorem decrease (hx : Tip G S x) (ht : T ⊆ G.verts) (hs : S ⊆ T)
    (ex : x ∉ T) (hy : y ∈ T) (oy : y ∉ S) (e : y ∈ G.nb x) :
    G.cross (insert x T) + 1 ≤ G.cross T := by
  obtain ⟨p,hp,ep⟩ := hx.2
  have hf : 1 < (G.nb x ∩ T).card :=
    one_lt_card_iff.mpr ⟨y,p,mem_inter.mpr ⟨e,hy⟩,mem_inter.mpr ⟨ep,hs hp⟩,
      fun he => oy (he.symm ▸ hp)⟩
  have := G.cross_insert_balance ht (G.src e) ex
  have := G.bound x
  omega

private theorem chain (h : G.High) (hs : S ⊆ G.verts) (hn : S.card = 8)
    (hd : G.cross S = 6) (hx : Tip G S x) (hy : Tip G S y)
    (hz : Tip G S z) (ht : Tip G S t) (xy : y ∈ G.nb x)
    (xz : x ∈ G.nb z) (yt : y ∈ G.nb t) (yz : z ≠ y) (xt : t ≠ x) :
    False := by
  let A := insert x S
  let B := insert y A
  let C := insert z B
  have sx : A ⊆ G.verts := insert_subset (G.src xy) hs
  have sy : B ⊆ G.verts := insert_subset (G.sub xy) sx
  have sz : C ⊆ G.verts := insert_subset (G.src xz) sy
  have ny : y ∉ A := fun e => (mem_insert.mp e).elim (G.ne xy).symm hy.1
  have nz : z ∉ B := fun e => (mem_insert.mp e).elim yz
    (fun a => (mem_insert.mp a).elim (G.ne xz) hz.1)
  have na : A.card = 9 := by rw [show A = insert x S from rfl,card_insert_of_notMem hx.1,hn]
  have nb : B.card = 10 := by rw [show B = insert y A from rfl,card_insert_of_notMem ny,na]
  have nc : C.card = 11 := by rw [show C = insert z B from rfl,card_insert_of_notMem nz,nb]
  have sa : S ⊆ A := subset_insert _ _
  have sb : S ⊆ B := sa.trans (subset_insert _ _)
  have sc : S ⊆ C := sb.trans (subset_insert _ _)
  have xb : x ∈ B := mem_insert_of_mem (mem_insert_self _ _)
  have yb : y ∈ B := mem_insert_self _ _
  have da : G.cross A ≤ 7 := by
    obtain ⟨p,hp,ep⟩ := hx.2
    have hf : 0 < (G.nb x ∩ S).card := card_pos.mpr ⟨p,mem_inter.mpr ⟨ep,hp⟩⟩
    have := G.cross_insert_balance hs (G.src xy) hx.1
    have := G.bound x
    unfold A
    omega
  have db : G.cross B ≤ 6 := by
    have hd' := decrease hy sx sa ny (mem_insert_self _ _) hx.1 (G.symm xy)
    unfold B
    omega
  have dc : G.cross C ≤ 5 := by
    have hd' := decrease hz sy sb nz xb hx.1 xz
    unfold C
    omega
  have zt : t ≠ z := by
    rintro rfl
    obtain ⟨p,hp,ep⟩ := ht.2
    have hf : {x,y,p} ⊆ G.nb t ∩ B :=
      insert_subset (mem_inter.mpr ⟨xz,xb⟩) (insert_subset (mem_inter.mpr ⟨yt,yb⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨ep,sb hp⟩)))
    have hv := card_le_card hf
    rw [card_insert_of_notMem (by simp [G.ne xy,show x ≠ p from fun e => hx.1 (e.symm ▸ hp)]),
      card_pair (show y ≠ p from fun e => hy.1 (e.symm ▸ hp))] at hv
    have := narrow h sy (by omega) (by omega) (k := 2) (by omega) (G.src yt) nz
    omega
  have nt : t ∉ C := fun e => (mem_insert.mp e).elim zt (fun a =>
    (mem_insert.mp a).elim (G.ne yt) (fun b => (mem_insert.mp b).elim xt ht.1))
  have dt := decrease ht sz sc nt (mem_insert_of_mem yb) hy.1 yt
  have := card_insert_of_notMem nt
  have := h.tight _ (insert_subset (G.src yt) sz) (by omega) (by omega)
  omega

private theorem core (u : G.ThreeTubes w) :
    Site G ((range 8).image w) hexTubes w := by
  obtain ⟨hs,hm⟩ := induced_of_adj (s := hexTubes) (f := w) (G := G)
    tubes_pattern.form (fun i hi => u.mem i (by change i < 8 at hi; omega))
    (fun i hi j hj => u.inj (mem_range.mpr (by change i < 8 at hi; omega))
      (mem_range.mpr (by change j < 8 at hj; omega))) u.inner
  exact ⟨hs,hm,tubes_pattern.form⟩

private theorem tip (u : G.ThreeTubes w) {i : ℕ} (hi : 8 ≤ i ∧ i < 14) :
    Tip G ((range 8).image w) (w i) := by
  constructor
  · intro he
    obtain ⟨j,hj,hij⟩ := mem_image.mp he
    have := mem_range.mp hj
    have := u.inj (mem_range.mpr (by omega : j < 14)) (mem_range.mpr hi.2) hij
    omega
  exact ⟨w (i-6),mem_image_of_mem w (mem_range.mpr (by omega)),
    G.symm ((u.spoke _ (by omega) i hi.1 hi.2).mpr (by omega))⟩

def Chain (k : Code) (i j p q : ℕ) : Prop :=
  (8 ≤ i ∧ i < 14) ∧ (8 ≤ j ∧ j < 14) ∧ (8 ≤ p ∧ p < 14) ∧ (8 ≤ q ∧ q < 14) ∧
  k.edge i j ∧ k.edge p i ∧ k.edge q j ∧ p ≠ j ∧ q ≠ i

theorem no_chain (u : G.ThreeTubes w) (h : G.High) {k : Code} (r : Reads G w k)
    {i j p q : ℕ} (c : Chain k i j p q) : False := by
  obtain ⟨hi,hj,hp,hq,e,f,g,n,m⟩ := c
  have a := core u
  have d : G.cross ((range 8).image w) = 6 := (a.cut h.cubic).trans (by decide +kernel)
  exact chain h a.sub a.size d (tip u hi) (tip u hj) (tip u hp) (tip u hq)
    ((r i hi.2 j hj.2).mpr e) ((r p hp.2 i hi.2).mpr f) ((r q hq.2 j hj.2).mpr g)
    (fun eq => n (u.inj (mem_range.mpr hp.2) (mem_range.mpr hj.2) eq))
    (fun eq => m (u.inj (mem_range.mpr hq.2) (mem_range.mpr hi.2) eq))

end Chroma.Frame.ThreeTubes
end

/- HexStart -/
section
/-! The ordinary start selects the spokes at positions 0,1,3,4.
In its absence, each cycle has a diametrically opposite pair of
adjacent exterior vertices. -/
namespace Chroma.Frame
open Finset Short OS Hex
variable {V : Type} [DecidableEq V] {G : Frame V} {v y : ℕ → V}

def FourFree (G : Frame V) (y : ℕ → V) : Prop :=
  y 3 ∉ G.nb (y 0) ∧ y 4 ∉ G.nb (y 0) ∧ y 3 ∉ G.nb (y 1) ∧ y 4 ∉ G.nb (y 1)

def OrdinarySix (G : Frame V) : Prop :=
  ∃ v y, G.Hexagon v y ∧ G.FourFree y

namespace Hexagon
variable (b : G.Hexagon v y)
include b

theorem free_pair (h4 : ¬ G.HasCircuit 4) (p : G.FourFree y)
    {i j : ℕ} (hi : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4)
    (hj : j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4) : y j ∉ G.nb (y i) := by
  have h01 : y 1 ∉ G.nb (y 0) := b.no_next h4 (by decide) (by decide) (b.cycle.edge 0 (by decide))
  have h34 : y 4 ∉ G.nb (y 3) := b.no_next h4 (by decide) (by decide) (b.cycle.edge 3 (by decide))
  obtain ⟨h03,h04,h13,h14⟩ := p
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    first | exact G.loop _ | assumption | rwa [G.mem_swap]

theorem normal_site (h4 : ¬ G.HasCircuit 4) (p : G.FourFree y) :
    Site G (vertsOf (selection v y normal) start6) start6 (selection v y normal) := by
  apply b.site_pattern normal_pattern (by simp [joinedBy])
  have hs : ∀ a ∈ normal, 6 ≤ a → a-6 = 0 ∨ a-6 = 1 ∨ a-6 = 3 ∨ a-6 = 4 := by
    decide +kernel
  intro a ha c hc ea ec he
  exact (b.free_pair h4 p (hs a ha ea) (hs c hc ec) he).elim

theorem forced (hn : ¬ G.OrdinarySix) :
    y 3 ∈ G.nb (y 0) ∨ y 4 ∈ G.nb (y 0) ∨ y 3 ∈ G.nb (y 1) ∨ y 4 ∈ G.nb (y 1) := by
  by_contra! he
  exact hn ⟨_,_,b,he⟩

theorem other_edge (hn : ¬ G.OrdinarySix) :
    y 4 ∈ G.nb (y 1) ∨ y 5 ∈ G.nb (y 1) ∨ y 4 ∈ G.nb (y 2) ∨ y 5 ∈ G.nb (y 2) :=
  (b.rot 1 (by decide)).forced hn

theorem diagonal (h : SixStage G) (hn : ¬ G.OrdinarySix) :
    y 3 ∈ G.nb (y 0) ∨ y 4 ∈ G.nb (y 1) ∨ y 5 ∈ G.nb (y 2) := by
  by_contra! hd
  obtain ⟨h03,h14,h25⟩ := hd
  have e0 : y 4 ∈ G.nb (y 0) ∨ y 3 ∈ G.nb (y 1) := by
    rcases (b.forced hn).resolve_left h03 with e|e|e
    · exact .inl e
    · exact .inr e
    exact (h14 e).elim
  have e1 : y 5 ∈ G.nb (y 1) ∨ y 4 ∈ G.nb (y 2) := by
    rcases (b.other_edge hn).resolve_left h14 with e|e|e
    · exact .inl e
    · exact .inr e
    exact (h25 e).elim
  have e2 : y 0 ∈ G.nb (y 2) ∨ y 5 ∈ G.nb (y 3) := by
    rcases ((b.rot 2 (by decide)).forced hn).resolve_left h25 with e|e|e
    · exact .inl e
    · exact .inr e
    exact (h03 (G.symm e)).elim
  rcases e0 with a|a
  · rcases e1 with c|c
    · rcases e2 with d|d
      · exact (by decide : (4 : ℕ) ≠ 2)
          (b.matching h (by decide) (by decide) (by decide) a (G.symm d))
      exact (by decide : (1 : ℕ) ≠ 3)
        (b.matching h (by decide) (by decide) (by decide) (G.symm c) (G.symm d))
    exact (by decide : (0 : ℕ) ≠ 2)
      (b.matching h (by decide) (by decide) (by decide) (G.symm a) (G.symm c))
  rcases e1 with c|c
  · exact (by decide : (3 : ℕ) ≠ 5)
      (b.matching h (by decide) (by decide) (by decide) a c)
  rcases e2 with d|d
  · exact (by decide : (4 : ℕ) ≠ 0)
      (b.matching h (by decide) (by decide) (by decide) c d)
  exact (by decide : (1 : ℕ) ≠ 5)
    (b.matching h (by decide) (by decide) (by decide) (G.symm a) d)

theorem diagonal_at_zero (h : SixStage G) (hn : ¬ G.OrdinarySix) :
    ∃ k < 3, turn k y 3 ∈ G.nb (turn k y 0) := by
  rcases b.diagonal h hn with e|e|e
  · exact ⟨0,by decide,e⟩
  · exact ⟨1,by decide,e⟩
  exact ⟨2,by decide,e⟩

end Hexagon

theorem OrdinarySix.appears (h : G.OrdinarySix) (h4 : ¬ G.HasCircuit 4) :
    G.Appears start6 := by
  obtain ⟨_,_,b,p⟩ := h
  exact (b.normal_site h4 p).appears

theorem SixStage.tubes (h : SixStage G) (hn : ¬ G.OrdinarySix) (c : G.Circuit 6 v) :
    ∃ k < 3, ∃ y, G.Hexagon (turn k v) y ∧ y 3 ∈ G.nb (y 0) ∧
      Site G (vertsOf (selection (turn k v) y tubesForm) hexTubes) hexTubes
        (selection (turn k v) y tubesForm) := by
  obtain ⟨_,b⟩ := h.hexagon h.early c
  obtain ⟨k,hk,e⟩ := b.diagonal_at_zero h hn
  have r := b.rot k (by omega)
  exact ⟨k,hk,_,r,e,r.tubes_site e⟩

end Chroma.Frame
end

/- HexRims -/
section
/-! The unique exterior neighbour at each port of a minimum-degree-two
induced subgraph, initially allowing the same neighbour at different ports. -/
namespace Chroma.Frame.Hex
open Finset Short OS
variable {V : Type} [DecidableEq V] {G : Frame V} {f g : ℕ → V} {S : Finset V}
  {s : Table} {i j : ℕ} {x : V}

def Port (s : Table) (i : ℕ) : Prop := i < s.length ∧ (typed s i).card = 2

instance decPort (s : Table) (i : ℕ) : Decidable (Port s i) := by
  unfold Port
  infer_instance

structure Rim (G : Frame V) (S : Finset V) (s : Table) (f g : ℕ → V) : Prop
    extends Site G S s f where
  min : ∀ i < s.length, 2 ≤ (typed s i).card
  edge : ∀ i, Port s i → g i ∈ G.nb (f i)
  out : ∀ i, Port s i → g i ∉ S
  unique : ∀ i, Port s i → ∀ x ∈ G.nb (f i), x ∉ S → x = g i

structure CleanRim (G : Frame V) (S : Finset V) (s : Table) (f g : ℕ → V) : Prop
    extends Rim G S s f g where
  inj : ∀ i, Port s i → ∀ j, Port s j → g i = g j → i = j

theorem Site.rim (m : Site G S s f) (hc : G.Cubic)
    (hd : ∀ i < s.length, 2 ≤ (typed s i).card) : ∃ g, Rim G S s f g := by
  have ht (i : ℕ) : ∃ x, Port s i → x ∈ G.nb (f i) ∧ x ∉ S ∧
      ∀ y ∈ G.nb (f i), y ∉ S → y = x := by
    by_cases hi : Port s i
    · obtain ⟨x,hx⟩ := m.ext hc hi.1 hi.2
      exact ⟨x,fun _ => hx⟩
    exact ⟨f 0,fun e => (hi e).elim⟩
  choose g hg using ht
  exact ⟨g,m,hd,fun i hi => (hg i hi).1,fun i hi => (hg i hi).2.1,
    fun i hi => (hg i hi).2.2⟩

theorem Site.ne (m : Site G S s f) (hi : i < s.length) (hj : j < s.length)
    (hne : i ≠ j) : f i ≠ f j :=
  fun he => hne (m.model.inj (mem_range.mpr hi) (mem_range.mpr hj) he)

theorem Site.edge (m : Site G S s f) (hi : i < s.length) (he : j ∈ typed s i) :
    f j ∈ G.nb (f i) :=
  (m.model.ambient_adj m.form hi (mem_range.mp (m.form _ hi he))).mpr he

theorem Rim.is_port (m : Rim G S s f g) (hi : i < s.length)
    (hx : x ∈ G.nb (f i)) (ho : x ∉ S) : Port s i := by
  have hs := m.model.on_shore hi
  have he : G.nb (f i) ∩ S = (typed s i).image f := by
    rw [← G.restrict_nb hs,m.model.nb _ hi]
  have hc := card_sdiff_add_card_inter (G.nb (f i)) S
  rw [he,m.model.copy.card hi m.form] at hc
  have := G.bound (f i)
  have := m.min i hi
  have := card_pos.mpr (show (G.nb (f i) \ S).Nonempty from ⟨x,mem_sdiff.mpr ⟨hx,ho⟩⟩)
  exact ⟨hi,by omega⟩

theorem Rim.outer_ne (m : Rim G S s f g) (hi : Port s i) (hj : j < s.length) :
    g i ≠ f j := fun he => m.out _ hi (he.symm ▸ m.model.on_shore hj)

theorem Rim.no_outer_pair (m : Rim G S s f g) (h4 : ¬ G.HasCircuit 4)
    (hi : Port s i) (hj : Port s j) (he : j ∈ typed s i) : g j ∉ G.nb (g i) :=
  fun e => h4 (square (m.toSite.edge hi.1 he) (m.edge _ hj) (G.symm e) (G.symm (m.edge _ hi))
    (m.outer_ne hj hi.1).symm (m.outer_ne hi hj.1).symm)

theorem CleanRim.inward (m : CleanRim G S s f g) (hi : Port s i) (hj : j < s.length) :
    f j ∈ G.nb (g i) ↔ i = j := by
  constructor
  · intro he
    have h := m.is_port hj (G.symm he) (m.out _ hi)
    exact m.inj i hi j h (m.unique _ h _ (G.symm he) (m.out _ hi))
  · rintro rfl
    exact G.symm (m.edge _ hi)

theorem CleanRim.inlet (m : CleanRim G S s f g) (hi : Port s i) :
    G.nb (g i) ∩ S = {f i} := by
  ext x
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨he,hx⟩
    have hm := mem_inter.mpr ⟨m.sub hx,hx⟩
    rw [← show (G.restrict S).verts = G.verts ∩ S from rfl,m.model.verts] at hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact congrArg f ((m.inward hi (mem_range.mp hj)).mp he).symm
  · rintro rfl
    exact ⟨G.symm (m.edge _ hi),m.model.on_shore hi.1⟩

theorem CleanRim.single (m : CleanRim G S s f g) (hi : Port s i) :
    Site G (insert (g i) S) (attach s [i]) (nextVertex s f (g i)) :=
  m.toSite.single hi.1 (G.sub (m.edge _ hi)) (m.out _ hi) (m.inlet hi)

structure WalkSix (s : Table) (l : List ℕ) : Prop where
  len : l.length = 6
  fit : Fits s.length l
  adj : ∀ i < 6, posAt l (roll 6 i) ∈ typed s (posAt l i)

theorem Site.six (m : Site G S s f) {l : List ℕ} (w : WalkSix s l) :
    G.Circuit 6 (f ∘ posAt l) := by
  refine ⟨by decide,w.len ▸ pull_inj m.model.inj w.fit,?_⟩
  exact fun i hi => m.edge (w.fit.1 i (w.len.symm ▸ hi)) (w.adj i hi)

theorem Site.on_six (m : Site G S s f) {l : List ℕ} (w : WalkSix s l) :
    (range 6).image (f ∘ posAt l) ⊆ S := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact m.model.on_shore (w.fit.1 i (w.len.symm ▸ mem_range.mp hi))

end Chroma.Frame.Hex
end

/- TubeProof -/
section
/-! Three kinds of evidence for each choice of exterior edges.
A short chain gives a forbidden cut, a six-cycle may have a repeated
exterior neighbour, or the displayed order gives an induced shore. -/
namespace Chroma.Frame.ThreeTubes
open Finset Short Hex OS

variable {V : Type} [DecidableEq V] {G : Frame V} {w : ℕ → V} {k : Code}

inductive Witness where
  | cut (i j p q : ℕ)
  | cycle (t : ℕ) (l : List ℕ)
  | shore (s : Table) (l : List ℕ)

def Witness.Valid (k : Code) : Witness → Prop
  | .cut i j p q => Chain k i j p q
  | .cycle t l =>
    l.length = 6 ∧ Fits 14 l ∧ t < 14 ∧ (∀ i < l.length, posAt l i ≠ t) ∧
    k.edge (posAt l 0) t ∧ k.edge (posAt l 3) t ∧
    ∀ i < 6, k.edge (posAt l i) (posAt l (roll 6 i))
  | .shore s l =>
    s ∈ tubeList ∧ l.length = s.length ∧ Fits 14 l ∧
    ∀ i < s.length, ∀ j < s.length, k.edge (posAt l i) (posAt l j) ↔ j ∈ typed s i

instance (k : Code) (d : Witness) : Decidable (d.Valid k) := by
  cases d <;> unfold Witness.Valid
  · unfold Chain
    infer_instance
  all_goals unfold Fits; infer_instance

private theorem forms : ∀ s ∈ tubeList, WellFormed s := by
  unfold WellFormed
  decide +kernel

theorem Witness.sound (u : G.ThreeTubes w) (h : SixStage G) (r : Reads G w k)
    {d : Witness} (hd : d.Valid k) : ∃ s ∈ tubeList, G.Appears s := by
  cases d with
  | cut i j p q => exact (no_chain u h.toHigh r hd).elim
  | cycle t l =>
    obtain ⟨hl,hf,ht,hx,h₀,h₃,he⟩ := hd
    have hr (i) (hi : i < 6) := hf.1 i (hl.symm ▸ hi)
    have c : G.Circuit 6 (w ∘ posAt l) :=
      ⟨by decide,hl ▸ pull_inj u.inj hf,fun i hi =>
        (r _ (hr _ hi) _ (hr _ (roll_lt (by decide) i))).mpr (he i hi)⟩
    exact (h.six_no_share h.early c (i := 0) (j := 3) (by decide) (by decide)
      (by decide) (hl ▸ pull_out u.inj hf ht hx)
      ((r _ (hr 0 (by decide)) _ ht).mpr h₀) ((r _ (hr 3 (by decide)) _ ht).mpr h₃)).elim
  | shore s l =>
    obtain ⟨hs,hl,hf,he⟩ := hd
    have hr (i) (hi : i < s.length) := hf.1 i (hl.symm ▸ hi)
    obtain ⟨ha,hb⟩ := induced_of_adj (G := G) (f := w ∘ posAt l) (forms s hs)
      (fun i hi => u.mem _ (hr _ hi))
      (fun i hi j hj => (hl ▸ pull_inj u.inj hf : Set.InjOn (w ∘ posAt l)
        (↑(range s.length) : Set ℕ)) (mem_range.mpr hi) (mem_range.mpr hj))
      (fun i hi j hj => (r _ (hr _ hi) _ (hr _ hj)).trans (he i hi j hj))
    exact ⟨s,hs,_,ha,_,hb⟩

end Chroma.Frame.ThreeTubes
end

/- TubeClass -/
section
/-! The rows are ordered by the three matching codes in base six. -/
namespace Chroma.Frame.ThreeTubes
open Short

private def row0 : List Witness := [
  .cut 8 10 12 12,.cut 8 10 12 13,.cut 8 12 10 11,.cycle 2 [8,10,4,0,6,12],.cut 8 10 12 12,.cut 8 10 12 13,
  .cut 8 10 13 12,.cut 8 10 13 13,.shore tube4 [11,12,13,10,3,8,5,6,2,7,1,4,0],.cut 8 13 10 11,.cut 8 10 13 12,.cut 8 10 13 13,
  .cut 10 12 8 9,.shore tube4 [9,12,13,8,5,10,3,6,4,7,1,2,0],.shore tube3 [8,10,9,11,7,12,2,4,6,3,5,1,0],.shore tube2 [8,10,12,9,11,13,2,4,6,3,5,7,0,1],.cycle 4 [10,8,2,0,6,12],.shore tube6 [9,8,11,13,12,10,3,2,5,7,6,4,1,0],
  .cycle 4 [10,8,2,0,6,12],.cut 10 13 8 9,.shore tube2 [10,8,12,11,9,13,4,2,6,5,3,7,0,1],.cycle 7 [13,9,3,1,5,11],.cycle 4 [10,8,2,0,6,12],.shore tube1 [11,12,9,8,5,6,3,10,13,2,1,4,7,0],
  .cut 8 10 12 12,.cut 8 10 12 13,.cycle 2 [8,10,4,0,6,12],.cycle 2 [8,10,4,0,6,12],.cut 8 10 12 12,.cut 8 10 12 13,
  .cut 8 10 13 12,.cut 8 10 13 13,.shore tube6 [11,10,9,13,12,8,5,4,3,7,6,2,1,0],.shore tube1 [9,12,11,10,3,6,5,8,13,4,1,2,7,0],.cut 8 10 13 12,.cut 8 10 13 13]

private theorem ok0 : ∀ b < 6, ∀ c < 6,
    (row0[b*6+c]?.getD (.cut 0 0 0 0)).Valid ⟨0,b,c⟩ := by
  decide +kernel

private def row1 : List Witness := [
  .cut 8 12 11 10,.shore tube4 [13,10,11,12,3,8,7,4,2,5,1,6,0],.cut 8 11 12 12,.cut 8 11 12 13,.cut 8 11 12 13,.cut 8 11 12 12,
  .shore tube3 [10,12,11,13,3,8,4,6,2,5,7,1,0],.cut 8 13 11 10,.cut 8 11 13 12,.cut 8 11 13 13,.cut 8 11 13 13,.cut 8 11 13 12,
  .shore tube4 [11,8,9,10,7,12,5,2,6,3,1,4,0],.shore tube5 [8,12,10,11,9,13,2,4,6,5,3,7,0,1],.cut 11 12 8 9,.shore tube4 [12,9,8,13,4,11,6,3,5,2,0,7,1],.shore tube7 [8,9,13,10,11,12,2,3,7,4,5,6,0,1],.shore tube0 [10,13,8,9,4,7,2,11,3,12,0,5,1,6],
  .shore tube2 [9,13,11,8,12,10,3,7,5,2,6,4,1,0],.shore tube4 [8,11,10,9,6,13,2,5,7,4,0,3,1],.shore tube3 [9,13,8,12,4,11,3,7,5,2,6,0,1],.cut 11 13 8 9,.cycle 7 [13,9,3,1,5,11],.shore tube6 [8,9,12,10,11,13,2,3,6,4,5,7,0,1],
  .cycle 6 [12,8,2,0,4,10],.shore tube7 [11,10,12,9,8,13,5,4,6,3,2,7,1,0],.cut 8 11 12 12,.cut 8 11 12 13,.cut 8 11 12 13,.cut 8 11 12 12,
  .shore tube6 [11,10,13,9,8,12,5,4,7,3,2,6,1,0],.shore tube0 [9,12,11,10,3,6,5,8,4,13,1,2,0,7],.cut 8 11 13 12,.cut 8 11 13 13,.cut 8 11 13 13,.cut 8 11 13 12]

private theorem ok1 : ∀ b < 6, ∀ c < 6,
    (row1[b*6+c]?.getD (.cut 0 0 0 0)).Valid ⟨1,b,c⟩ := by
  decide +kernel

private def row2 : List Witness := [
  .cut 10 12 9 8,.shore tube3 [8,12,9,13,5,10,2,6,4,3,7,1,0],.shore tube4 [9,10,11,8,7,12,3,4,6,5,1,2,0],.shore tube2 [8,12,10,9,13,11,2,6,4,3,7,5,0,1],.cycle 6 [12,8,2,0,4,10],.shore tube6 [9,8,13,11,10,12,3,2,7,5,4,6,1,0],
  .shore tube4 [13,8,9,12,5,10,7,2,4,3,1,6,0],.cut 10 13 9 8,.shore tube5 [8,10,12,13,9,11,2,6,4,7,3,5,0,1],.shore tube4 [10,9,8,11,6,13,4,3,7,2,0,5,1],.shore tube7 [9,8,12,11,10,13,3,2,6,5,4,7,1,0],.shore tube0 [11,12,9,8,5,6,3,10,2,13,1,4,0,7],
  .cut 9 10 12 12,.cut 9 10 12 13,.cut 9 12 10 11,.shore tube3 [11,13,10,12,2,9,5,7,3,4,6,0,1],.cut 9 10 12 12,.cut 9 10 12 13,
  .cut 9 10 13 12,.cut 9 10 13 13,.shore tube4 [12,11,10,13,2,9,6,5,3,4,0,7,1],.cut 9 13 10 11,.cut 9 10 13 12,.cut 9 10 13 13,
  .cut 9 10 13 12,.cut 9 10 13 13,.shore tube7 [10,11,13,8,9,12,4,5,7,2,3,6,0,1],.cycle 7 [13,9,3,1,5,11],.cut 9 10 13 12,.cut 9 10 13 13,
  .cut 9 10 12 12,.cut 9 10 12 13,.shore tube0 [8,13,10,11,2,7,4,9,5,12,0,3,1,6],.shore tube6 [10,11,12,8,9,13,4,5,6,2,3,7,0,1],.cut 9 10 12 12,.cut 9 10 12 13]

private theorem ok2 : ∀ b < 6, ∀ c < 6,
    (row2[b*6+c]?.getD (.cut 0 0 0 0)).Valid ⟨2,b,c⟩ := by
  decide +kernel

private def row3 : List Witness := [
  .cycle 6 [12,8,2,0,4,10],.shore tube2 [11,9,13,10,8,12,5,3,7,4,2,6,1,0],.cut 11 12 9 8,.cycle 5 [11,9,3,1,7,13],.cycle 5 [11,9,3,1,7,13],.shore tube1 [10,13,8,9,4,7,2,11,12,3,0,5,6,1],
  .shore tube2 [9,11,13,8,10,12,3,5,7,2,4,6,1,0],.shore tube3 [9,11,8,10,6,13,3,5,7,2,4,0,1],.shore tube4 [8,13,12,9,4,11,2,7,5,6,0,3,1],.cut 11 13 9 8,.cycle 5 [11,9,3,1,7,13],.shore tube6 [8,9,10,12,13,11,2,3,4,6,7,5,0,1],
  .cut 9 12 11 10,.shore tube4 [10,13,12,11,2,9,4,7,3,6,0,5,1],.cut 9 11 12 12,.cut 9 11 12 13,.cut 9 11 12 13,.cut 9 11 12 12,
  .cycle 3 [9,11,5,1,7,13],.cut 9 13 11 10,.cut 9 11 13 12,.cut 9 11 13 13,.cut 9 11 13 13,.cut 9 11 13 12,
  .cycle 3 [9,11,5,1,7,13],.cycle 3 [9,11,5,1,7,13],.cut 9 11 13 12,.cut 9 11 13 13,.cut 9 11 13 13,.cut 9 11 13 12,
  .shore tube1 [8,13,10,11,2,7,4,9,12,5,0,3,6,1],.shore tube6 [10,11,8,12,13,9,4,5,2,6,7,3,0,1],.cut 9 11 12 12,.cut 9 11 12 13,.cut 9 11 12 13,.cut 9 11 12 12]

private theorem ok3 : ∀ b < 6, ∀ c < 6,
    (row3[b*6+c]?.getD (.cut 0 0 0 0)).Valid ⟨3,b,c⟩ := by
  decide +kernel

private def row4 : List Witness := [
  .cut 8 10 12 12,.cycle 2 [8,10,4,0,6,12],.cut 8 12 10 11,.cycle 2 [8,10,4,0,6,12],.cut 8 10 12 12,.cut 8 10 12 13,
  .cycle 4 [10,8,2,0,6,12],.cut 8 10 13 13,.shore tube7 [13,12,10,9,8,11,7,6,4,3,2,5,1,0],.cut 8 13 10 11,.cut 8 10 13 12,.cut 8 10 13 13,
  .cut 9 12 11 10,.shore tube7 [12,13,11,8,9,10,6,7,5,2,3,4,0,1],.cut 9 11 12 12,.cycle 5 [11,9,3,1,7,13],.cut 9 11 12 13,.cut 9 11 12 12,
  .cycle 3 [9,11,5,1,7,13],.cut 9 13 11 10,.cycle 3 [9,11,5,1,7,13],.cut 9 11 13 13,.cut 9 11 13 13,.cut 9 11 13 12,
  .cut 8 10 12 12,.cut 8 10 12 13,.cut 9 11 13 12,.cut 9 11 13 13,.cut 8 10 12 12,.cut 8 10 12 13,
  .cut 8 10 13 12,.cut 8 10 13 13,.cut 9 11 12 12,.cut 9 11 12 13,.cut 8 10 13 12,.cut 8 10 13 13]

private theorem ok4 : ∀ b < 6, ∀ c < 6,
    (row4[b*6+c]?.getD (.cut 0 0 0 0)).Valid ⟨4,b,c⟩ := by
  decide +kernel

private def row5 : List Witness := [
  .cut 8 12 11 10,.shore tube6 [13,12,9,11,10,8,7,6,3,5,4,2,1,0],.cut 8 11 12 12,.shore tube1 [9,10,13,12,3,4,7,8,11,6,1,2,5,0],.cut 8 11 12 13,.cut 8 11 12 12,
  .shore tube6 [13,12,11,9,8,10,7,6,5,3,2,4,1,0],.cut 8 13 11 10,.shore tube0 [9,10,13,12,3,4,7,8,6,11,1,2,0,5],.cut 8 11 13 13,.cut 8 11 13 13,.cut 8 11 13 12,
  .cut 9 10 12 12,.shore tube0 [8,11,12,13,2,5,6,9,7,10,0,3,1,4],.cut 9 12 10 11,.shore tube6 [12,13,10,8,9,11,6,7,4,2,3,5,0,1],.cut 9 10 12 12,.cut 9 10 12 13,
  .shore tube1 [8,11,12,13,2,5,6,9,10,7,0,3,4,1],.cut 9 10 13 13,.shore tube6 [12,13,8,10,11,9,6,7,2,4,5,3,0,1],.cut 9 13 10 11,.cut 9 10 13 12,.cut 9 10 13 13,
  .cut 9 10 13 12,.cut 9 10 13 13,.cut 8 11 12 12,.cut 8 11 12 13,.cut 8 11 12 13,.cut 8 11 12 12,
  .cut 9 10 12 12,.cut 9 10 12 13,.cut 8 11 13 12,.cut 8 11 13 13,.cut 8 11 13 13,.cut 8 11 13 12]

private theorem ok5 : ∀ b < 6, ∀ c < 6,
    (row5[b*6+c]?.getD (.cut 0 0 0 0)).Valid ⟨5,b,c⟩ := by
  decide +kernel

theorem classify {V : Type} [DecidableEq V] {G : Frame V} {w : ℕ → V}
    (u : G.ThreeTubes w) (h : SixStage G) : ∃ s ∈ tubeList, G.Appears s := by
  obtain ⟨a,ha,b,hb,c,hc,r⟩ := u.encode
  interval_cases a
  · exact Witness.sound u h r (ok0 b hb c hc)
  · exact Witness.sound u h r (ok1 b hb c hc)
  · exact Witness.sound u h r (ok2 b hb c hc)
  · exact Witness.sound u h r (ok3 b hb c hc)
  · exact Witness.sound u h r (ok4 b hb c hc)
  · exact Witness.sound u h r (ok5 b hb c hc)

end Chroma.Frame.ThreeTubes
end

/- HexTriple -/
section
/-! Normalising a common neighbour of three of the four selected spokes.
The rotations and reflections used here keep the omitted diameter fixed. -/
namespace Chroma.Frame
open Finset Short Hex
variable {V : Type} [DecidableEq V] {G : Frame V} {v y f : ℕ → V} {z : V}

namespace Hex

def meet3 (G : Frame V) (z a b c : V) := z ∈ G.nb a ∧ z ∈ G.nb b ∧ z ∈ G.nb c

theorem three_hits (hz : 3 ≤ (({6,7,8,9} : Finset ℕ).filter (fun i => z ∈ G.nb (f i))).card) :
    meet3 G z (f 6) (f 7) (f 8) ∨ meet3 G z (f 6) (f 7) (f 9) ∨
    meet3 G z (f 6) (f 8) (f 9) ∨ meet3 G z (f 7) (f 8) (f 9) := by
  let A : Finset ℕ := {6,7,8,9}
  let B := A.filter (fun i => z ∈ G.nb (f i))
  have hs : B ⊆ A := filter_subset _ _
  have hA : A.card = 4 := by decide
  have hB : 3 ≤ B.card := hz
  have ht := card_sdiff_add_card_eq_card hs
  have hm {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j)
      (he : z ∉ G.nb (f i)) : z ∈ G.nb (f j) := by
    by_contra hf
    have hd : 1 < (A \ B).card := one_lt_card_iff.mpr
      ⟨_,_,mem_sdiff.mpr ⟨hi,fun h => he (mem_filter.mp h).2⟩,
        mem_sdiff.mpr ⟨hj,fun h => hf (mem_filter.mp h).2⟩,hne⟩
    omega
  by_cases ha : z ∈ G.nb (f 6)
  · by_cases hb : z ∈ G.nb (f 7)
    · by_cases hc : z ∈ G.nb (f 8)
      · exact .inl ⟨ha,hb,hc⟩
      exact .inr (.inl ⟨ha,hb,hm (by decide) (by decide) (by decide) hc⟩)
    exact .inr (.inr (.inl ⟨ha,hm (by decide) (by decide) (by decide) hb,
      hm (by decide) (by decide) (by decide) hb⟩))
  exact .inr (.inr (.inr ⟨hm (by decide) (by decide) (by decide) ha,
    hm (by decide) (by decide) (by decide) ha,hm (by decide) (by decide) (by decide) ha⟩))

theorem nb3 {a b c : V} (e : meet3 G z a b c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : G.nb z = {a,b,c} := by
  symm
  refine eq_of_subset_of_card_le (insert_subset (G.symm e.1)
    (insert_subset (G.symm e.2.1) (singleton_subset_iff.mpr (G.symm e.2.2)))) ?_
  rw [card_insert_of_notMem (by simp [hab,hac]),card_pair hbc]
  exact G.bound _

def hBase : Table := [[1,5,6],[0,2,7],[1,3],[2,4,8],[3,5],[0,4],[0],[1],[3]]

def hLabels := [0,1,2,3,4,5,6,7,9]

theorem h_pattern : Pattern hBase hLabels [] := by
  constructor
  · unfold WellFormed; decide
  · rfl
  · unfold Fits; decide +kernel
  · decide +kernel

end Hex

theorem TripleStart.hit (t : G.TripleStart) (h4 : ¬ G.HasCircuit 4)
    (b : G.Hexagon v y) (p : G.FourFree y) :
    ∃ z, meet3 G z (y 0) (y 1) (y 3) ∨ meet3 G z (y 0) (y 1) (y 4) ∨
      meet3 G z (y 0) (y 3) (y 4) ∨ meet3 G z (y 1) (y 3) (y 4) := by
  have m := b.normal_site h4 p
  obtain ⟨z,_,hz⟩ := t _ m.sub _ m.model
  exact ⟨z,three_hits hz⟩

namespace Hexagon
variable (b : G.Hexagon v y)
include b

theorem y_ne {i j : ℕ} (hi : i < 6) (hj : j < 6) (hd : i ≠ j) : y i ≠ y j :=
  fun e => hd (b.inj (mem_range.mpr hi) (mem_range.mpr hj) e)

theorem h_base (h4 : ¬ G.HasCircuit 4) (p : G.FourFree y) :
    Site G (vertsOf (selection v y hLabels) hBase) hBase (selection v y hLabels) := by
  apply b.site_pattern h_pattern (by simp [joinedBy])
  have hs : ∀ a ∈ hLabels, 6 ≤ a → a-6 = 0 ∨ a-6 = 1 ∨ a-6 = 3 ∨ a-6 = 4 := by
    decide +kernel
  intro a ha c hc ea ec he
  exact (b.free_pair h4 p (hs a ha ea) (hs c hc ec) he).elim

theorem h_site (h4 : ¬ G.HasCircuit 4) (p : G.FourFree y)
    (e : meet3 G z (y 0) (y 1) (y 3)) : G.Appears hexH := by
  let f := selection v y hLabels
  let S := vertsOf f hBase
  have m : Site G S hBase f := b.h_base h4 p
  have hn : G.nb z = {f 6,f 7,f 8} := nb3 e
    (b.y_ne (by decide) (by decide) (by decide))
    (b.y_ne (by decide) (by decide) (by decide))
    (b.y_ne (by decide) (by decide) (by decide))
  have hz : z ∉ S := by
    intro he
    obtain ⟨i,hi,ei⟩ := mem_image.mp he
    have h1 : f 6 ∈ G.nb (f i) := ei.symm ▸ G.symm e.1
    have h2 : f 7 ∈ G.nb (f i) := ei.symm ▸ G.symm e.2.1
    have hbad : ∀ i < hBase.length, 6 ∈ typed hBase i → 7 ∉ typed hBase i := by decide +kernel
    exact hbad i (mem_range.mp hi)
      ((m.model.ambient_adj m.form (mem_range.mp hi) (by decide)).mp h1)
      ((m.model.ambient_adj m.form (mem_range.mp hi) (by decide)).mp h2)
  have hc : G.nb z ⊆ S := by
    rw [hn]
    exact insert_subset (m.model.on_shore (by decide)) (insert_subset
      (m.model.on_shore (by decide)) (singleton_subset_iff.mpr (m.model.on_shore (by decide))))
  have a := m.add (G.sub e.1) hz (l := [6,7,8]) (by decide)
    (by rw [inter_eq_left.mpr hc,hn]; simp)
  exact a.appears

end Hexagon

theorem OrdinarySix.h_shape (o : G.OrdinarySix) (t : G.TripleStart) (h4 : ¬ G.HasCircuit 4) :
    G.Appears hexH := by
  obtain ⟨v,y,b,p⟩ := o
  obtain ⟨z,e⟩ := t.hit h4 b p
  obtain ⟨a,c,d,k⟩ := p
  have a' : y 0 ∉ G.nb (y 3) := fun h => a (G.symm h)
  have c' : y 0 ∉ G.nb (y 4) := fun h => c (G.symm h)
  have d' : y 1 ∉ G.nb (y 3) := fun h => d (G.symm h)
  have k' : y 1 ∉ G.nb (y 4) := fun h => k (G.symm h)
  rcases e with e|e|e|e
  · exact b.h_site h4 ⟨a,c,d,k⟩ e
  · exact (b.rot 1 (by decide)).flip.h_site h4 ⟨k,d,c,a⟩ (z := z) ⟨e.2.1,e.1,e.2.2⟩
  · exact (b.rot 3 (by decide)).h_site h4 ⟨a',d',c',k'⟩ (z := z) ⟨e.2.1,e.2.2,e.1⟩
  exact (b.rot 4 (by decide)).flip.h_site h4 ⟨k',c',d',a'⟩ (z := z) ⟨e.2.2,e.2.1,e.1⟩

end Chroma.Frame
end

/- HexTubeCycles -/
section
/-! Each two of the three paths form a six-cycle. Every pair of
ports lies together on at least one such cycle. -/
namespace Chroma.Frame.Hex
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {f g : ℕ → V} {S : Finset V}
  {s : Table} {i j : ℕ}

theorem Rim.distinct_cycle (m : Rim G S s f g) (h : SixStage G)
    {l : List ℕ} (w : WalkSix s l) (hi : Port s i) (hj : Port s j)
    (ei : i ∈ l) (ej : j ∈ l) (eq : g i = g j) : i = j := by
  obtain ⟨a,ha,ea⟩ := List.getElem_of_mem ei
  obtain ⟨b,hb,eb⟩ := List.getElem_of_mem ej
  have ex : posAt l a = i := by simp [posAt,ha,ea]
  have ey : posAt l b = j := by simp [posAt,hb,eb]
  by_contra he
  have hn : a ≠ b := fun e => he (ex.symm.trans ((congrArg (posAt l) e).trans ey))
  have hx := fun hm => m.out _ hi (m.on_six w hm)
  exact h.six_no_share h.early (m.six w) (i := a) (w.len ▸ ha) (w.len ▸ hb) hn hx
    (by simpa only [Function.comp_apply,ex] using m.edge _ hi)
    (by simpa only [Function.comp_apply,ey,eq] using m.edge _ hj)

def tubePath (i j : ℕ) : List ℕ := [0,i-6,i+1-6,1,j+1-6,j-6]

theorem tube_path {i j : ℕ} (hi : i ∈ [8,10,12]) (hj : j ∈ [8,10,12]) (hn : i ≠ j) :
    WalkSix hexTubes (tubePath i j) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | exact (hn rfl).elim | constructor <;> first | rfl | unfold Fits; decide +kernel | decide +kernel

theorem tube_port {i : ℕ} (ha : 8 ≤ i) (hb : i < 14) : Port hexTubes (i-6) := by
  have ht : ∀ i < 14, 8 ≤ i → Port hexTubes (i-6) := by decide +kernel
  exact ht i hb ha

theorem tube_range {i : ℕ} (hi : i ∈ [8,10,12]) : 8 ≤ i ∧ i + 1 < 14 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

private def bothOn (a b i j : ℕ) : Prop := i ∈ tubePath a b ∧ j ∈ tubePath a b

private instance decBothOn (a b i j : ℕ) : Decidable (bothOn a b i j) := by
  unfold bothOn
  infer_instance

theorem tube_clean (m : Rim G S hexTubes f g) (h : SixStage G) :
    CleanRim G S hexTubes f g := by
  refine ⟨m,?_⟩
  intro i hi j hj he
  have hh : ∀ i < 8, ∀ j < 8, Port hexTubes i → Port hexTubes j →
      bothOn 8 10 i j ∨ bothOn 8 12 i j ∨ bothOn 10 12 i j := by
    decide +kernel
  rcases hh i hi.1 j hj.1 hi hj with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact m.distinct_cycle h (tube_path (i := 8) (j := 10) (by decide) (by decide)
      (by decide)) hi hj a b he
  · exact m.distinct_cycle h (tube_path (i := 8) (j := 12) (by decide) (by decide)
      (by decide)) hi hj a b he
  exact m.distinct_cycle h (tube_path (i := 10) (j := 12) (by decide) (by decide)
    (by decide)) hi hj a b he

def tubeMap (f g : ℕ → V) (i : ℕ) := if i < 8 then f i else g (i-6)

omit [DecidableEq V] in
theorem tube_outer (f g : ℕ → V) (hi : 8 ≤ i) : tubeMap f g i = g (i-6) :=
  ite_eq_right (not_lt.mpr hi)

theorem tube_hexagon (m : Rim G S hexTubes f g) (h : SixStage G)
    (hi : i ∈ [8,10,12]) (hj : j ∈ [8,10,12]) (hn : i ≠ j) :
    ∃ y, G.Hexagon (f ∘ posAt (tubePath i j)) y ∧
      y 1 = tubeMap f g i ∧ y 2 = tubeMap f g (i+1) ∧
      y 4 = tubeMap f g (j+1) ∧ y 5 = tubeMap f g j := by
  have w := tube_path hi hj hn
  obtain ⟨y,b⟩ := h.hexagon h.early (m.six w)
  obtain ⟨ia,ib⟩ := tube_range hi
  obtain ⟨ja,jb⟩ := tube_range hj
  have ext (a : ℕ) (ha : a < 6) (r : ℕ) (hr : 8 ≤ r) (hr' : r < 14)
      (he : posAt (tubePath i j) a = r-6) : y a = tubeMap f g r := by
    rw [tube_outer f g hr]
    have hp := tube_port hr hr'
    exact (b.unique a ha _ (by rw [Function.comp_apply,he]; exact m.edge _ hp)
      (fun he' => m.out _ hp (m.on_six w he'))).symm
  exact ⟨y,b,ext _ (by decide) _ ia (by omega) rfl,ext _ (by decide) _ (by omega) ib rfl,
    ext _ (by decide) _ (by omega) jb rfl,ext _ (by decide) _ ja (by omega) rfl⟩

end Chroma.Frame.Hex
end

/- HexCommon -/
section
/-! Tests for an exterior vertex used by two ports of a numbered shore. -/
namespace Chroma.Frame.Hex
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {f g : ℕ → V} {S : Finset V}
  {s : Table} {i j k : ℕ} {x : V}

theorem Site.no_shared_six (m : Site G S s f) (h : SixStage G)
    {l : List ℕ} (w : WalkSix s l) (hk : k < s.length) (ho : ∀ r < 6, posAt l r ≠ k)
    (hi : i < 6) (hj : j < 6) (he : i ≠ j)
    (ha : k ∈ typed s (posAt l i)) (hb : k ∈ typed s (posAt l j)) : False := by
  have hn := pull_out m.model.inj w.fit hk (by rw [w.len]; exact ho)
  rw [w.len] at hn
  exact h.six_no_share h.early (m.six w) hi hj he hn
    (m.edge (w.fit.1 _ (w.len.symm ▸ hi)) ha)
    (m.edge (w.fit.1 _ (w.len.symm ▸ hj)) hb)

theorem Rim.pair_site (m : Rim G S s f g) (h : G.High) (h6 : 6 ≤ s.length)
    (h11 : s.length ≤ 11) (hc : G.cross S ≤ 6)
    (hi : Port s i) (hj : Port s j) (hne : i ≠ j) (eq : g i = g j) :
    Site G (insert (g i) S) (attach s [i,j]) (nextVertex s f (g i)) := by
  have he := m.edge _ hi
  have he' : g i ∈ G.nb (f j) := eq.symm ▸ m.edge _ hj
  refine m.add (G.sub he) (m.out _ hi) ?_ ?_
  · simpa only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq] using
      insert_subset (mem_range.mpr hi.1) (singleton_subset_iff.mpr (mem_range.mpr hj.1))
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,image_insert,image_singleton]
  symm
  refine eq_of_subset_of_card_le (insert_subset
    (mem_inter.mpr ⟨G.symm he,m.model.on_shore hi.1⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨G.symm he',m.model.on_shore hj.1⟩))) ?_
  rw [card_pair (m.ne hi.1 hj.1 hne)]
  exact narrow h m.sub (by rw [m.size]; exact h6) (by rw [m.size]; exact h11)
    (by omega) (G.sub he) (m.out _ hi)

theorem Rim.no_shared_square (m : Rim G S s f g) (h4 : ¬ G.HasCircuit 4)
    (hi : Port s i) (hj : Port s j) (hne : i ≠ j) (eq : g i = g j)
    (hk : k ∈ typed s i) (hl : k ∈ typed s j) : False := by
  have he' : g i ∈ G.nb (f j) := eq.symm ▸ m.edge _ hj
  exact h4 (square (m.toSite.edge hi.1 hk) (G.symm (m.toSite.edge hj.1 hl)) he'
    (G.symm (m.edge _ hi)) (m.ne hi.1 hj.1 hne)
    (m.outer_ne hi (mem_range.mp (m.form _ hi.1 hk))).symm)

theorem CleanRim.apart (m : CleanRim G S s f g) (hi : Port s i) (hj : Port s j)
    (hne : i ≠ j) (ha : x ∈ G.nb (g i)) (hb : x ∈ G.nb (g j)) : x ∉ S := by
  intro hx
  have hm : x ∈ (G.restrict S).verts := mem_inter.mpr ⟨m.sub hx,hx⟩
  rw [m.model.verts] at hm
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
  exact hne (((m.inward hi (mem_range.mp hk)).mp ha).trans
    ((m.inward hj (mem_range.mp hk)).mp hb).symm)

theorem CleanRim.no_mixed_center (m : CleanRim G S s f g)
    (hi : i < s.length) (hd : (typed s i).card = 3) (hj : Port s j)
    (hn : j ∉ typed s i) (ha : x ∈ G.nb (f i)) (hb : x ∈ G.nb (g j)) : False := by
  have hx : x ∈ S := by
    by_contra he
    have hh := (m.is_port hi ha he).2
    omega
  have h1 := mem_inter.mpr ⟨hb,hx⟩
  rw [m.inlet hj,mem_singleton] at h1
  exact hn ((m.model.ambient_adj m.form hi hj.1).mp (h1 ▸ ha))

theorem CleanRim.no_common (m : CleanRim G S s f g) (hi : Port s i) (hj : Port s j)
    (hne : i ≠ j) (hd : ∀ k < s.length, k ∈ typed s i → k ∉ typed s j)
    (ha : x ∈ G.nb (f i)) (hb : x ∈ G.nb (f j)) : False := by
  by_cases hx : x ∈ S
  · have hm : x ∈ (G.restrict S).verts := mem_inter.mpr ⟨m.sub hx,hx⟩
    rw [m.model.verts] at hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    exact hd k (mem_range.mp hk) ((m.model.ambient_adj m.form hi.1 (mem_range.mp hk)).mp ha)
      ((m.model.ambient_adj m.form hj.1 (mem_range.mp hk)).mp hb)
  exact hne (m.inj _ hi _ hj ((m.unique _ hi _ ha hx).symm.trans (m.unique _ hj _ hb hx)))

end Chroma.Frame.Hex
end

/- HexHShape -/
section
/-! The six ports of the ten-vertex configuration H have distinct
exterior neighbours unless one of R46, R47, R58 occurs. -/
namespace Chroma.Frame.Hex
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {f g : ℕ → V} {S : Finset V}

private theorem old_walk : WalkSix hexH [0,1,2,3,4,5] := by
  constructor
  · rfl
  · unfold Fits; decide +kernel
  · decide +kernel

private theorem walk26 : WalkSix (attach hexH [2,6]) [1,2,10,6,9,7] := by
  constructor
  · rfl
  · unfold Fits; decide +kernel
  · decide +kernel

private theorem walk57 : WalkSix (attach hexH [5,7]) [0,5,10,7,9,6] := by
  constructor
  · rfl
  · unfold Fits; decide +kernel
  · decide +kernel

private def disjointAt (i j : ℕ) : Prop :=
  ∀ k < 10, k ∈ typed hexH i → k ∉ typed hexH j

private instance decDisjoint (i j : ℕ) : Decidable (disjointAt i j) := by
  unfold disjointAt
  infer_instance

private def eligible (i j : ℕ) : Prop := Port hexH i ∧ Port hexH j ∧ i < j ∧ disjointAt i j

private instance decEligible (i j : ℕ) : Decidable (eligible i j) := by
  unfold eligible
  infer_instance

private def candidates (i j : ℕ) : Prop := (i,j) ∈ [(2,5),(2,6),(4,5),(4,6),(4,7),(5,7),(5,8)]

private instance decCandidates (i j : ℕ) : Decidable (candidates i j) := by
  unfold candidates
  infer_instance

private theorem remaining : ∀ i < 10, ∀ j < 10, eligible i j → candidates i j := by
  decide +kernel

private theorem h_diff (m : Rim G S hexH f g) (h : SixStage G)
    (ha : G.Avoids [hexR46,hexR47,hexR58,hexP2478,hexP2748])
    {i j : ℕ} (hi : Port hexH i) (hj : Port hexH j) (hij : i < j) (eq : g i = g j) :
    False := by
  have ne := ne_of_lt hij
  have dis : disjointAt i j := fun _ _ e e' => m.no_shared_square h.no4 hi hj ne eq e e'
  have pr := remaining i hi.1 j hj.1 ⟨hi,hj,hij,dis⟩
  have hc : G.cross S = 6 := (m.cut h.cubic).trans (by decide +kernel)
  have a := m.pair_site h.toHigh (by decide) (by decide) hc.le hi hj ne eq
  simp only [candidates,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pr
  rcases pr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ne (m.distinct_cycle h old_walk hi hj (by decide) (by decide) eq)
  · exact a.no_shared_six h walk26 (k := 0) (i := 0) (j := 3) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact ne (m.distinct_cycle h old_walk hi hj (by decide) (by decide) eq)
  · exact ha hexR46 (by decide) a.appears
  · exact ha hexR47 (by decide) a.appears
  · exact a.no_shared_six h walk57 (k := 1) (i := 0) (j := 3) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact ha hexR58 (by decide) a.appears

theorem h_clean (m : Site G S hexH f) (h : SixStage G)
    (ha : G.Avoids [hexR46,hexR47,hexR58,hexP2478,hexP2748]) :
    ∃ g, CleanRim G S hexH f g := by
  obtain ⟨g,mg⟩ := m.rim h.cubic (by decide)
  refine ⟨g,mg,?_⟩
  intro i hi j hj he
  rcases lt_trichotomy i j with e|e|e
  · exact (h_diff mg h ha hi hj e he).elim
  · exact e
  exact (h_diff mg h ha hj hi e he.symm).elim

end Chroma.Frame.Hex
end

/- HexHSecond -/
section
/-! A second cycle in H has three exterior vertices inside H and three
outside H. Two alternative independent selections suffice. -/
namespace Chroma.Frame.Hex
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {f g : ℕ → V} {S : Finset V}

def altH := [1,2,3,8,9,7]

private theorem alt_walk : WalkSix hexH altH := by
  constructor
  · rfl
  · unfold Fits; decide +kernel
  · decide +kernel

private theorem cross_walk :
    WalkSix (attach (attach hexH [7]) [6,10]) [0,1,7,10,11,6] := by
  constructor
  · rfl
  · unfold Fits; decide +kernel
  · decide +kernel

theorem ban67 (m : CleanRim G S hexH f g) (h : SixStage G) : g 7 ∉ G.nb (g 6) := by
  intro e
  have a := m.single (i := 7) (by decide)
  have hn : g 6 ≠ g 7 := fun he => (by decide : (6 : ℕ) ≠ 7)
    (m.inj _ (by decide) _ (by decide) he)
  have hv := G.src e
  have hx : g 6 ∉ insert (g 7) S := fun he =>
    (mem_insert.mp he).elim hn (m.out _ (by decide))
  have he : G.nb (g 6) ∩ insert (g 7) S =
      [6,10].toFinset.image (nextVertex hexH f (g 7)) := by
    rw [take e,m.inlet (by decide)]
    simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,image_insert,image_singleton]
    exact pair_comm _ _
  have c := a.add hv hx (l := [6,10]) (by decide +kernel) he
  exact c.no_shared_six h cross_walk (k := 9) (i := 2) (j := 5)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem h_second (m : CleanRim G S hexH f g) (h : SixStage G) :
    ∃ y, G.Hexagon (f ∘ posAt altH) y ∧ y 0 = f 0 ∧ y 1 = g 2 ∧
      y 2 = f 4 ∧ y 3 = g 8 ∧ y 4 = f 6 ∧ y 5 = g 7 := by
  obtain ⟨y,b⟩ := h.hexagon h.early (m.six alt_walk)
  have old (i) (hi : i < 6) (k) (hk : k < hexH.length)
      (ho : ∀ j < altH.length, posAt altH j ≠ k)
      (ha : k ∈ typed hexH (posAt altH i)) : y i = f k :=
    (b.unique i hi _ (m.toSite.edge (alt_walk.fit.1 i hi) ha)
      (pull_out m.model.inj alt_walk.fit hk ho)).symm
  have far (i) (hi : i < 6) (hp : Port hexH (posAt altH i)) : y i = g (posAt altH i) :=
    (b.unique i hi _ (m.edge _ hp) (fun he => m.out _ hp (m.on_six alt_walk he))).symm
  exact ⟨y,b,old 0 (by decide) 0 (by decide) (by decide) (by decide),far 1 (by decide) (by decide),
    old 2 (by decide) 4 (by decide) (by decide) (by decide),far 3 (by decide) (by decide),
    old 4 (by decide) 6 (by decide) (by decide) (by decide),far 5 (by decide) (by decide)⟩

theorem h_free27 (m : CleanRim G S hexH f g) (e : g 7 ∉ G.nb (g 2)) :
    f 6 ∉ G.nb (g 2) ∧ g 7 ∉ G.nb (g 2) ∧ f 6 ∉ G.nb (f 4) ∧ g 7 ∉ G.nb (f 4) := by
  refine ⟨?_,e,?_,?_⟩
  · rw [m.inward (by decide) (by decide)]
    decide
  · rw [m.model.ambient_adj m.form (by decide) (by decide)]
    decide
  rw [G.mem_swap,m.inward (by decide) (by decide)]
  decide

theorem h_free87 (m : CleanRim G S hexH f g) (e : g 7 ∉ G.nb (g 8)) :
    g 7 ∉ G.nb (f 4) ∧ f 0 ∉ G.nb (f 4) ∧ g 7 ∉ G.nb (g 8) ∧ f 0 ∉ G.nb (g 8) := by
  refine ⟨?_,?_,e,?_⟩
  · rw [G.mem_swap,m.inward (by decide) (by decide)]
    decide
  · rw [m.model.ambient_adj m.form (by decide) (by decide)]
    decide
  rw [m.inward (by decide) (by decide)]
  decide

end Chroma.Frame.Hex
end

/- HexHChains -/
section
/-! Applying the three-neighbour condition to the second cycle in H
forces one of the paths 2-4-7-8 and 2-7-4-8 among exterior neighbours. -/
namespace Chroma.Frame.Hex
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {f g : ℕ → V} {S : Finset V}

private theorem force27 (m : CleanRim G S hexH f g) (h : SixStage G) (t : G.TripleStart)
    (e : g 7 ∉ G.nb (g 2)) : g 4 ∈ G.nb (g 2) ∧ g 4 ∈ G.nb (g 7) := by
  obtain ⟨y,b,a,c,d,k,p,q⟩ := h_second m h
  have pp : G.FourFree (turn 1 y) := by
    change y 4 ∉ G.nb (y 1) ∧ y 5 ∉ G.nb (y 1) ∧ y 4 ∉ G.nb (y 2) ∧ y 5 ∉ G.nb (y 2)
    rw [p,c,q,d]
    exact h_free27 m e
  obtain ⟨z,hz⟩ := t.hit h.no4 (b.rot 1 (by decide)) pp
  change meet3 G z (y 1) (y 2) (y 4) ∨ meet3 G z (y 1) (y 2) (y 5) ∨
      meet3 G z (y 1) (y 4) (y 5) ∨ meet3 G z (y 2) (y 4) (y 5) at hz
  rw [c,d,p,q] at hz
  have nc : z ∈ G.nb (f 4) → z ∈ G.nb (f 6) → False :=
    m.no_common (by decide) (by decide) (by decide) (by decide +kernel)
  have out : z ∈ G.nb (g 2) → z ∈ G.nb (g 7) → z ∉ S :=
    m.apart (by decide) (by decide) (by decide)
  rcases hz with ⟨_,u,v⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,_⟩
  · exact (nc u v).elim
  · rw [← m.unique _ (by decide) z v (out u w)]
    exact ⟨u,w⟩
  · have hh := m.unique _ (by decide) z v (out u w)
    exact (ban67 m h (G.symm (hh ▸ w))).elim
  exact (nc u v).elim

private theorem force87 (m : CleanRim G S hexH f g) (h : SixStage G) (t : G.TripleStart)
    (e : g 7 ∉ G.nb (g 8)) : g 4 ∈ G.nb (g 8) ∧ g 4 ∈ G.nb (g 7) := by
  obtain ⟨y,b,a,c,d,k,p,q⟩ := h_second m h
  have pp : G.FourFree (turn 2 y) := by
    change y 5 ∉ G.nb (y 2) ∧ y 0 ∉ G.nb (y 2) ∧ y 5 ∉ G.nb (y 3) ∧ y 0 ∉ G.nb (y 3)
    rw [q,d,a,k]
    exact h_free87 m e
  obtain ⟨z,hz⟩ := t.hit h.no4 (b.rot 2 (by decide)) pp
  change meet3 G z (y 2) (y 3) (y 5) ∨ meet3 G z (y 2) (y 3) (y 0) ∨
      meet3 G z (y 2) (y 5) (y 0) ∨ meet3 G z (y 3) (y 5) (y 0) at hz
  rw [q,d,a,k] at hz
  have n8 : z ∈ G.nb (f 0) → z ∈ G.nb (g 8) → False :=
    m.no_mixed_center (by decide) (by decide) (by decide) (by decide)
  have n7 : z ∈ G.nb (f 0) → z ∈ G.nb (g 7) → False :=
    m.no_mixed_center (by decide) (by decide) (by decide) (by decide)
  rcases hz with ⟨u,v,w⟩|⟨_,v,w⟩|⟨_,v,w⟩|⟨_,v,w⟩
  · have out := m.apart (by decide) (by decide) (by decide) v w
    rw [← m.unique _ (by decide) z u out]
    exact ⟨v,w⟩
  · exact (n8 w v).elim
  · exact (n7 w v).elim
  exact (n7 w v).elim

def chain4 (G : Frame V) (a b c d : V) : Prop := b ∈ G.nb a ∧ c ∈ G.nb b ∧ d ∈ G.nb c

theorem h_chain (m : CleanRim G S hexH f g) (h : SixStage G) (t : G.TripleStart) :
    chain4 G (g 2) (g 4) (g 7) (g 8) ∨ chain4 G (g 2) (g 7) (g 4) (g 8) := by
  by_cases e : g 7 ∈ G.nb (g 2)
  · have e' : g 7 ∉ G.nb (g 8) := by
      intro he
      obtain ⟨y,b,_,a,_,c,_,d⟩ := h_second m h
      rw [← d,← c] at he
      rw [← d,← a] at e
      exact (by decide : (1 : ℕ) ≠ 3)
        (b.matching h (by decide) (by decide) (by decide) (G.symm e) (G.symm he))
    obtain ⟨a,c⟩ := force87 m h t e'
    exact .inr ⟨e,c,G.symm a⟩
  obtain ⟨a,c⟩ := force27 m h t e
  by_cases e' : g 7 ∈ G.nb (g 8)
  · exact .inl ⟨a,G.symm c,G.symm e'⟩
  obtain ⟨d,_⟩ := force87 m h t e'
  have ne (i j) (hi : Port hexH i) (hj : Port hexH j) (hn : i ≠ j) :
      g i ≠ g j := fun eq => hn (m.inj i hi j hj eq)
  have hn : G.nb (g 4) = {g 2,g 7,g 8} := nb3 ⟨a,c,d⟩
    (ne _ _ (by decide) (by decide) (by decide)) (ne _ _ (by decide) (by decide) (by decide))
    (ne _ _ (by decide) (by decide) (by decide))
  have hz := G.symm (m.edge 4 (by decide))
  rw [hn,mem_insert,mem_insert,mem_singleton] at hz
  rcases hz with eq|eq|eq <;> exact (m.outer_ne (by decide) (by decide) eq.symm).elim

end Chroma.Frame.Hex
end

/- HexTubeSite -/
section
/-! The full labelled fourteen-vertex configuration. -/
namespace Chroma.Frame
open Finset Short Hex
variable {V : Type} [DecidableEq V] {G : Frame V} {f g : ℕ → V} {S : Finset V}

namespace Hex

theorem tube_inj (m : CleanRim G S hexTubes f g) :
    Set.InjOn (tubeMap f g) (↑(range 14) : Set ℕ) := by
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  unfold tubeMap at he
  split at he <;> split at he
  · exact m.model.inj (mem_range.mpr (by assumption)) (mem_range.mpr (by assumption)) he
  · exact (m.outer_ne (tube_port (by omega) hj') (by assumption) he.symm).elim
  · exact (m.outer_ne (tube_port (by omega) hi') (by assumption) he).elim
  have := m.inj _ (tube_port (by omega) hi') _ (tube_port (by omega) hj') he
  omega

theorem tube_frame (m : CleanRim G S hexTubes f g) (h : SixStage G)
    (hn : ¬ G.OrdinarySix) : G.ThreeTubes (tubeMap f g) := by
  refine ⟨?_,tube_inj m,?_,?_,?_,?_,?_⟩
  · intro i hi
    unfold tubeMap
    split
    · exact m.sub (m.model.on_shore (by assumption))
    exact G.sub (m.edge _ (tube_port (by omega) hi))
  · intro i hi j hj
    simp only [tubeMap,hi,hj,ite_true]
    exact m.model.ambient_adj m.form hi hj
  · intro i hi j hj hj'
    rw [tube_outer f g hj,tubeMap,ite_eq_left hi,G.mem_swap,m.inward (tube_port hj hj') hi]
    omega
  · intro i hi
    obtain ⟨ha,hb⟩ := tube_range hi
    rw [tube_outer f g ha,tube_outer f g (show 8 ≤ i+1 by omega)]
    apply m.no_outer_pair h.no4 (tube_port ha (by omega)) (tube_port (by omega) hb)
    have ht : ∀ i ∈ [8,10,12], i+1-6 ∈ typed hexTubes (i-6) := by decide
    exact ht _ hi
  · intro i hi j hj hij
    obtain ⟨y,b,ei,ei',ej',ej⟩ := tube_hexagon m.toRim h hi hj hij
    rw [← ei,← ei',← ej,← ej']
    rcases b.other_edge hn with e|e|e|e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr (.inr e))
    exact .inr (.inr (.inl e))
  intro i hi j hj hij z hz e e'
  obtain ⟨y,b,ei,ei',ej',ej⟩ := tube_hexagon m.toRim h hi hj hij
  rw [← ej] at e
  rw [← ej'] at e'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · rw [← ei] at e e'
    exact (by decide : (5 : ℕ) ≠ 4)
      (b.matching h (by decide) (by decide) (by decide) e e')
  rw [← ei'] at e e'
  exact (by decide : (5 : ℕ) ≠ 4)
    (b.matching h (by decide) (by decide) (by decide) e e')

theorem Site.tube_configuration (m : Site G S hexTubes f) (h : SixStage G)
    (hn : ¬ G.OrdinarySix) :
    ∃ g, CleanRim G S hexTubes f g ∧ G.ThreeTubes (tubeMap f g) := by
  obtain ⟨g,mg⟩ := m.rim h.cubic (by decide)
  have r := tube_clean mg h
  exact ⟨g,r,tube_frame r h hn⟩

end Hex

theorem SixStage.three_tubes (h : G.SixStage) (hn : ¬ G.OrdinarySix)
    (hc : G.HasCircuit 6) : ∃ w, G.ThreeTubes w := by
  obtain ⟨_,c⟩ := hc
  obtain ⟨_,_,_,_,_,m⟩ := h.tubes hn c
  obtain ⟨_,_,hw⟩ := m.tube_configuration h hn
  exact ⟨_,hw⟩

theorem SixStage.six_alt (h : G.SixStage) (hc : G.HasCircuit 6) :
    G.OrdinarySix ∨ ∃ w, G.ThreeTubes w := by
  by_cases hn : G.OrdinarySix
  · exact .inl hn
  exact .inr (h.three_tubes hn hc)

end Chroma.Frame
end

/- HexHPath -/
section
/-! Adjoining the forced four-vertex path gives a copy with four
remaining half-edges. The lower bound on the cut makes it induced. -/
namespace Chroma.Frame.Hex
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {f g : ℕ → V} {S : Finset V}
  {l : List ℕ} {s : Table}

private def pick (l : List ℕ) (i : ℕ) := posAt l (i-10)

private def pathEdge (l : List ℕ) (i j : ℕ) : Prop :=
  if i < 10 then
    if j < 10 then j ∈ typed hexH i else i = pick l j
  else
    if j < 10 then j = pick l i else i+1 = j ∨ j+1 = i

private instance decPathEdge (l : List ℕ) (i j : ℕ) : Decidable (pathEdge l i j) := by
  unfold pathEdge
  split <;> split <;> infer_instance

private structure PathData (l : List ℕ) (s : Table) : Prop where
  fit : Fits 10 l
  len : l.length = 4
  shape : WellFormed s
  size : s.length = 14
  port : ∀ i < 14, 10 ≤ i → Port hexH (pick l i)
  edge : ∀ i < 14, ∀ j ∈ typed s i, pathEdge l i j
  mass : (∑ i ∈ range s.length, (typed s i).card) = 38

private theorem p2478 : PathData [2,4,7,8] hexP2478 := by
  constructor
  · unfold Fits; decide
  · rfl
  · unfold WellFormed; decide +kernel
  · rfl
  all_goals decide +kernel

private theorem p2748 : PathData [2,7,4,8] hexP2748 := by
  constructor
  · unfold Fits; decide
  · rfl
  · unfold WellFormed; decide +kernel
  · rfl
  all_goals decide +kernel

private def tracePath (f g : ℕ → V) (l : List ℕ) (i : ℕ) :=
  if i < 10 then f i else g (pick l i)

private theorem path_inj (p : PathData l s) (m : CleanRim G S hexH f g) :
    Set.InjOn (tracePath f g l) (↑(range s.length) : Set ℕ) := by
  rw [p.size]
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  unfold tracePath at he
  split at he <;> split at he
  · exact m.model.inj (mem_range.mpr (by assumption)) (mem_range.mpr (by assumption)) he
  · exact (m.outer_ne (p.port j hj' (by omega)) (by assumption) he.symm).elim
  · exact (m.outer_ne (p.port i hi' (by omega)) (by assumption) he).elim
  have hr := m.inj _ (p.port i hi' (by omega)) _ (p.port j hj' (by omega)) he
  have := p.fit.2 (i-10) (by rw [p.len]; omega) (j-10) (by rw [p.len]; omega) hr
  omega

private theorem path_copy (p : PathData l s) (m : CleanRim G S hexH f g)
    (hc : chain4 G (g (pick l 10)) (g (pick l 11)) (g (pick l 12)) (g (pick l 13))) :
    G.Copy s (tracePath f g l) := by
  have hc' (i : ℕ) (ha : 10 ≤ i) (hb : i < 13) :
      g (pick l (i+1)) ∈ G.nb (g (pick l i)) := by
    interval_cases i
    · exact hc.1
    · exact hc.2.1
    exact hc.2.2
  refine ⟨?_,path_inj p m,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [p.size,mem_range] at hi
    unfold tracePath
    split
    · exact m.sub (m.model.on_shore (by assumption))
    exact G.sub (m.edge _ (p.port _ hi (by omega)))
  intro i hi z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  have hj' := mem_range.mp (p.shape i hi hj)
  rw [p.size] at hi hj'
  have he := p.edge _ hi _ hj
  unfold pathEdge at he
  unfold tracePath
  split at he <;> rename_i ei <;> split at he <;> rename_i ej <;>
    simp only [ei,ej,ite_true,ite_false]
  · exact m.toSite.edge ei he
  · rw [he]
    exact m.edge _ (p.port j hj' (by omega))
  · rw [he]
    exact G.symm (m.edge _ (p.port i hi (by omega)))
  rcases he with rfl|rfl
  · exact hc' i (by omega) (by omega)
  exact G.symm (hc' j (by omega) (by omega))

private theorem path_appears (p : PathData l s) (m : CleanRim G S hexH f g)
    (h : G.High)
    (hc : chain4 G (g (pick l 10)) (g (pick l 11)) (g (pick l 12)) (g (pick l 13))) :
    G.Appears s := by
  have cp := path_copy p m hc
  let U := (range s.length).image (tracePath f g l)
  have hs : U ⊆ G.verts := cp.verts
  have hn : U.card = 14 := by rw [card_image_of_injOn cp.inj,card_range,p.size]
  have hl : U ⊂ G.verts := by
    refine ⟨hs,fun e => ?_⟩
    have := card_le_card e
    have := h.size
    omega
  have hm := h.linked _ hl (card_pos.mp (by omega))
  have := h.cubic.cross_parity hs
  suffices hd : 3*s.length ≤ G.cross U + ∑ i ∈ range s.length, (typed s i).card from
    (site_of_count h.cubic cp p.shape hd).appears
  rw [p.mass,p.size]
  omega

theorem exclude_h (h : SixStage G) (t : G.TripleStart)
    (ha : G.Avoids [hexR46,hexR47,hexR58,hexP2478,hexP2748]) : ¬ G.Appears hexH := by
  rintro ⟨S,hs,f,m⟩
  have a : Site G S hexH f := ⟨hs,m,by unfold WellFormed; decide⟩
  obtain ⟨g,b⟩ := h_clean a h ha
  rcases h_chain b h t with e|e
  · exact ha hexP2478 (by decide) (path_appears p2478 b h.toHigh e)
  exact ha hexP2748 (by decide) (path_appears p2748 b h.toHigh e)

end Chroma.Frame.Hex
end

/- HexFinish -/
section
/-! Six-cycle reduction for all possible orders. The ten-point start
is used only through its three-neighbour consequence. -/
namespace Chroma.Frame
open Short
variable {V : Type} [DecidableEq V] {G : Frame V}

theorem SixStage.no_ordinary (h : G.SixStage) (ht : G.TripleStart)
    (ha : G.Avoids [hexR46,hexR47,hexR58,hexP2478,hexP2748]) : ¬ G.OrdinarySix :=
  fun o => Hex.exclude_h h ht ha (o.h_shape ht h.no4)

theorem SixStage.no_six (h : G.SixStage) (ht : G.TripleStart)
    (ha : G.Avoids [hexR46,hexR47,hexR58,hexP2478,hexP2748])
    (hu : G.Avoids tubeList) : ¬ G.HasCircuit 6 := by
  intro hc
  obtain ⟨w,b⟩ := h.three_tubes (h.no_ordinary ht ha) hc
  obtain ⟨s,hs,hm⟩ := b.classify h
  exact hu s hs hm

theorem High.no_six (h : G.High)
    (he : G.Avoids [early5,early6,early7,early8,early9,early10])
    (h4 : ¬ G.HasCircuit 4) (ht : G.TripleStart)
    (ha : G.Avoids [hexY,hexR46,hexR47,hexR58,hexP2478,hexP2748])
    (hu : G.Avoids tubeList) : ¬ G.HasCircuit 6 := by
  have hs : G.SixStage := ⟨h,he,h4,ha _ List.mem_cons_self⟩
  exact hs.no_six ht (fun s hb => ha _ (List.mem_cons_of_mem _ hb)) hu

end Chroma.Frame
end

/- LowEnd -/
section
namespace Chroma.Frame
open Low
variable {V : Type} [DecidableEq V] {G : Frame V}

namespace Low.Tri
def a0 : List Table := []
def b0 : List (Table × Tree) := [
  (graph 20 994674930636766220857808167649773085969190596767866545983926176605113580545523410372708, readTree 6 6193507201649561711988602806814198908049),
  (graph 20 32326038824453324676646889800899486012297928088550881018560626756209502013061509925931108, readTree 11 9335861002933021113785721724257193428443336297453450890414364886488394857731859268681),
  (graph 20 995572276716195181880801727561867227866310006027351331317599045239706562939154395924580, readTree 13 16892010224115325552413986057360088602209689963847725444861580791349673350654675587402675790977),
  (graph 20 32326038824453324678372326387597126959156617062910009749220043211534842346826893781993572, readTree 10 1166988543420599716867553945136325191231214197273620376744870335747824394853655037313),
  (graph 20 994674930636094820698628968302172379777597253641088876222391653786035149487919821326436, readTree 34 1680405108623376733659243203302146658916203959700412674374116896064814247029567875045570034876439262073967128480207462410440499341684236427412196718215443415656097512407868179086085894440825827415445932943776871901523958380335874262982684338362239286816542743612655103705679350770789513366840283932008637681747028026270290480044003505562134073),
  (graph 19 28457816520745814388404483169360761134531484402688498055742110954869824787246844004, readTree 34 331706751279103052771936685697156631585161017433882264823562797698898973247226145947587486130180469481462382178335625623470597419124486093575748226685071048206789079553870348982300929891014088649633566899365107237852604517650716820154523383761287143689663939481191102451319230572961228485349862949656567449623176485340920120164029529061032782482133046420822144483528227703804485057664150128505),
  (graph 18 24975827565885022333633641407988535515526444681920722158909362319864226125285476, readTree 5 720705581969535485220364075593),
  (graph 18 24953902760658187362487842269301816639655071593455251119315888249924279650846820, readTree 13 5469110611534024281597520267351800423616663761109255064945120679479141868060796299439783216051953654915977331841),
  (graph 18 24953902760658187362487842269301816920809974217863351713102854979346058511222884, readTree 9 1158127786150183851103997528399397088604747813589248372923457337321313617853542949976523833),
  (graph 19 30379154658251121626252628860626533112735225869021723122982537670110591149592119396, readTree 78 21255666983096750549063974578607174298884463278901138310261583867846439501229024203584804594104420514061000130987670349936375333029227406210535043937354851727584628298340700455431789008202066536986283554175979073739132878607157005114277073234826055627976830887589084889214098767958461657804527866490783460920605626825883723253204519360338167965904518934965564451392987987719696032403604703922983157406727539152123676466198432992091577882450778541887680910885563759616653810223568312959440354835254428213544078111578071579440217365815798479895438514077645841377153),
  (graph 20 995636803594804030419424734766873573448787621818271870776834074353371151447580327905380, readTree 12 73937552375353785711642190139424046331923469248013243229988970179260877232337896769),
  (graph 20 995636803594804030419424734766873573448787624614325556779719880886506166038798787774564, readTree 12 20924788750554401735441424265965333544748876029410028577851910014187091383447392563152273),
  (graph 20 995636803595478965998170077580774393094071430629283718700466948565335023993188928292964, readTree 24 9639261068205504111932616412699017526670585146834216656102865225995002320719395238736071374658577166320588539764019047558707620015816425660499597009177108948687399279238104641),
  (graph 20 994676851974231551015239922535572108051559748319570106858535501243426148938304191826020, readTree 29 5069737243148798556935001854842331462200889537990209172662812205586822111208926758635291026695189708494278258034554489972928234679471087539301000859538363165571007985681106528736704170308218603154045358363881291134324446233455905875175502169751512735448234565575437078348857723434384678424684712391782883962984969164565698354839404886607548524408036326466134812489),
  (graph 18 24953216433585336961845506449823980057231057340546969753925087799535834657818724, readTree 38 20957886195344220277954504707669661404195411668668783953240594789406153017322734158923698249279225962676458553586675371625638876736168199643792715864694462890670263353869479581512986294809675394241219988601189243901804410722505122959431295508092526249228726359892242754621130469297760832554033693000481248038010276321638125416376577862769254966186990748441434077504780109454117053258816014041700863919085259045701961255284591965931044729996914444153),
  (graph 20 1056904314306064717110955049650133803200200158410134971574137741953374326887548708147529828, readTree 1 2630869107488)]
def a1 := push a0 b0
theorem p0 : batch false a0 b0 = true := by decide +kernel
def b1 : List (Table × Tree) := [
  (graph 20 994674930636094820698681624448006658370946212654930718327951101185244439855726796834916, readTree 106 198450581066570996983389408314281127719944065193520457493084340066827103795313838632385052011077520577386198653257414288033532463017999188608086714680693933789056217865550211880066481741524421120217873859453033624042227444608133088549546209719028978886492117884201246126846238271801829605838179936647548771651755492481896992333551458855320267277658522519795876478873207961703923970272178994864045272601934219410844023538502341355704401922447833242777757651501879940552362097920712389725604693381828473946912608641421797565767835536413807650515344186225862948915828232176907756304503539608256704025385975402350277077591089590514662410889543871957120823850534432082347570617931988952850601031171696851940194147732414432143149025910054483661506526284505906323882953519099197895846685259088237648659373846639077925807006428198283539520615636001630081),
  (graph 20 994674930636780369437871744451371605812057215225525444761594631330158244840446849550436, readTree 106 1422551710836151374368354829575013897577929256460181526025517998822432457167615012596315049708964041262918258021289794180531142130126490837375151788376056143772978004050663507134077428909371971326196324212615602169574427050701760551120745514215119430184300261472653370759674997661123282279269599350407747435383369052423448869869989345044209245883311541785844430613560576383707082484572173347199171034356510968808806164828600025380106823559158820571275488158053758921221702053351629981622141297123993102019655915300385933167067866922420845034162021911759694467118728529390287921825791779639421060661537078359320537839998627623778430955321300108114467077340005967055822510568303447617605937094708516844905302900302507400924022785824498995377522915498197037978888331360061866410792246064309178007534358634417825937696585),
  (graph 20 994674954894537529719917259267255592560574623670702531574082300483367550082777028593764, readTree 93 1300766935146199878961808398328165859079686689823949592903199540504652740996862678612292813483157439214816828394680961908660321369625332098990600350824346605126536796292963913112193453356164041606163695400938002818304475271883296230170664282531513544137227729284658395501778246228015572247611846610488550264162799003772495138178211978487998280579226209679569455873977432221476654024834993761452148196415256947319044695837547073370810643378728867450531636314781150836658589091583601391403762229265453747195506923545222285785738329662913177005152322557575307303176138777382058475855395752900134038658386192718693194742853081203077284487726921802025700217321330712320130776924542428196455484834546428246575411276796208969),
  (graph 19 28457816520745814441060629003639354483490498244530603615189510164160192594222352484, readTree 23 70619701280317153694111749092696095072036026872482241221163168027050686599023543438714433656081660063804450514500731272107770451920602881469622533195327098242986519473778871733624103546507304418213570273447523901860882740237182511570410113763431227027548203624957004939744962411481209)]
def a2 := push a1 b1
theorem p1 : batch false a1 b1 = true := by decide +kernel
def b2 : List (Table × Tree) := [
  (graph 18 752669782962234333800510259616913385709023450561344591742097066054488828512356, readTree 70 269695348242127821962491957370921553933980293903664309721933937451845003236943101888802884998823311903017164745383362926277491669518616417892196012400257627015091493889008361964901947499653675696689762584304893063378785063791969793793443813484357230562849136690721783330836745821041940852355015836793404107907184506810057327763904681740056746423064871515993397925211085123006318511192915217102682998152428075242388110402611451553500358238751113708811858871280591528649982077397637695922365872278609859926243820452398837265985452619150536992039796963126289701176403665271958891774994985239853603722463606231307628961863797780334406602490939715500704064723669557678772772514115446229410560474011968791239774578323371234748735680642695309623515214380288018270028956294206859377),
  (graph 19 24687741887268036432619077188311490159782791432290581670887170178770970458199525476, readTree 21 1077554886524055143584832086135769856730469957815847179774397248224102821745162334248243534741978050356880207281644727808583189430758014162496560191670237067131218481179238631452158499241623421927222051550988001594933198878892857612382447466993534390567079304141293055394532280441),
  (graph 20 932505731809690571478692781835256162274826634141397580364672925069949037374840881121380, readTree 24 7332972378729711967689006325905863254350149004739135607780645624979872210282754254337240691866843569279288226764700298079135236839082865231334096935179999513504774096520446540161546844739458036383311168419164486737150868520935649708521712863221564003731810312471368814821415260043714085944272976221287101579932977273),
  (graph 19 24687741887268036485275223022590083508741805541293728963837566764766603136267028580, readTree 25 64227276237252661203427059628064834110552394680474321929021704582228640092725935005043796142057821430843395609949438164022296336330819474535113980105990782718630274683448809317599905419993842244547818702902859947397636682343218463256025509024727030984818545095283242379385),
  (graph 20 932505731809690571478745437981090440868175593155506583511965875466535033007518948624484, readTree 28 4672839592444800592015154087288151086503114980010005011691434822076113879915898758597498457218211051939994463408318324636319786392797725055729455818937991059228457139523195257363426998073209084157977286544729335641731011852243493056286275944412279385422243961),
  (graph 19 24663541340617413329991032192121283093111269398400596045724987188037489112370219108, readTree 61 2289791453134608413026405345934277526103382793631238487537467617175698125588617657498115988691173422863063324446910115174074373011585541664019002708407587261044326400662260293262725978637706623764628194883502376542841069393859459915233613384622937782343997471850499946985678224486547288906624241082429463388686105873394418464737155171768211462425312931443721008996210333312912554330628683606490815691135182245422312854862357174294169569685575962865589539911464452234970761484126802625919233317383846114403059086356608125949837983830714730328582751188977672047583073878679356196892395209163190323709497128433971944855015182739075171445584987623948383186509381612281962832248099984749529325863045674689125889622468366509411854753045547854615867181315287734478902155268163160437657532687332040865960681087103010774013895417255043614512579143836558780462984864406724036298625540346692250632209485489350955347356017),
  (graph 17 21202919679063529584741103573175348739900576689303373465906884737439729764, readTree 19 204601427549489743210282729594063265102925127944587030945390575168073055552346902875765845889370519622208581653875160331273020575491145770006468915294291022273708952812279698121539332180904138636689599246753289800026209),
  (graph 20 808174922650031636135200764162858541032074121055021982016284128051694765717964415404132, readTree 19 47198891534629957469165753677184920419661275172546845427336060641262643165371647041820672704126709195373535474317052973564525238272577719140330599456745842622932797953838936441024075608080208104411168032683295682845053006240625428601)]
def a3 := push a2 b2
theorem p2 : batch false a2 b2 = true := by decide +kernel
theorem root : check false a3 [[2,1],[0,2],[1,0]] (readTree 152 4340360341491066488721992287473068484784189225514139921675244414813561038605023704896680464945053987367167293650572078181387128758665535545321048663113495564753163709506241181011839419362256225444519681614698272570448652160998109550298122793252482092858106153138637557387773587760356477974696849138083157241307084549783707203099811723174312638932115756418158205302039278845733129539554774903808876586965330137609722819024537868136337748680101045245510443851921931291945067157440917648651993100577799969415578115167686866254566859410950315924582099463294893373948378529516260317943091315173651000517631061175897779922685406040136578231878977187808459143067473095697652688815846068287311001069743011835559724410108189064354177161438949075372908852873286582233911423695491535732251270852708718041207271833984867311379634967080006069469558670103506000770158943777865525368632786290645073223792718455456406913075102150568171966441610029664380104516325362230477670339178665530387421742499661752939389692394894683234707829828396681255233338596184856232829140465687136156965185232494684534191472428250204840242054725157355903004401330708744880734943153704267101158622441088267270485482141320008553668919610546733988052438435668416144439072440463977893181286087575739468926348918712427009344981711501974247191637240910046350147487277988293203665041809909407451748539000374249587605759215923146541823279822997132645587760951727524223583857363515130665939953810923338560363792708336474398801047871656257830266626334419162707259784703369345527598066591761631571789716713640529972144574595579045774975161833606093422788345868621432111383749697600788179036658618245723767814524998563902247990254934676237320886185681417329051334342129167929217034026706129305933234987167313788034264205409591553) = true := by decide +kernel
end Low.Tri
open Low.Tri
theorem High.triangle_many (h : G.High) (h4 : ¬ G.HasCircuit 4) (h6 : ¬ G.HasCircuit 6)
    (hc : G.HasCircuit 3) : 22 ≤ G.verts.card := by
  by_contra hh
  obtain ⟨f,m⟩ := hc
  have r : Rules G false := ⟨h,small h hh,h4,h6,by simp⟩
  have d0 := empty G
  have d1 := r.push_done d0 p0
  have d2 := r.push_done d1 p1
  have d3 := r.push_done d2 p2
  exact r.exclude d3 root f (copy3 m)
end Chroma.Frame
end

/- Power -/
section
/-! On deleting four or more vertices, prescribe unequal colours
at any two deficient vertices, even if the remainder is disconnected. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S : Finset V} {s : Table} {f : ℕ → V}

theorem Copy.small_boundary (m : H.Copy s f) (hs : s ∈ badEight) :
    H.boundary ((range s.length).image f) ≤ 1 := by
  have hw := eight_well_formed s hs
  rw [boundary,sum_image m.inj]
  have h : ∀ i ∈ range s.length,
      3 - (H.nb (f i) ∩ (range s.length).image f).card ≤ if i = 6 then 1 else 0 := by
    intro i hi
    have hit := mem_range.mp hi
    have ht : (typed s i).image f ⊆ H.nb (f i) ∩ (range s.length).image f :=
      subset_inter (m.nb _ hit) (image_subset_image (hw _ hit))
    have he := card_le_card ht
    rw [m.card hit hw] at he
    have := (eight_sizes s hs).2 i hit
    split <;> omega
  refine (sum_le_sum h).trans ?_
  rw [sum_ite_eq']
  split <;> decide

theorem Crown.freedom (h : G.Crown) (hs : S ⊆ G.verts) (hn : 4 ≤ S.card) :
    (G.restrict (G.verts \ S)).Paired := by
  have hc := card_sdiff_add_card_eq_card hs
  have hsub : G.verts \ S ⊂ G.verts :=
    ⟨sdiff_subset,fun e => by have := card_le_card e; omega⟩
  have hp := h.least.smaller hsub
  refine ⟨hp,?_⟩
  intro x hx hdx y hy hdy hne
  by_cases ha : y ∈ (G.restrict (G.verts \ S)).nb x
  · obtain ⟨c,hc⟩ := hp
    exact ⟨c,hc,hc.1 ha⟩
  obtain ⟨H,e⟩ := Adds.exists_of_free hx hy hne ha (by omega) (by omega)
  have hg : H.verts = G.verts \ S := e.verts.trans (G.restrict_verts sdiff_subset)
  have clear : H.Clear := by
    intro s ht f m
    let T := (range s.length).image f
    have ht' : T ⊆ G.verts \ S := hg ▸ m.verts
    have hv := ht'.trans sdiff_subset
    have hu : S ⊆ G.verts \ T := fun _ hx => mem_sdiff.mpr
      ⟨hs hx,fun ht => (mem_sdiff.mp (ht' ht)).2 hx⟩
    have lo := h.three T hv (by rw [show T.card = s.length from m.size]; exact (eight_sizes s ht).1)
      (hn.trans (card_le_card hu))
    rw [← h.cubic.boundary hv,← G.boundary_restrict ht',e.boundary_cost] at lo
    have up : H.boundary T ≤ 1 := m.small_boundary ht
    split at lo <;> omega
  obtain ⟨c,hc⟩ := h.least.less H (by rw [hg]; omega) clear
  exact ⟨c,e.restriction hc,hc.1 e.edge⟩

end Chroma.Frame
end
