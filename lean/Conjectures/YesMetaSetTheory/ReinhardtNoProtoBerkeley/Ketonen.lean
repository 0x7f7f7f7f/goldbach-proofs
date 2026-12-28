import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.KetonenBase
import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Rank

namespace Bk
noncomputable section

variable {V : Type} [ZF V]

def fRel (a D f g : V) : Prop := less a f g ∈ D

def fRank (h a D f : V) : V := app (rank (funcs a h) (fRel a D)) f

def KW (h a : V) : V :=
  sep (pow (pow a)) (fun D => Ultra a D ∧ WFOn (funcs a h) (fRel a D) ∧
    (a ∈ h → ∀ f : V, f ∈ funcs a h → fRank h a D f ∈ h))

section Definability
variable {Γ : Ctx V} {a h D e f g : Γ.I → V}

theorem fRel_df (da : DT Γ a) (dD : DT Γ D) (df : DT Γ f) (dg : DT Γ g) :
    DP Γ (fun i => fRel (a i) (D i) (f i) (g i)) := by
  unfold fRel
  exact (DP.mem (less_df da df dg) dD)

theorem fRank_df (dh : DT Γ h) (da : DT Γ a) (dD : DT Γ D) (df : DT Γ f) :
    DT Γ (fun i => fRank (h i) (a i) (D i) (f i)) := by
  unfold fRank
  exact (app_df (rank_df (funcs_df da dh) (fRel_df (DT.old (DT.old da)) (DT.old (DT.old dD)) (DT.old DT.last) DT.last)) df)

theorem KW_df (dh : DT Γ h) (da : DT Γ a) :
    DT Γ (fun i => KW (h i) (a i)) := by
  unfold KW
  exact (sep_df (pow_df (pow_df da)) (DP.and (Ultra_df (DT.old da) DT.last) (DP.and (WFOn_df (funcs_df (DT.old da) (DT.old dh)) (fRel_df (DT.old (DT.old (DT.old da))) (DT.old (DT.old DT.last)) (DT.old DT.last) DT.last)) (DP.imp (DP.mem (DT.old da) (DT.old dh)) (DP.all (DP.imp (DP.mem DT.last (funcs_df (DT.old (DT.old da)) (DT.old (DT.old dh)))) (DP.mem (fRank_df (DT.old (DT.old dh)) (DT.old (DT.old da)) (DT.old DT.last) DT.last) (DT.old (DT.old dh)))))))))

end Definability

variable {a h D E C A B w v x y f g e p : V}

theorem mem_KW : D ∈ KW h a ↔ Ultra a D ∧ WFOn (funcs a h) (fRel a D) ∧
    (a ∈ h → ∀ f : V, f ∈ funcs a h → fRank h a D f ∈ h) := by
  have d : D₁ (fun D => Ultra a D ∧ WFOn (funcs a h) (fRel a D) ∧
      (a ∈ h → ∀ f : V, f ∈ funcs a h → fRank h a D f ∈ h)) := by exact (fun {Γ} {x} a_1 => DP.and (Ultra_df (DT.par a) a_1) (DP.and (WFOn_df (DT.par (funcs a h)) (fRel_df (DT.par a) (DT.old (DT.old a_1)) (DT.old DT.last) DT.last)) (DP.imp (DP.mem (DT.par a) (DT.par h)) (DP.all (DP.imp (DP.mem DT.last (DT.par (funcs a h))) (DP.mem (fRank_df (DT.par h) (DT.par a) (DT.old a_1) DT.last) (DT.par h)))))))
  unfold KW
  rw [mem_sep d]
  exact ⟨fun t => t.2, fun t => ⟨mem_pow.mpr t.1.subset, t⟩⟩

theorem ultra_of_mem_KW (hD : D ∈ KW h a) : Ultra a D := (mem_KW.mp hD).1

theorem KW_sub (h a : V) : KW h a ⊆ pow (pow a) :=
  fun _ hu => mem_pow.mpr (ultra_of_mem_KW hu).subset

theorem fWF (hD : D ∈ KW h a) : WFOn (funcs a h) (fRel a D) :=
  (mem_KW.mp hD).2.1

theorem fRank_bound (hD : D ∈ KW h a) (ha : a ∈ h) (hf : f ∈ funcs a h) :
    fRank h a D f ∈ h := (mem_KW.mp hD).2.2 ha f hf

theorem fRel_def (a D : V) : D₂ (fRel a D) := by exact (fun {Γ} {x y} a_1 a_2 => fRel_df (DT.par a) (DT.par D) a_1 a_2)

theorem fRank_ord (hD : D ∈ KW h a) (hf : f ∈ funcs a h) :
    Ord (fRank h a D f) := (fWF hD).rankOrd (fRel_def a D) hf

theorem fRank_lt (hD : D ∈ KW h a) (hf : f ∈ funcs a h) (hg : g ∈ funcs a h)
    (hlt : fRel a D f g) : fRank h a D f ∈ fRank h a D g :=
  (fWF hD).rank_lt (fRel_def a D) hf hg hlt

theorem mem_KW_of_measure (hu : Ultra a D)
    (m : V → V) (dm : T₁ m)
    (om : ∀ f, f ∈ funcs a h → Ord (m f))
    (sm : ∀ f, f ∈ funcs a h → ∀ g, g ∈ funcs a h → fRel a D f g → m f ∈ m g)
    (oh : a ∈ h → Ord h)
    (bm : a ∈ h → ∀ f, f ∈ funcs a h → m f ∈ h) : D ∈ KW h a := by
  have hw := WFOn.of_measure (funcs a h) (fRel a D) m dm om sm
  refine mem_KW.mpr ⟨hu, hw, ?_⟩
  intro ha f hf
  exact (oh ha).subset_mem (hw.rankOrd (fRel_def a D) hf) (bm ha f hf)
    (hw.rank_le (fRel_def a D) m dm om sm hf)

theorem trace_mem_KW (laws : TraceLaws e h a) (hi : x ∈ app e a)
    (small : a ∈ h → app e h = h) : trace e a x ∈ KW h a := by
  have hu := trace_ultra laws hi
  obtain ⟨oo, _, _, hf, hc⟩ := laws
  have hm : ∀ f, f ∈ funcs a h → app (app e f) x ∈ app e h :=
    fun f hF => (hf f (mem_funcs.mp hF)).app hi
  refine mem_KW_of_measure hu (fun f => app (app e f) x) (by exact (fun {Γ} {x_1} a => app_df (app_df (DT.par e) a) (DT.par x)))
    (fun f hF => oo.mem (hm f hF)) ?_ (fun ha => (small ha) ▸ oo) ?_
  · intro f hF g hG hfg
    have t := (mem_trace.mp hfg).2
    rw [hc f g (mem_funcs.mp hF) (mem_funcs.mp hG)] at t
    exact (mem_less.mp t).2
  · intro ha f hF
    exact (small ha) ▸ hm f hF

def kValid (h a w : V) := sep a (fun x => app w x ∈ KW h x)

def kPull (a w A : V) := sep a (fun x => cap A x ∈ app w x)

def kSum (a E w : V) := sep (pow a) (fun A => kPull a w A ∈ E)

def KRel (h a D E : V) : Prop :=
  ∃ w : V, kValid h a w ∈ E ∧ D = kSum a E w

def kRank (h a : V) := rank (KW h a) (KRel h a)

section Definability
variable {Γ : Ctx V} {h a w A D E : Γ.I → V}

theorem kValid_df (dh : DT Γ h) (da : DT Γ a) (dw : DT Γ w) :
    DT Γ (fun i => kValid (h i) (a i) (w i)) := by
  unfold kValid
  exact (sep_df da (DP.mem (app_df (DT.old dw) DT.last) (KW_df (DT.old dh) DT.last)))

theorem kPull_df (da : DT Γ a) (dw : DT Γ w) (dA : DT Γ A) :
    DT Γ (fun i => kPull (a i) (w i) (A i)) := by
  unfold kPull
  exact (sep_df da (DP.mem (cap_df (DT.old dA) DT.last) (app_df (DT.old dw) DT.last)))

theorem kSum_df (da : DT Γ a) (dE : DT Γ E) (dw : DT Γ w) :
    DT Γ (fun i => kSum (a i) (E i) (w i)) := by
  unfold kSum
  exact (sep_df (pow_df da) (DP.mem (kPull_df (DT.old da) (DT.old dw) DT.last) (DT.old dE)))

theorem KRel_df (dh : DT Γ h) (da : DT Γ a) (dD : DT Γ D) (dE : DT Γ E) :
    DP Γ (fun i => KRel (h i) (a i) (D i) (E i)) := by
  unfold KRel
  exact (DP.ex (DP.and (DP.mem (kValid_df (DT.old dh) (DT.old da) DT.last) (DT.old dE)) (DP.eq (DT.old dD) (kSum_df (DT.old da) (DT.old dE) DT.last))))

theorem kRank_df (dh : DT Γ h) (da : DT Γ a) :
    DT Γ (fun i => kRank (h i) (a i)) := by
  unfold kRank
  exact (rank_df (KW_df dh da) (KRel_df (DT.old (DT.old dh)) (DT.old (DT.old da)) (DT.old DT.last) DT.last))

end Definability

theorem KRel_def (h a : V) : D₂ (KRel h a) := by exact (fun {Γ} {x y} a_1 a_2 => KRel_df (DT.par h) (DT.par a) a_1 a_2)

theorem mem_kValid : x ∈ kValid h a w ↔ x ∈ a ∧ app w x ∈ KW h x := by
  unfold kValid
  apply mem_sep
  exact (fun {Γ} {x} a => DP.mem (app_df (DT.par w) a) (KW_df (DT.par h) a))

theorem mem_kPull : x ∈ kPull a w A ↔ x ∈ a ∧ cap A x ∈ app w x := by
  unfold kPull
  apply mem_sep
  exact (fun {Γ} {x} a => DP.mem (cap_df (DT.par A) a) (app_df (DT.par w) a))

theorem mem_kSum : A ∈ kSum a E w ↔ A ⊆ a ∧ kPull a w A ∈ E := by
  have d : D₁ (fun A => kPull a w A ∈ E) := by exact (fun {Γ} {x} a_1 => DP.mem (kPull_df (DT.par a) (DT.par w) a_1) (DT.par E))
  unfold kSum
  rw [mem_sep d, mem_pow]

theorem kPull_sub (a w A : V) : kPull a w A ⊆ a := fun _ hz => (mem_kPull.mp hz).1

theorem kValid_sub (h a w : V) : kValid h a w ⊆ a := fun _ hz => (mem_kValid.mp hz).1

private theorem cap_left (a b : V) : cap a b ⊆ a :=
  fun _ hz => (mem_cap.mp hz).1

private theorem cap_right (a b : V) : cap a b ⊆ b :=
  fun _ hz => (mem_cap.mp hz).2

private theorem cap_sub_right (hx : x ⊆ a) : cap a x = x := by
  apply ext
  intro z
  exact ⟨fun h => (mem_cap.mp h).2, fun h => mem_cap.mpr ⟨hx z h, h⟩⟩

private theorem cap_meet (A B x : V) : cap (cap A B) x = cap (cap A x) (cap B x) := by
  apply ext
  intro z
  simp only [mem_cap]
  exact ⟨fun t => ⟨⟨t.1.1, t.2⟩, ⟨t.1.2, t.2⟩⟩,
         fun t => ⟨⟨t.1.1, t.2.1⟩, t.1.2⟩⟩

private theorem cap_diff (hx : x ⊆ a) (A : V) :
    cap (diff a A) x = diff x (cap A x) := by
  apply ext
  intro z
  simp only [mem_diff, mem_cap]
  exact ⟨fun t => ⟨t.2, fun u => t.1.2 u.1⟩,
         fun t => ⟨⟨hx z t.1, fun u => t.2 ⟨u, t.1⟩⟩, t.1⟩⟩

theorem kSum_ultra (oa : Ord a) (u : Ultra a E) (hw : kValid h a w ∈ E) :
    Ultra a (kSum a E w) := by
  refine ⟨fun _ ht => mem_pow.mpr (mem_kSum.mp ht).1,
    mem_kSum.mpr ⟨fun _ hz => hz, ?_⟩, ?_, ?_⟩
  · refine u.mono hw ?_ (kPull_sub _ _ _)
    intro x hx
    obtain ⟨hxa,hxw⟩ := mem_kValid.mp hx
    refine mem_kPull.mpr ⟨hxa, ?_⟩
    rw [cap_sub_right (oa.mem_subset hxa)]
    exact (ultra_of_mem_KW hxw).full
  · intro A B hA hB
    have hab : cap A B ⊆ a := fun z hz => hA z (mem_cap.mp hz).1
    have hsub : cap (kPull a w A) (kPull a w B) ⊆ a :=
      fun z hz => kPull_sub _ _ _ z (mem_cap.mp hz).1
    have he : kPull a w (cap A B) ∈ E ↔ cap (kPull a w A) (kPull a w B) ∈ E := by
      apply u.iff_of_agree hw (kPull_sub _ _ _) hsub
      intro x hx
      obtain ⟨hxa,hxw⟩ := mem_kValid.mp hx
      have hf := ultra_of_mem_KW hxw
      rw [mem_kPull, cap_meet, hf.cap_iff (cap_right _ _) (cap_right _ _)]
      simp only [mem_cap, mem_kPull, hxa, true_and]
    rw [mem_kSum, mem_kSum, mem_kSum, he, u.cap_iff (kPull_sub _ _ _) (kPull_sub _ _ _)]
    exact ⟨fun t => ⟨⟨hA, t.2.1⟩, ⟨hB, t.2.2⟩⟩, fun t => ⟨hab, t.1.2, t.2.2⟩⟩
  · intro A hA
    have hda : diff a A ⊆ a := fun _ hz => (mem_diff.mp hz).1
    have hsub : diff a (kPull a w A) ⊆ a := fun _ hz => (mem_diff.mp hz).1
    have he : kPull a w (diff a A) ∈ E ↔ diff a (kPull a w A) ∈ E := by
      apply u.iff_of_agree hw (kPull_sub _ _ _) hsub
      intro x hx
      obtain ⟨hxa,hxw⟩ := mem_kValid.mp hx
      have hf := ultra_of_mem_KW hxw
      rw [mem_kPull, cap_diff (oa.mem_subset hxa), hf.diff_iff (cap_right _ _)]
      simp only [mem_diff, mem_kPull, hxa, true_and]
    rw [mem_kSum, mem_kSum, he, u.diff_iff (kPull_sub _ _ _)]
    exact ⟨fun t v => t.2 v.2, fun t => ⟨hda, fun y => t ⟨hA, y⟩⟩⟩

def kBoundedGraph (h a : V) (F : V → V) : V :=
  graph a (fun x => ifSet (F x ∈ h) (F x) x)

theorem kBoundedGraph_df {Γ : Ctx V} {H A : Γ.I → V} {F : Γ.I → V → V}
    (dH : DT Γ H) (dA : DT Γ A)
    (dF : DT Γ.more (fun i => F i.1 i.2)) :
    DT Γ (fun i => kBoundedGraph (H i) (A i) (F i)) := by
  unfold kBoundedGraph
  apply graph_df dA
  exact ifSet_df (.mem dF dH.old) dF DT.last

theorem kBoundedGraph_mem {F : V → V} (sub : a ⊆ h) (d : T₁ F) :
    kBoundedGraph h a F ∈ funcs a h := by
  unfold kBoundedGraph
  apply mem_funcs.mpr
  apply isFun_graph (by exact (fun {Γ} {x} a => ifSet_df (DP.mem (d a) (DT.par h)) (d a) a))
  intro x hx
  by_cases hxF : F x ∈ h
  · rw [ifSet_pos hxF]
    exact hxF
  · rw [ifSet_neg hxF]
    exact sub x hx

theorem app_kBoundedGraph {F : V → V} (d : T₁ F) (hx : x ∈ a) (hF : F x ∈ h) :
    app (kBoundedGraph h a F) x = F x := by
  unfold kBoundedGraph
  rw [app_graph (by exact (fun {Γ} {x} a => ifSet_df (DP.mem (d a) (DT.par h)) (d a) a)) hx, ifSet_pos hF]

private theorem restrict_mem (hxa : x ⊆ a) (hf : f ∈ funcs a h) :
    graph x (app f) ∈ funcs x h :=
  mem_funcs.mpr (isFun_graph (by exact (fun {Γ} {x} a => app_df (DT.par f) a))
    (fun z hz => (mem_funcs.mp hf).app (hxa z hz)))

private theorem restrict_less (hxa : x ⊆ a) (f g : V) :
    less x (graph x (app f)) (graph x (app g)) = cap (less a f g) x := by
  apply ext
  intro z
  rw [mem_less, mem_cap, mem_less]
  constructor
  · rintro ⟨hx, hfg⟩
    rw [app_graph (by exact (fun {Γ} {x} a => app_df (DT.par g) a)) hx, app_graph (by exact (fun {Γ} {x} a => app_df (DT.par f) a)) hx] at hfg
    exact ⟨⟨hxa z hx, hfg⟩, hx⟩
  · rintro ⟨⟨_, hfg⟩, hx⟩
    rw [app_graph (by exact (fun {Γ} {x} a => app_df (DT.par g) a)) hx, app_graph (by exact (fun {Γ} {x} a => app_df (DT.par f) a)) hx]
    exact ⟨hx, hfg⟩

def kProject (h a w f : V) : V :=
  kBoundedGraph h a (fun x => fRank h x (app w x) (graph x (app f)))

theorem kProject_df {Γ : Ctx V} {H A W F : Γ.I → V}
    (dH : DT Γ H) (dA : DT Γ A) (dW : DT Γ W) (dF : DT Γ F) :
    DT Γ (fun i => kProject (H i) (A i) (W i) (F i)) := by
  unfold kProject
  exact (kBoundedGraph_df dH dA (fRank_df (DT.old dH) DT.last (app_df (DT.old dW) DT.last) (graph_df DT.last (app_df (DT.old (DT.old dF)) DT.last))))

theorem kProject_mem (sub : a ⊆ h) (w f : V) : kProject h a w f ∈ funcs a h :=
  kBoundedGraph_mem sub (by exact (fun {Γ} {x} a => fRank_df (DT.par h) a (app_df (DT.par w) a) (graph_df a (app_df (DT.par f) DT.last))))

theorem app_kProject (oa : Ord a) (sub : a ⊆ h) (hx : x ∈ kValid h a w)
    (hf : f ∈ funcs a h) :
    app (kProject h a w f) x = fRank h x (app w x) (graph x (app f)) := by
  obtain ⟨hxa,hxw⟩ := mem_kValid.mp hx
  unfold kProject
  apply app_kBoundedGraph (by exact (fun {Γ} {x} a => fRank_df (DT.par h) a (app_df (DT.par w) a) (graph_df a (app_df (DT.par f) DT.last)))) hxa
  exact fRank_bound hxw (sub x hxa) (restrict_mem (oa.mem_subset hxa) hf)

theorem kProject_lt (oa : Ord a) (sub : a ⊆ h) (u : Ultra a E)
    (hw : kValid h a w ∈ E) (hf : f ∈ funcs a h) (hg : g ∈ funcs a h)
    (hlt : fRel a (kSum a E w) f g) :
    fRel a E (kProject h a w f) (kProject h a w g) := by
  have hbig := u.cap_mem hw (mem_kSum.mp hlt).2
  unfold fRel
  refine u.mono hbig ?_ (fun _ hz => (mem_less.mp hz).1)
  intro x hx
  obtain ⟨hv, hp⟩ := mem_cap.mp hx
  obtain ⟨hxa,hl⟩ := mem_kPull.mp hp
  have hsub := oa.mem_subset hxa
  refine mem_less.mpr ⟨hxa, ?_⟩
  rw [app_kProject oa sub hv hf, app_kProject oa sub hv hg]
  apply fRank_lt (mem_kValid.mp hv).2 (restrict_mem hsub hf) (restrict_mem hsub hg)
  unfold fRel
  rw [restrict_less hsub]
  exact hl

theorem kSum_mem_KW (ho : Ord h) (oa : Ord a) (sub : a ⊆ h)
    (hE : E ∈ KW h a) (hw : kValid h a w ∈ E) : kSum a E w ∈ KW h a := by
  have u := ultra_of_mem_KW hE
  refine mem_KW_of_measure (kSum_ultra oa u hw)
    (fun f => fRank h a E (kProject h a w f)) (by exact (fun {Γ} {x} a_1 => fRank_df (DT.par h) (DT.par a) (DT.par E) (kProject_df (DT.par h) (DT.par a) (DT.par w) a_1)))
    (fun f _ => fRank_ord hE (kProject_mem sub w f)) ?_ (fun _ => ho)
    (fun ha f _ => fRank_bound hE ha (kProject_mem sub w f))
  intro f hf g hg hfg
  exact fRank_lt hE (kProject_mem sub w f) (kProject_mem sub w g)
    (kProject_lt oa sub u hw hf hg hfg)

def kCompose (a w v : V) : V :=
  graph a (fun x => kSum x (app w x) v)

theorem kCompose_df {Γ : Ctx V} {A W Y : Γ.I → V}
    (dA : DT Γ A) (dW : DT Γ W) (dY : DT Γ Y) :
    DT Γ (fun i => kCompose (A i) (W i) (Y i)) := by
  unfold kCompose
  exact (graph_df dA (kSum_df DT.last (app_df (DT.old dW) DT.last) (DT.old dY)))

theorem app_kCompose (hx : x ∈ a) (w v : V) :
    app (kCompose a w v) x = kSum x (app w x) v :=
  app_graph (by exact (fun {Γ} {x} a => kSum_df a (app_df (DT.par w) a) (DT.par v))) hx

private theorem cap_nested (A : V) (hyx : y ⊆ x) : cap (cap A x) y = cap A y := by
  apply ext
  intro z
  simp only [mem_cap]
  exact ⟨fun t => ⟨t.1.1, t.2⟩, fun t => ⟨⟨t.1, hyx z t.2⟩, t.2⟩⟩

theorem kValid_trim (hxa : x ⊆ a) (h v : V) :
    kValid h x v = cap (kValid h a v) x := by
  apply ext
  intro z
  simp only [mem_kValid, mem_cap]
  exact ⟨fun t => ⟨⟨hxa z t.1, t.2⟩, t.1⟩, fun t => ⟨t.2, t.1.2⟩⟩

theorem kPull_trim (ox : Ord x) (hxa : x ⊆ a) (v A : V) :
    kPull x v (cap A x) = cap (kPull a v A) x := by
  apply ext
  intro z
  simp only [mem_kPull, mem_cap]
  constructor
  · rintro ⟨hz, hw⟩
    rw [cap_nested A (ox.mem_subset hz)] at hw
    exact ⟨⟨hxa z hz, hw⟩, hz⟩
  · rintro ⟨⟨_, hw⟩, hz⟩
    rw [cap_nested A (ox.mem_subset hz)]
    exact ⟨hz, hw⟩

theorem kPull_compose (oa : Ord a) (w v A : V) :
    kPull a (kCompose a w v) A = kPull a w (kPull a v A) := by
  apply ext
  intro x
  rw [mem_kPull, mem_kPull]
  constructor
  · rintro ⟨hx, ht⟩
    rw [app_kCompose hx, mem_kSum, kPull_trim (oa.mem hx) (oa.mem_subset hx)] at ht
    exact ⟨hx, ht.2⟩
  · rintro ⟨hx, ht⟩
    rw [app_kCompose hx, mem_kSum, kPull_trim (oa.mem hx) (oa.mem_subset hx)]
    exact ⟨hx, cap_right _ _, ht⟩

theorem kSum_compose (oa : Ord a) (E w v : V) :
    kSum a E (kCompose a w v) = kSum a (kSum a E w) v := by
  apply ext
  intro A
  rw [mem_kSum, mem_kSum, kPull_compose oa, mem_kSum]
  exact ⟨fun t => ⟨t.1, kPull_sub _ _ _, t.2⟩, fun t => ⟨t.1, t.2.2⟩⟩

theorem kCompose_point (ho : Ord h) (oa : Ord a) (sub : a ⊆ h)
    (hw : x ∈ kValid h a w) (hv : x ∈ kPull a w (kValid h a v)) :
    app (kCompose a w v) x ∈ KW h x ∧
      KRel h x (app (kCompose a w v) x) (app w x) := by
  obtain ⟨hx, hu⟩ := mem_kValid.mp hw
  have hvx : kValid h x v ∈ app w x := by
    rw [kValid_trim (oa.mem_subset hx)]
    exact (mem_kPull.mp hv).2
  rw [app_kCompose hx]
  exact ⟨kSum_mem_KW ho (oa.mem hx) (ho.mem_subset (sub x hx)) hu hvx,
    ⟨v, hvx, rfl⟩⟩

theorem kCompose_valid (ho : Ord h) (oa : Ord a) (sub : a ⊆ h)
    (u : Ultra a E) (hw : kValid h a w ∈ E) (hv : kValid h a v ∈ kSum a E w) :
    kValid h a (kCompose a w v) ∈ E := by
  refine u.mono (u.cap_mem hw (mem_kSum.mp hv).2) ?_ (kValid_sub _ _ _)
  intro x hx
  obtain ⟨hwx, hvx⟩ := mem_cap.mp hx
  exact mem_kValid.mpr ⟨(mem_kValid.mp hwx).1,
    (kCompose_point ho oa sub hwx hvx).1⟩

def KSmall (h : V) : Prop :=
  ∀ a, a ∈ h → WFOn (KW h a) (KRel h a) →
    ∀ D, D ∈ KW h a → app (kRank h a) D ∈ h

theorem KSmall_df {Γ : Ctx V} {H : Γ.I → V} (dH : DT Γ H) :
    DP Γ (fun i => KSmall (H i)) := by
  unfold KSmall
  exact (DP.all (DP.imp (DP.mem DT.last (DT.old dH)) (DP.imp (WFOn_df (KW_df (DT.old dH) DT.last) (KRel_df (DT.old (DT.old (DT.old dH))) (DT.old (DT.old DT.last)) (DT.old DT.last) DT.last)) (DP.all (DP.imp (DP.mem DT.last (KW_df (DT.old (DT.old dH)) (DT.old DT.last))) (DP.mem (app_df (kRank_df (DT.old (DT.old dH)) (DT.old DT.last)) DT.last) (DT.old (DT.old dH))))))))

def kScore (h a w : V) :=
  kBoundedGraph h a (fun x => app (kRank h x) (app w x))

theorem kScore_df {Γ : Ctx V} {H A W : Γ.I → V}
    (dH : DT Γ H) (dA : DT Γ A) (dW : DT Γ W) :
    DT Γ (fun i => kScore (H i) (A i) (W i)) := by
  unfold kScore
  exact (kBoundedGraph_df dH dA (app_df (kRank_df (DT.old dH) DT.last) (app_df (DT.old dW) DT.last)))

theorem kScore_mem (sub : a ⊆ h) (w : V) : kScore h a w ∈ funcs a h :=
  kBoundedGraph_mem sub (by exact (fun {Γ} {x} a => app_df (kRank_df (DT.par h) a) (app_df (DT.par w) a)))

theorem app_kScore (sub : a ⊆ h) (sm : KSmall h)
    (ih : ∀ x, x ∈ a → WFOn (KW h x) (KRel h x)) (hx : x ∈ kValid h a w) :
    app (kScore h a w) x = app (kRank h x) (app w x) := by
  obtain ⟨hxa, hw⟩ := mem_kValid.mp hx
  unfold kScore
  apply app_kBoundedGraph (by exact (fun {Γ} {x} a => app_df (kRank_df (DT.par h) a) (app_df (DT.par w) a))) hxa
  exact sm x (sub x hxa) (ih x hxa) _ hw

theorem kScore_lt (ho : Ord h) (oa : Ord a) (sub : a ⊆ h) (sm : KSmall h)
    (ih : ∀ x, x ∈ a → WFOn (KW h x) (KRel h x))
    (u : Ultra a E) (hw : kValid h a w ∈ E) (hv : kValid h a v ∈ kSum a E w) :
    fRel a E (kScore h a (kCompose a w v)) (kScore h a w) := by
  unfold fRel
  refine u.mono (u.cap_mem hw (mem_kSum.mp hv).2) ?_ (fun _ hz => (mem_less.mp hz).1)
  intro x hx
  obtain ⟨hwx, hvx⟩ := mem_cap.mp hx
  obtain ⟨hxa, hkw⟩ := mem_kValid.mp hwx
  obtain ⟨hkc, hkrel⟩ := kCompose_point ho oa sub hwx hvx
  have hcx : x ∈ kValid h a (kCompose a w v) := mem_kValid.mpr ⟨hxa, hkc⟩
  refine mem_less.mpr ⟨hxa, ?_⟩
  rw [app_kScore sub sm ih hcx, app_kScore sub sm ih hwx]
  exact (ih x hxa).rank_lt (KRel_def h x) hkc hkw hkrel

theorem kWF_step (ho : Ord h) (oa : Ord a) (sub : a ⊆ h) (sm : KSmall h)
    (ih : ∀ x, x ∈ a → WFOn (KW h x) (KRel h x)) :
    WFOn (KW h a) (KRel h a) := by
  intro Y hy hn
  obtain ⟨E, hEY⟩ := exists_mem hn
  have hE := hy _ hEY
  have u := ultra_of_mem_KW hE
  by_cases hb : ∃ D : V, D ∈ Y ∧ KRel h a D E
  · obtain ⟨D, hDY, w₀, hw₀, rfl⟩ := hb
    let P := fun f : V => ∃ w : V, kValid h a w ∈ E ∧ kSum a E w ∈ Y ∧ f = kScore h a w
    have dp : D₁ P := by
      unfold P
      exact (fun {Γ} {x} a_1 => DP.ex (DP.and (DP.mem (kValid_df (DT.par h) (DT.par a) DT.last) (DT.par E)) (DP.and (DP.mem (kSum_df (DT.par a) (DT.par E) DT.last) (DT.par Y)) (DP.eq (DT.old a_1) (kScore_df (DT.par h) (DT.par a) DT.last)))))
    have hinit : kScore h a w₀ ∈ sep (funcs a h) P :=
      (mem_sep dp).mpr ⟨kScore_mem sub _, w₀, hw₀, hDY, rfl⟩
    obtain ⟨f, hf, hmin⟩ := fWF hE (sep (funcs a h) P)
      (fun _ hz => ((mem_sep dp).mp hz).1) (neEmpty_of_mem hinit)
    obtain ⟨w, hw, hD, rfl⟩ := ((mem_sep dp).mp hf).2
    refine ⟨kSum a E w, hD, ?_⟩
    rintro C hC ⟨v, hv, rfl⟩
    have hc : kSum a E (kCompose a w v) ∈ Y := by
      rw [kSum_compose oa]
      exact hC
    have hs : kScore h a (kCompose a w v) ∈ sep (funcs a h) P :=
      (mem_sep dp).mpr ⟨kScore_mem sub _, kCompose a w v,
        kCompose_valid ho oa sub u hw hv, hc, rfl⟩
    exact hmin _ hs (kScore_lt ho oa sub sm ih u hw hv)
  · exact ⟨E, hEY, fun D hd hde => hb ⟨D, hd, hde⟩⟩

theorem kWF_lower (ho : Ord h) (sm : KSmall h) :
    ∀ a, a ∈ h → WFOn (KW h a) (KRel h a) :=
  ho.induction (fun a => WFOn (KW h a) (KRel h a)) (by exact (fun {Γ} {x} a => WFOn_df (KW_df (DT.par h) a) (KRel_df (DT.par h) (DT.old (DT.old a)) (DT.old DT.last) DT.last)))
    (fun _ ha => kWF_step ho (ho.mem ha) (ho.mem_subset ha) sm)

theorem kWF (ho : Ord h)
    (small : ∀ a, a ∈ h → WFOn (KW h a) (KRel h a) →
      ∀ D, D ∈ KW h a → app (kRank h a) D ∈ h) :
    WFOn (KW h h) (KRel h h) :=
  kWF_step ho ho (fun _ hx => hx) small (kWF_lower ho small)

theorem movedSet_KRel (ho : Ord h) (laws : MoveLaws p h D)
    (hD : D ∈ KW h h) (hpD : app p D ∈ KW h h)
    (hm : movedSet p h ∈ app p D) : KRel h h D (app p D) := by
  obtain ⟨hfix, _, _, himage, htrace, hcap, hd⟩ := laws
  have u := ultra_of_mem_KW hpD
  let w := graph h (fun x => trace p x x)
  have hw : ∀ x, x ∈ h → app w x = trace p x x :=
    fun _ hx => app_graph (by exact (fun {Γ} {x} a => trace_df (DT.par p) a a)) hx
  have hv : kValid h h w ∈ app p D := by
    refine u.mono hm ?_ (kValid_sub _ _ _)
    intro x hx
    obtain ⟨hxh, hmoved⟩ := mem_movedSet.mp hx
    rw [mem_kValid, hw x hxh]
    exact ⟨hxh, trace_mem_KW (htrace x hxh) hmoved (fun _ => hfix)⟩
  refine ⟨w, hv, ?_⟩
  apply (ultra_of_mem_KW hD).ext_iff (kSum_ultra ho u hv)
  intro A hA
  have he : kPull h w A ∈ app p D ↔ app p A ∈ app p D := by
    refine u.iff_of_agree hm (kPull_sub _ _ _) (himage A hA) ?_
    intro x hx
    obtain ⟨hxh, hmoved⟩ := mem_movedSet.mp hx
    rw [mem_kPull, hw x hxh, mem_trace, hcap A hA x hxh, mem_cap]
    exact ⟨fun z => z.2.2.1, fun z => ⟨hxh, cap_right _ _, z, hmoved⟩⟩
  rw [mem_kSum, he, hd A hA]
  exact ⟨fun h => ⟨hA, h⟩, And.right⟩

theorem movedSet_mem_of_ne (laws : MoveLaws p h D)
    (hD : D ∈ KW h h) (hpD : app p D ∈ KW h h)
    (hne : app p D ≠ D) : movedSet p h ∈ app p D := by
  obtain ⟨_, hmono, hpoint, himage, _, _, hd⟩ := laws
  have u := ultra_of_mem_KW hpD
  apply Classical.byContradiction
  intro hn
  have hz := (u.diff_iff (movedSet_sub p h)).mpr hn
  apply hne
  apply u.ext_iff (ultra_of_mem_KW hD)
  intro A hA
  refine Iff.trans ?_ (hd A hA).symm
  refine u.iff_of_agree hz hA (himage A hA) ?_
  intro x hx
  obtain ⟨hxh, hnot⟩ := mem_diff.mp hx
  have heq := (hmono x hxh).resolve_right (fun hlt => hnot (mem_movedSet.mpr ⟨hxh,hlt⟩))
  have hh := hpoint A hA x hxh
  rw [← heq] at hh
  exact hh

theorem moved_KRel (ho : Ord h) (laws : MoveLaws p h D)
    (hD : D ∈ KW h h) (hpD : app p D ∈ KW h h)
    (hne : app p D ≠ D) : KRel h h D (app p D) :=
  movedSet_KRel ho laws hD hpD (movedSet_mem_of_ne laws hD hpD hne)

theorem KSmall.of_no_surj (ho : Ord h)
    (hno : ∀ a, a ∈ h → ∀ s : V, s ⊆ pow (pow a) → ∀ g : V, IsFun g s h →
      ¬ ∀ y, y ∈ h → ∃ x, x ∈ s ∧ app g x = y) : KSmall h := by
  intro a ha wf D hD
  exact wf.rank_bound (KRel_def h a) ho
    (fun s hs => hno a ha s (fun x hx => KW_sub h a x (hs x hx))) hD

theorem kRank_isFun {L : V} (wf : WFOn (KW h h) (KRel h h)) (ol : Ord L)
    (hno : ∀ s : V, s ⊆ pow (pow h) → ∀ g : V, IsFun g s L →
      ¬ ∀ y, y ∈ L → ∃ x, x ∈ s ∧ app g x = y) :
    IsFun (kRank h h) (KW h h) L :=
  wf.isFun_rank_bound (KRel_def h h) ol
    (fun s hs => hno s (fun x hx => KW_sub h h x (hs x hx)))

theorem kRank_lt (wf : WFOn (KW h a) (KRel h a))
    (hD : D ∈ KW h a) (hE : E ∈ KW h a) (hr : KRel h a D E) :
    app (kRank h a) D ∈ app (kRank h a) E :=
  wf.rank_lt (KRel_def h a) hD hE hr

theorem fixed_of_rank_eq (ho : Ord h) (wf : WFOn (KW h h) (KRel h h))
    (laws : MoveLaws p h D) (hD : D ∈ KW h h) (hpD : app p D ∈ KW h h)
    (he : app (kRank h h) (app p D) = app (kRank h h) D) : app p D = D := by
  apply Classical.byContradiction
  intro hn
  have hr := kRank_lt wf hD hpD (moved_KRel ho laws hD hpD hn)
  rw [he] at hr
  exact mem_not_self _ hr

theorem large_of_fixed (ho : Ord h) (wf : WFOn (KW h h) (KRel h h))
    (laws : MoveLaws p h D) (hD : D ∈ KW h h) (hf : app p D = D)
    (ha : A ⊆ h) (hs : ∀ x, x ∈ h → app p x = x → x ∈ A) : A ∈ D := by
  have u := ultra_of_mem_KW hD
  have hm : movedSet p h ∉ D := by
    intro hM
    have hpD : app p D ∈ KW h h := hf.symm ▸ hD
    have hb : movedSet p h ∈ app p D := by rw [hf]; exact hM
    have hr := movedSet_KRel ho laws hD hpD hb
    rw [hf] at hr
    exact mem_not_self _ (kRank_lt wf hD hD hr)
  refine u.mono ((u.diff_iff (movedSet_sub p h)).mpr hm) ?_ ha
  intro x hx
  obtain ⟨hxh, hnot⟩ := mem_diff.mp hx
  have he := (laws.2.1 x hxh).resolve_right
    (fun hlt => hnot (mem_movedSet.mpr ⟨hxh, hlt⟩))
  exact hs x hxh he.symm

end
end Bk
