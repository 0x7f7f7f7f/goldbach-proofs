import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Ordinal

namespace Bk
noncomputable section

variable {V : Type} [ZF V]

def Ultra (a D : V) : Prop :=
  D ⊆ pow a ∧ a ∈ D ∧
  (∀ A B : V, A ⊆ a → B ⊆ a → (cap A B ∈ D ↔ A ∈ D ∧ B ∈ D)) ∧
  (∀ A : V, A ⊆ a → (diff a A ∈ D ↔ A ∉ D))

def less (a f g : V) : V := sep a (fun x => app f x ∈ app g x)

def trace (e a x : V) : V := sep (pow a) (fun A => x ∈ app e A)

def movedSet (p h : V) : V := sep h (fun x => x ∈ app p x)

section Definability
variable {Γ : Ctx V} {a D f g p h x : Γ.I → V}

theorem Ultra_df (ha : DT Γ a) (hD : DT Γ D) :
    DP Γ (fun i => Ultra (a i) (D i)) := by
  unfold Ultra
  exact (DP.and (DT.sub hD (pow_df ha)) (DP.and (DP.mem ha hD) (DP.and (DP.all (DP.all (DP.imp (DT.sub (DT.old DT.last) (DT.old (DT.old ha))) (DP.imp (DT.sub DT.last (DT.old (DT.old ha))) (DP.iff (DP.mem (cap_df (DT.old DT.last) DT.last) (DT.old (DT.old hD))) (DP.and (DP.mem (DT.old DT.last) (DT.old (DT.old hD))) (DP.mem DT.last (DT.old (DT.old hD))))))))) (DP.all (DP.imp (DT.sub DT.last (DT.old ha)) (DP.iff (DP.mem (diff_df (DT.old ha) DT.last) (DT.old hD)) (DP.neg (DP.mem DT.last (DT.old hD)))))))))

theorem less_df (ha : DT Γ a) (hf : DT Γ f) (hg : DT Γ g) :
    DT Γ (fun i => less (a i) (f i) (g i)) := by
  unfold less
  exact (sep_df ha (DP.mem (app_df (DT.old hf) DT.last) (app_df (DT.old hg) DT.last)))

theorem trace_df (hp : DT Γ p) (ha : DT Γ a) (hx : DT Γ x) :
    DT Γ (fun i => trace (p i) (a i) (x i)) := by
  unfold trace
  exact (sep_df (pow_df ha) (DP.mem (DT.old hx) (app_df (DT.old hp) DT.last)))

theorem movedSet_df (hp : DT Γ p) (hh : DT Γ h) :
    DT Γ (fun i => movedSet (p i) (h i)) := by
  unfold movedSet
  exact (sep_df hh (DP.mem DT.last (app_df (DT.old hp) DT.last)))

end Definability

variable {a b x y A B D E Z p e f g h : V}

theorem mem_less : x ∈ less a f g ↔ x ∈ a ∧ app f x ∈ app g x := by
  unfold less
  apply mem_sep
  exact (fun {Γ} {x} a => DP.mem (app_df (DT.par f) a) (app_df (DT.par g) a))

theorem mem_trace : A ∈ trace e a x ↔ A ⊆ a ∧ x ∈ app e A := by
  unfold trace
  have d : D₁ (fun A => x ∈ app e A) := by exact (fun {Γ} {x_1} a => DP.mem (DT.par x) (app_df (DT.par e) a))
  rw [mem_sep d, mem_pow]

theorem mem_movedSet : x ∈ movedSet p h ↔ x ∈ h ∧ x ∈ app p x := by
  unfold movedSet
  apply mem_sep
  exact (fun {Γ} {x} a => DP.mem a (app_df (DT.par p) a))

theorem trace_sub (e a x : V) : trace e a x ⊆ pow a :=
  fun _ hz => mem_pow.mpr (mem_trace.mp hz).1

theorem movedSet_sub (p h : V) : movedSet p h ⊆ h :=
  fun _ hz => (mem_movedSet.mp hz).1

namespace Ultra

theorem subset (u : Ultra a D) : D ⊆ pow a := u.1

theorem full (u : Ultra a D) : a ∈ D := u.2.1

theorem sub_of_mem (u : Ultra a D) (hA : A ∈ D) : A ⊆ a :=
  mem_pow.mp (u.subset A hA)

theorem cap_iff (u : Ultra a D) (hA : A ⊆ a) (hB : B ⊆ a) :
    cap A B ∈ D ↔ A ∈ D ∧ B ∈ D := u.2.2.1 _ _ hA hB

theorem diff_iff (u : Ultra a D) (hA : A ⊆ a) :
    diff a A ∈ D ↔ A ∉ D := u.2.2.2 _ hA

theorem cap_mem (u : Ultra a D) (hA : A ∈ D) (hB : B ∈ D) : cap A B ∈ D :=
  (u.cap_iff (u.sub_of_mem hA) (u.sub_of_mem hB)).mpr ⟨hA, hB⟩

theorem not_empty (u : Ultra a D) : (∅ : V) ∉ D := by
  have hh : diff a a = ∅ := by
    apply ext
    intro z
    constructor
    · intro hz
      exact False.elim ((mem_diff.mp hz).2 (mem_diff.mp hz).1)
    · intro hz
      exact False.elim (not_mem_empty z hz)
  intro h0
  exact ((u.diff_iff (fun _ hx => hx)).mp (hh.symm ▸ h0)) u.full

theorem mono (u : Ultra a D) (hA : A ∈ D) (hAB : A ⊆ B) (hB : B ⊆ a) : B ∈ D := by
  have hcap : cap A B = A := by
    apply ext
    intro x
    exact ⟨fun hx => (mem_cap.mp hx).1, fun hx => mem_cap.mpr ⟨hx, hAB x hx⟩⟩
  exact ((u.cap_iff (u.sub_of_mem hA) hB).mp (hcap.symm ▸ hA)).2

theorem iff_of_agree (u : Ultra a D) (hz : Z ∈ D) (hA : A ⊆ a) (hB : B ⊆ a)
    (h : ∀ x, x ∈ Z → (x ∈ A ↔ x ∈ B)) : A ∈ D ↔ B ∈ D := by
  constructor
  · intro ha
    refine u.mono (u.cap_mem hz ha) ?_ hB
    intro x hx
    obtain ⟨hZ, hxA⟩ := mem_cap.mp hx
    exact (h x hZ).mp hxA
  · intro hb
    refine u.mono (u.cap_mem hz hb) ?_ hA
    intro x hx
    obtain ⟨hZ, hxB⟩ := mem_cap.mp hx
    exact (h x hZ).mpr hxB

theorem either_mem (u : Ultra a D) (hA : A ⊆ a) : A ∈ D ∨ diff a A ∈ D := by
  classical
  by_cases h : A ∈ D
  · exact Or.inl h
  · exact Or.inr ((u.diff_iff hA).mpr h)

theorem union_iff (u : Ultra a D) (hA : A ⊆ a) (hB : B ⊆ a) :
    un (up A B) ∈ D ↔ A ∈ D ∨ B ∈ D := by
  have hu : ∀ z, z ∈ un (up A B) → z ∈ A ∨ z ∈ B := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := mem_un.mp hz
    rcases mem_up.mp hw with rfl | rfl
    · exact Or.inl hzw
    · exact Or.inr hzw
  have hsub : un (up A B) ⊆ a :=
    fun z hz => (hu z hz).elim (hA z) (hB z)
  constructor
  · intro hub
    rcases u.either_mem hA with h | h
    · exact Or.inl h
    refine Or.inr (u.mono (u.cap_mem hub h) ?_ hB)
    intro z hz
    obtain ⟨hzu, hzc⟩ := mem_cap.mp hz
    exact (hu z hzu).resolve_left (mem_diff.mp hzc).2
  · rintro (h | h)
    · exact u.mono h (fun z hz => mem_un.mpr ⟨A, mem_up.mpr (.inl rfl), hz⟩) hsub
    · exact u.mono h (fun z hz => mem_un.mpr ⟨B, mem_up.mpr (.inr rfl), hz⟩) hsub

theorem ext_iff (u : Ultra a D) (v : Ultra a E) (h : ∀ A, A ⊆ a → (A ∈ D ↔ A ∈ E)) :
    D = E := by
  apply ext
  intro A
  exact ⟨fun hA => (h A (u.sub_of_mem hA)).mp hA,
         fun hA => (h A (v.sub_of_mem hA)).mpr hA⟩

end Ultra

def TraceLaws (e h a : V) : Prop :=
  Ord (app e h) ∧
  (∀ A B : V, A ⊆ a → B ⊆ a → app e (cap A B) = cap (app e A) (app e B)) ∧
  (∀ A : V, A ⊆ a → app e (diff a A) = diff (app e a) (app e A)) ∧
  (∀ f : V, IsFun f a h → IsFun (app e f) (app e a) (app e h)) ∧
  (∀ f g : V, IsFun f a h → IsFun g a h →
    app e (less a f g) = less (app e a) (app e f) (app e g))

def MoveLaws (p h D : V) : Prop :=
  app p h = h ∧
  (∀ x : V, x ∈ h → x = app p x ∨ x ∈ app p x) ∧
  (∀ A : V, A ⊆ h → ∀ x : V, x ∈ h → (x ∈ A ↔ app p x ∈ app p A)) ∧
  (∀ A : V, A ⊆ h → app p A ⊆ h) ∧
  (∀ x : V, x ∈ h → TraceLaws p h x) ∧
  (∀ A : V, A ⊆ h → ∀ x : V, x ∈ h → app p (cap A x) = cap (app p A) (app p x)) ∧
  (∀ A : V, A ⊆ h → (A ∈ D ↔ app p A ∈ app p D))

section Definability
variable {Γ : Ctx V} {a h D e : Γ.I → V}

theorem TraceLaws_df (de : DT Γ e) (dh : DT Γ h) (da : DT Γ a) :
    DP Γ (fun i => TraceLaws (e i) (h i) (a i)) := by
  unfold TraceLaws
  exact (DP.and (Ord_df (app_df de dh)) (DP.and (DP.all (DP.all (DP.imp (DT.sub (DT.old DT.last) (DT.old (DT.old da))) (DP.imp (DT.sub DT.last (DT.old (DT.old da))) (DP.eq (app_df (DT.old (DT.old de)) (cap_df (DT.old DT.last) DT.last)) (cap_df (app_df (DT.old (DT.old de)) (DT.old DT.last)) (app_df (DT.old (DT.old de)) DT.last))))))) (DP.and (DP.all (DP.imp (DT.sub DT.last (DT.old da)) (DP.eq (app_df (DT.old de) (diff_df (DT.old da) DT.last)) (diff_df (app_df (DT.old de) (DT.old da)) (app_df (DT.old de) DT.last))))) (DP.and (DP.all (DP.imp (IsFun_df DT.last (DT.old da) (DT.old dh)) (IsFun_df (app_df (DT.old de) DT.last) (app_df (DT.old de) (DT.old da)) (app_df (DT.old de) (DT.old dh))))) (DP.all (DP.all (DP.imp (IsFun_df (DT.old DT.last) (DT.old (DT.old da)) (DT.old (DT.old dh))) (DP.imp (IsFun_df DT.last (DT.old (DT.old da)) (DT.old (DT.old dh))) (DP.eq (app_df (DT.old (DT.old de)) (less_df (DT.old (DT.old da)) (DT.old DT.last) DT.last)) (less_df (app_df (DT.old (DT.old de)) (DT.old (DT.old da))) (app_df (DT.old (DT.old de)) (DT.old DT.last)) (app_df (DT.old (DT.old de)) DT.last)))))))))))

theorem MoveLaws_df (de : DT Γ e) (dh : DT Γ h) (dD : DT Γ D) :
    DP Γ (fun i => MoveLaws (e i) (h i) (D i)) := by
  unfold MoveLaws
  exact (DP.and (DP.eq (app_df de dh) dh) (DP.and (DP.all (DP.imp (DP.mem DT.last (DT.old dh)) (DP.or (DP.eq DT.last (app_df (DT.old de) DT.last)) (DP.mem DT.last (app_df (DT.old de) DT.last))))) (DP.and (DP.all (DP.imp (DT.sub DT.last (DT.old dh)) (DP.all (DP.imp (DP.mem DT.last (DT.old (DT.old dh))) (DP.iff (DP.mem DT.last (DT.old DT.last)) (DP.mem (app_df (DT.old (DT.old de)) DT.last) (app_df (DT.old (DT.old de)) (DT.old DT.last)))))))) (DP.and (DP.all (DP.imp (DT.sub DT.last (DT.old dh)) (DT.sub (app_df (DT.old de) DT.last) (DT.old dh)))) (DP.and (DP.all (DP.imp (DP.mem DT.last (DT.old dh)) (TraceLaws_df (DT.old de) (DT.old dh) DT.last))) (DP.and (DP.all (DP.imp (DT.sub DT.last (DT.old dh)) (DP.all (DP.imp (DP.mem DT.last (DT.old (DT.old dh))) (DP.eq (app_df (DT.old (DT.old de)) (cap_df (DT.old DT.last) DT.last)) (cap_df (app_df (DT.old (DT.old de)) (DT.old DT.last)) (app_df (DT.old (DT.old de)) DT.last))))))) (DP.all (DP.imp (DT.sub DT.last (DT.old dh)) (DP.iff (DP.mem DT.last (DT.old dD)) (DP.mem (app_df (DT.old de) DT.last) (app_df (DT.old de) (DT.old dD))))))))))))

end Definability

theorem trace_ultra (laws : TraceLaws e h a) (hi : x ∈ app e a) :
    Ultra a (trace e a x) := by
  obtain ⟨_, hc, hd, _, _⟩ := laws
  refine ⟨trace_sub _ _ _, mem_trace.mpr ⟨fun _ hz => hz, hi⟩, ?_, ?_⟩
  · intro A B hA hB
    have hab : cap A B ⊆ a := fun z hz => hA z (mem_cap.mp hz).1
    rw [mem_trace, mem_trace, mem_trace, hc A B hA hB, mem_cap]
    exact ⟨fun t => ⟨⟨hA, t.2.1⟩, ⟨hB, t.2.2⟩⟩, fun t => ⟨hab, t.1.2, t.2.2⟩⟩
  · intro A hA
    have hda : diff a A ⊆ a := fun _ hz => (mem_diff.mp hz).1
    rw [mem_trace, mem_trace, hd A hA, mem_diff]
    exact ⟨fun t u => t.2.2 u.2, fun t => ⟨hda, hi, fun z => t ⟨hA, z⟩⟩⟩

end
end Bk
