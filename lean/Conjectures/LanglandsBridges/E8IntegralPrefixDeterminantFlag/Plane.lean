import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Bounds

noncomputable section
namespace Flag8
open EIC

theorem reflect_pair {a : L} (ha : Rt a) (u d : L) :
    ip (EIC.refl a u) (EIC.refl a d) = ip u d := by
  simp only [EIC.refl,ip_sub_right,ip_sub_left,ip_smul_left,ip_smul_right,ip_self ha,ip_comm u a]
  ring

theorem reflect_twice {a : L} (ha : Rt a) (u : L) :
    EIC.refl a (EIC.refl a u) = u := by
  have h : ip a (EIC.refl a u) = -ip a u := by
    rw [EIC.refl,ip_sub_right,ip_smul_right,ip_self ha]; ring
  rw [EIC.refl,h,neg_smul,sub_neg_eq_add,EIC.refl,sub_add_cancel]

def reflectMap (a : L) : L →+ L where
  toFun := EIC.refl a
  map_zero' := by simp [EIC.refl,ip_zero_right]
  map_add' x y := by simp only [EIC.refl,ip_add_right,add_smul]; abel

def pairing (a : L) : L →+ ℤ where
  toFun u := ip u a
  map_zero' := ip_zero_left a
  map_add' x y := ip_add_left x y a

namespace Lab
variable {l : Lab} {d a : L} {w : Dim → J}

theorem plane.label (hw : l.plane d w) (i : Dim) : ip (l.root (w i)) d = -2 :=
  (hw.2 _).mp ⟨i,rfl⟩

theorem plane.rt (hw : l.plane d w) (i : Dim) : Rt (l.root (w i)) := by
  rcases l.cases_root (w i) with h|h
  · have h' := hw.label i
    rw [h,ip_zero_left] at h'
    omega
  exact h

theorem plane.j_eq (hw : l.plane d w) (i : Dim) : l.j (l.root (w i)) = w i :=
  ((l.eq_j_iff (hw.rt i) _).mpr rfl).symm

theorem plane.inj (hw : l.plane d w) {i j : Dim} (h : l.root (w i) = l.root (w j)) : i = j :=
  hw.1 (by rw [← hw.j_eq i,h,hw.j_eq])

theorem plane.hit (hw : l.plane d w) {u : L} (hu : Rt u) (hi : ip u d = -2) :
    ∃ i, l.root (w i) = u := by
  obtain ⟨i,hi⟩ := (hw.2 (l.j u)).mpr (by rw [l.root_j hu,hi])
  exact ⟨i,by rw [hi,l.root_j hu]⟩

structure Layer (l : Lab) (d : L) (w : Dim → J) : Prop where
  basis : l.plane d w
  low : ∀ u, Rt u → -2 ≤ ip u d
  total : ∑ i, l.root (w i) = (-7 : ℤ) • d

theorem plane.layer (hw : l.plane ν w) : l.Layer ν w := by
  refine ⟨hw,?_,?_⟩
  · intro u hu
    obtain ⟨i,rfl⟩ := l.table hu
    rw [ν_ip]
    exact table_top i 3
  have hn : D ν ν = 2 := by decide +kernel
  have hpair (i : Dim) : ∃ j, l.root (w j) = -(ν + l.root (w i)) := by
    have hi := hw.label i
    apply hw.hit
    · apply rt_neg
      rw [Rt,D_add_left,D_add_right,D_add_right,hn,show D (l.root (w i)) (l.root (w i)) = 1 from hw.rt i]
      unfold ip at hi
      omega
    rw [ip_neg_left,ip_add_left,hi,show ip ν ν = 4 by decide +kernel]
    decide
  choose f hf using hpair
  have hinj : Function.Injective f := by
    intro i j he
    have h := hf i
    rw [he,hf j,neg_inj,add_right_inj] at h
    exact hw.inj h.symm
  let σ : Equiv.Perm Dim := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have h : (∑ i, l.root (w (f i))) = ∑ i, l.root (w i) := Equiv.sum_comp σ (fun i => l.root (w i))
  simp only [hf,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    show Fintype.card Dim = 14 by rfl] at h
  funext j
  have h' := congrFun h j
  simp only [Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat,Pi.mul_apply,Pi.ofNat_apply] at h' ⊢
  linarith only [h']

def reflectSlots (l : Lab) (a : L) (w : Dim → J) := fun i => l.j (EIC.refl a (l.root (w i)))

theorem Layer.reflected (h : l.Layer d w) (ha : Rt a) :
    l.Layer (EIC.refl a d) (l.reflectSlots a w) := by
  have hr (i : Dim) : l.root (l.reflectSlots a w i) = EIC.refl a (l.root (w i)) :=
    l.root_j (rt_refl ha (h.basis.rt i))
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i j he
    have h' := congrArg (fun x => EIC.refl a (l.root x)) he
    simp only [hr,reflect_twice ha] at h'
    exact h.basis.inj h'
  · intro j
    constructor
    · rintro ⟨i,rfl⟩
      rw [hr,reflect_pair ha,h.basis.label]
    · intro he
      have hj : Rt (l.root j) := by
        rcases l.cases_root j with h'|h'
        · rw [h',ip_zero_left] at he; omega
        exact h'
      have ht : ip (EIC.refl a (l.root j)) d = -2 := by
        rw [← reflect_pair ha,reflect_twice ha,he]
      obtain ⟨i,hi⟩ := h.basis.hit (rt_refl ha hj) ht
      exact ⟨i,by rw [reflectSlots,hi,reflect_twice ha]; exact ((l.eq_j_iff hj _).mpr rfl).symm⟩
  · intro u hu
    rw [← reflect_pair ha,reflect_twice ha]
    exact h.low _ (rt_refl ha hu)
  · simp only [hr]
    change (∑ i, reflectMap a (l.root (w i))) = _ • reflectMap a d
    rw [← map_sum,h.total,map_zsmul]

theorem Layer.level (h : l.Layer d w) (ha : Rt a) (had : ip a d = 1) (i : Dim) :
    ip a (l.root (w i)) = -1 ∨ ip a (l.root (w i)) = 0 := by
  have hb := h.basis.rt i
  have hi := h.basis.label i
  have hx : l.root (w i) ≠ a := by intro he; rw [he,had] at hi; omega
  have hy : l.root (w i) ≠ -a := by intro he; rw [he,ip_neg_left,had] at hi; omega
  have hh := ip_bound ha hb hx hy
  have he : ip a (l.root (w i)) ≠ 1 := by
    intro he
    have hr := (rt_sub_iff hb ha).mpr ((ip_comm _ _).trans he)
    have hz := h.low _ hr
    rw [ip_sub_left,hi,had] at hz
    omega
  omega

end Lab
end Flag8
