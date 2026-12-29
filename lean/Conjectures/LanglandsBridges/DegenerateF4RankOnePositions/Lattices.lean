import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Blocks
import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Valuations
import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Orbits

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k] [CharP k 2] {r : F k}

lemma g_factors (s : Split r) (α : F k) (hα : pole k 0 α)
    (hp1 : pole k 0 ((r+α^2)/t k)) (hp2 : pole k 0 (t k/(r+α^2)))
    (u v w : List (Cell (F k))) (m : ℕ)
    (h : proj r w = proj r u * diag ((r+α^2)^m) * proj r v)
    (hv : integral (v.flatMap (cell r))) :
    same (G r w) (act (u.flatMap (cell r) ++ lin α) ∘ tor (t k) m) := by
  have hp := (s.adjust α).nz
  obtain ⟨d,hd⟩ := diag_lift s _ (pow_ne_zero m hp)
  have he : G r w = G r (u ++ d ++ v) := by
    apply g_equal s
    rw [proj_append,proj_append,hd,h]
  let left := u.flatMap (cell r) ++ lin α
  let right := (if m % 2=0 then [] else rev (F k)) ++ lin α ++ v.flatMap (cell r)
  have hi : integral right := by
    refine integral_append (integral_append ?_ (integral_lin hα)) hv
    split
    · exact integral_nil
    · exact integral_rev k
  have hfun : ⇑(G r w) = (act left ∘ tor (r+α^2) m) ∘ act right := by
    funext X
    rw [he,g_append,g_append,g_diag s α m d hd]
    simp only [Function.comp_apply,left,right,act_append,G]
  rw [hfun]
  exact (same.act_right _ hi).trans ((same_tor _ hp1 hp2 hp m).left _)

lemma g_smith (s : Split r) (α : F k)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    (hr : pole k 0 r) (hα : pole k 0 α)
    (hp1 : pole k 0 ((r+α^2)/t k)) (hp2 : pole k 0 (t k/(r+α^2)))
    (w : List (Cell (F k))) (m : ℕ) (hd : dist (proj r w) m) :
    ∃ u : List (Cell (F k)), intMat (proj r u) ∧ integral (u.flatMap (cell r)) ∧
      same (G r w) (act (u.flatMap (cell r) ++ lin α) ∘ tor (t k) m) := by
  obtain ⟨U,V,hU,hV,h⟩ := smith _ (s.adjust α).nz hp1 hp2 _ m (det_proj r w) hd
  obtain ⟨u,hu,hiu⟩ := intMat_lift s hr hs hU
  obtain ⟨v,hv,hiv⟩ := intMat_lift s hr hs hV
  refine ⟨u,hu.symm ▸ hU,hiu,g_factors s α hα hp1 hp2 u v w m ?_ hiv⟩
  rw [hu,hv,h]

lemma g_smith_back (s : Split r) (α : F k) (hα : pole k 0 α)
    (hp1 : pole k 0 ((r+α^2)/t k)) (hp2 : pole k 0 (t k/(r+α^2)))
    (u : List (Cell (F k))) (m : ℕ) (hu : intMat (proj r u)) :
    ∃ w : List (Cell (F k)), dist (proj r w) m ∧
      same (G r w) (act (u.flatMap (cell r) ++ lin α) ∘ tor (t k) m) := by
  obtain ⟨d,hd⟩ := diag_lift s _ (pow_ne_zero m (s.adjust α).nz)
  have hh : proj r (u ++ d) = proj r u * diag ((r+α^2)^m) * proj r [] := by
    rw [proj_append,hd,show proj r [] = 1 from rfl,mul_one]
  refine ⟨u ++ d,?_,g_factors s α hα hp1 hp2 u [] _ m hh integral_nil⟩
  rw [hh]
  exact smith_dist _ (s.adjust α).nz hp1 hp2 m _ _ hu intMat.one

theorem g_pos (s : Split r) (α : F k)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    (hr : pole k 0 r) (hα : pole k 0 α)
    (hp1 : pole k 0 ((r+α^2)/t k)) (hp2 : pole k 0 (t k/(r+α^2)))
    (w : List (Cell (F k))) (m : ℕ) (hd : dist (proj r w) m) :
    pos (G r w) m := by
  obtain ⟨u,_,hu,he⟩ := g_smith s α hs hr hα hp1 hp2 w m hd
  exact ⟨_,integral_append hu (integral_lin hα),he⟩

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k] [CharP k 2] {r : F k}

def flagged (r α : F k) (m : ℕ) (u : List (Cell (F k))) : W (F k) :=
  u.flatMap (cell r) ++ lin α ++ (if m=1 then sr (F k) else [])

omit [CharP k 2] in
lemma flagged_integral {α : F k} (hα : pole k 0 α) (m : ℕ) {u : List (Cell (F k))}
    (hu : integral (u.flatMap (cell r))) : integral (flagged r α m u) := by
  refine integral_append (integral_append hu (integral_lin hα)) ?_
  split
  · exact integral_sr k
  · exact integral_nil

lemma flagged_root (r α : F k) (m : ℕ) (u : List (Cell (F k))) :
    act (flagged r α m u) (E (-θ)) =
      G r u (if m=1 then act (lin α) (E (-(a 13))) else E (-θ)) := by
  unfold flagged
  split
  · rw [act_append,sr_root,act_append]
    rfl
  · rw [List.append_nil,act_append,lin_root]
    rfl

lemma flagged_same (r α : F k) (m : ℕ) (hm : m=1 ∨ m=2) (u : List (Cell (F k))) :
    same (act (u.flatMap (cell r) ++ lin α) ∘ tor (t k) m)
      (act (flagged r α m u) ∘ tor (t k) 2) := by
  rcases hm with rfl|rfl
  · have he : (act (u.flatMap (cell r) ++ lin α) ∘ tor (t k) 1) =
        (act (flagged r α 1 u) ∘ tor (t k) 2) ∘ act (sr (F k)) := by
      funext X
      simp only [Function.comp_apply,flagged,ite_true]
      rw [sr_tor val_t_ne,act_append (u.flatMap (cell r) ++ lin α)]
    rw [he]
    exact same.act_right _ (integral_sr k)
  · simp only [flagged,ite_eq_right (by decide : (2 : ℕ) ≠ 1),List.append_nil]
    exact same.refl _

theorem g_flag (s : Split r) (α : F k)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    (hr : pole k 0 r) (hα : pole k 0 α)
    (hp1 : pole k 0 ((r+α^2)/t k)) (hp2 : pole k 0 (t k/(r+α^2)))
    (m : ℕ) (hm : m=1 ∨ m=2) (v : M (F k)) :
    flag r m v ↔ ∃ w : List (Cell (F k)), intMat (proj r w) ∧
      ∃ z : k, z ≠ 0 ∧ ∃ h ∈ base k,
        G r w (if m=1 then act (lin α) (E (-(a 13))) else E (-θ)) = c k z • v + t k • h := by
  constructor
  · rintro ⟨w,u,z,hd,hu,he,hz,hx⟩
    obtain ⟨q,hq,hiq,hg⟩ := g_smith s α hs hr hα hp1 hp2 w m hd
    have hh := he.symm.trans (hg.trans (flagged_same r α m hm q))
    have hv := same_flag (X := v) hu (flagged_integral hα m hiq) hh ⟨z,hz,hx⟩
    simp only [flagged_root] at hv
    exact ⟨q,hq,hv⟩
  · rintro ⟨q,hq,z,hz,h,hb,hx⟩
    obtain ⟨u,hu,hiu⟩ := intMat_lift s hr hs hq
    obtain ⟨w,hd,hg⟩ := g_smith_back s α hα hp1 hp2 u m (hu.symm ▸ hq)
    refine ⟨w,flagged r α m u,z,hd,flagged_integral hα m hiu,
      hg.trans (flagged_same r α m hm u),hz,h,hb,?_⟩
    rw [flagged_root,g_equal s u q hu,hx]

end RankOne
end

noncomputable section
namespace RankOne
open QME

def mapCell (k : Type) [Field k] (p : Cell k) : Cell (F k) :=
  (p.1, c k p.2.1, c k p.2.2.1, c k p.2.2.2)

variable {k : Type} [Field k]

def constCoords (X : M (F k)) : Prop :=
  (∀ i, X.1 i ∈ (c k).range) ∧ ∀ s, cf s X ∈ (c k).range

lemma constCoords.transvect {X : M (F k)} (h : constCoords X) {r : D}
    (hr : root r) {z : F k} (hz : z ∈ (c k).range) : constCoords (T r z X) := by
  have zi (n : ℤ) : (n : F k) ∈ (c k).range := ⟨n, map_intCast _ _⟩
  have hp : pair r X ∈ (c k).range := by
    rw [pair_apply]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (zi _) (h.1 i)
  constructor
  · intro i
    simp only [T_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      fst_br_E _ hr]
    simp only [smul_eq_mul, H, E, Pi.zero_apply, mul_zero, add_zero]
    exact Subring.add_mem _ (h.1 i) (Subring.mul_mem _ hz (Subring.mul_mem _ (h.2 _)
      (zi _)))
  · intro s
    by_cases hs : root s
    · rw [T_apply, map_add, map_add, map_smul, map_smul, cf_br_E _ _ hs hr, cf_E _ _ hs]
      simp only [smul_eq_mul]
      refine Subring.add_mem _ (Subring.add_mem _ (h.2 s)
        (Subring.mul_mem _ hz (Subring.add_mem _ (h.2 _) ?_)))
        (Subring.mul_mem _ (Subring.mul_mem _ (Subring.pow_mem _ hz 2) (h.2 _)) ?_)
      · split
        · subst s; exact hp
        · exact Subring.zero_mem _
      · split
        · exact Subring.one_mem _
        · exact Subring.zero_mem _
    · rw [cf_nonroot _ hs]; exact Subring.zero_mem _

lemma constCoords.act {w : W (F k)} (hw : valid w)
    (hc : ∀ p ∈ w, p.2 ∈ Set.range (c k)) {X : M (F k)} (h : constCoords X) :
    constCoords (RankOne.act w X) := by
  induction w with
  | nil => exact h
  | cons p w ih =>
    have ht := ih (fun a ha => hw a (List.mem_cons_of_mem p ha))
      (fun a ha => hc a (List.mem_cons_of_mem p ha))
    have hr := hw p List.mem_cons_self
    have hz := hc p List.mem_cons_self
    rw [act_cons, folded]
    split
    · exact ht.transvect hr hz
    · exact (ht.transvect hr hz).transvect ((pFlipRoot _).mpr hr) hz

lemma constant_base {X : M (F k)} (h : constant X) : X ∈ base k := by
  refine ⟨h.1, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha⟩ := h.2.2.1 i
    rw [← ha]; exact pole0_c _
  · intro s
    obtain ⟨a, ha⟩ := h.2.2.2 s
    rw [← ha]; exact pole0_c _

lemma mirror_smul {X : M (F k)} (h : Mirror X X) (u : F k) : Mirror (u • X) (u • X) := by
  rcases h with ⟨_, _, h₁, h₂, h₃, h₄, h⟩
  simp only [Mirror, Prod.smul_fst, Pi.smul_apply, map_smul]
  exact ⟨trivial, trivial, congrArg _ h₁, congrArg _ h₂, congrArg _ h₃, congrArg _ h₄,
    fun s => congrArg _ (h s)⟩

lemma constant_smul {d : k} (hd : d ≠ 0) {v : M (F k)} (hv : constant v) :
    constant (c k d • v) := by
  have hn := (map_ne_zero_iff _ (c k).injective).mpr hd
  refine ⟨mirror_smul hv.1 _, smul_ne_zero hn hv.2.1, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha⟩ := hv.2.2.1 i
    exact ⟨d * a, by rw [map_mul,ha]; rfl⟩
  · intro s
    obtain ⟨a, ha⟩ := hv.2.2.2 s
    exact ⟨d * a, by rw [map_mul, ha, map_smul]; rfl⟩

variable [CharP k 2]

lemma constant_act {w : W (F k)} (hw : valid w)
    (hc : ∀ p ∈ w, p.2 ∈ Set.range (c k)) {v : M (F k)} (hv : constant v) :
    constant (act w v) := by
  refine ⟨act_mirror hw hv.1, ?_, constCoords.act hw hc hv.2.2⟩
  intro h
  apply hv.2.1
  rw [← act_inv hw v, h, map_zero]

end RankOne
end

noncomputable section
namespace RankOne
open QME
variable {k : Type} [Field k]

def congrT (x y : F k) : Prop := pole k 0 y ∧ ∃ z : F k, pole k 0 z ∧ x = y + t k * z

lemma congrT.refl {x : F k} (h : pole k 0 x) : congrT x x :=
  ⟨h, 0, pole0_zero, by simp⟩

lemma congrT.left {x y : F k} (h : congrT x y) : pole k 0 x := by
  obtain ⟨hy,z,hz,rfl⟩ := h
  exact pole0_add hy (pole0_mul (pole0_ι PowerSeries.X) hz)

lemma congrT.add {x y u v : F k} (h : congrT x y) (j : congrT u v) : congrT (x+u) (y+v) := by
  obtain ⟨hy,z,hz,rfl⟩ := h
  obtain ⟨hv,w,hw,rfl⟩ := j
  exact ⟨pole0_add hy hv, z + w, pole0_add hz hw, by ring⟩

lemma congrT.mul {x y u v : F k} (h : congrT x y) (j : congrT u v) : congrT (x*u) (y*v) := by
  have hu := j.left
  obtain ⟨hy,z,hz,rfl⟩ := h
  obtain ⟨hv,w,hw,he⟩ := j
  refine ⟨pole0_mul hy hv, z*u + y*w, pole0_add (pole0_mul hz hu) (pole0_mul hy hw), ?_⟩
  rw [he]
  ring

lemma congrT.sum {α : Type} {f g : α → F k} (s : Finset α)
    (h : ∀ i, congrT (f i) (g i)) : congrT (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (congrT.refl (k := k) pole0_zero)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

lemma congrT.div {x y : F k} (h : congrT x y) : pole k 0 ((t k)⁻¹ * (x-y)) := by
  obtain ⟨_,z,hz,rfl⟩ := h
  rwa [add_sub_cancel_left, inv_mul_cancel_left₀ val_t_ne]

lemma congrT.reduce {x : F k} (hx : pole k 0 x) : ∃ d : k, congrT x (c k d) := by
  obtain ⟨d,z,hz,he⟩ := pole0_reduce hx
  exact ⟨d,pole0_c _,z,hz,he⟩

lemma congrT.eq {x y : F k} (h : congrT x y)
    (hx : x ∈ Set.range (c k)) (hy : y ∈ Set.range (c k)) : x = y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨_,z,hz,he⟩ := h
  have hh : c k (a-b) = t k * z := by rw [map_sub, he, add_sub_cancel_left]
  rw [sub_eq_zero.mp (const_divisible hz hh)]

lemma congrT.from_param [CharP k 2] {x y : F k} (hy : pole k 0 y)
    (hp : pole k 0 ((x+y)/t k)) : congrT x y := by
  refine ⟨hy, _, hp, ?_⟩
  rw [mul_div_cancel₀ _ val_t_ne, add_comm x, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

def agreeT (X Y : M (F k)) : Prop :=
  (∀ i, congrT (X.1 i) (Y.1 i)) ∧ ∀ s, congrT (cf s X) (cf s Y)

lemma agreeT.refl {X : M (F k)} (h : X ∈ base k) : agreeT X X :=
  ⟨fun i => congrT.refl (h.2.1 i), fun r => congrT.refl (h.2.2 r)⟩

lemma agreeT.transvect {X Y : M (F k)} (h : agreeT X Y) {r : D}
    (hr : root r) {u v : F k} (hu : congrT u v) : agreeT (T r u X) (T r v Y) := by
  have hp : congrT (pair r X) (pair r Y) := by
    rw [pair_apply, pair_apply]
    exact congrT.sum _ fun i => (congrT.refl (pole0_int _)).mul (h.1 i)
  constructor
  · intro i
    simp only [T_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, fst_br_E _ hr]
    simp only [smul_eq_mul, H, E, Pi.zero_apply, mul_zero, add_zero]
    exact (h.1 i).add (hu.mul ((h.2 _).mul (congrT.refl (pole0_int _))))
  · intro s
    by_cases hs : root s
    · simp only [T_apply, map_add, map_smul, cf_br_E _ _ hs hr, cf_E _ _ hs, smul_eq_mul, sq]
      refine ((h.2 s).add (hu.mul ((h.2 _).add ?_))).add (((hu.mul hu).mul (h.2 _)).mul ?_)
      · split
        · subst s; exact hp
        · exact congrT.refl pole0_zero
      · split
        · exact congrT.refl pole0_one
        · exact congrT.refl pole0_zero
    · simp only [cf_nonroot _ hs]
      exact congrT.refl pole0_zero

lemma agreeT.output {X Y : M (F k)} (h : agreeT X Y)
    (hx : Mirror X X) (hy : Mirror Y Y) :
    ∃ Z ∈ base k, X = Y + t k • Z := by
  have hb := base_sub (show X ∈ base k from
      ⟨hx, fun i => (h.1 i).left, fun r => (h.2 r).left⟩)
    (show Y ∈ base k from ⟨hy, fun i => (h.1 i).1, fun r => (h.2 r).1⟩)
  refine ⟨(t k)⁻¹ • (X-Y), ⟨mirror_smul hb.1 _, fun i => (h.1 i).div, ?_⟩, ?_⟩
  · intro s
    rw [map_smul, map_sub, smul_eq_mul]
    exact (h.2 s).div
  · rw [smul_inv_smul₀ val_t_ne, add_sub_cancel]

lemma constant_mod {v w : M (F k)} (hv : constant v) (hw : constant w)
    (h : ∃ X ∈ base k, v = w + t k • X) : v = w := by
  obtain ⟨X,hX,he⟩ := h
  have hb := constant_base hw
  apply M_ext
  · funext i
    refine congrT.eq ⟨hb.2.1 i, X.1 i, hX.2.1 i, ?_⟩ (hv.2.2.1 i) (hw.2.2.1 i)
    rw [he]
    rfl
  · intro s _
    refine congrT.eq ⟨hb.2.2 s, cf s X, hX.2.2 s, ?_⟩ (hv.2.2.2 s) (hw.2.2.2 s)
    rw [he, map_add, map_smul, smul_eq_mul]

end RankOne
end

noncomputable section
namespace RankOne
open QME
variable {k : Type} [Field k]

def parallel (u v : W (F k)) : Prop :=
  ∀ (X Y : M (F k)), agreeT X Y → agreeT (act u X) (act v Y)

lemma parallel.nil : parallel ([] : W (F k)) [] := by
  intro X Y h
  rwa [act_nil, act_nil]

lemma parallel.cons {u v : W (F k)} {r : D} {a b : F k}
    (hr : root r) (ha : congrT a b) (hu : parallel u v) :
    parallel ((r,a)::u) ((r,b)::v) := by
  intro X Y h
  rw [act_cons, act_cons]
  simp only [folded]
  split
  · exact (hu X Y h).transvect hr ha
  · exact ((hu X Y h).transvect hr ha).transvect ((pFlipRoot _).mpr hr) ha

lemma parallel.join {u v x y : W (F k)} (h : parallel u v) (j : parallel x y) :
    parallel (u ++ x) (v ++ y) := by
  intro X Y a
  rw [act_append, act_append]
  exact h _ _ (j _ _ a)

lemma parallel.integral {w : W (F k)} (hw : RankOne.integral w) : parallel w w := by
  induction w with
  | nil => exact parallel.nil
  | cons p w ih =>
    obtain ⟨⟨hr,hz⟩,ht⟩ := List.forall_mem_cons.mp hw
    exact parallel.cons hr (congrT.refl hz) (ih ht)

lemma upper_congr {r r' x x' y y' z z' : F k}
    (hr : congrT r r') (hx : congrT x x') (hy : congrT y y') (hz : congrT z z') :
    parallel (upper r x y z) (upper r' x' y' z') := by
  unfold upper
  exact parallel.cons (by decide +kernel) hx <|
    parallel.cons (by decide +kernel) (hr.mul hx) <|
    parallel.cons (by decide +kernel) (hr.mul hx) <|
    parallel.cons (by decide +kernel) hy <|
    parallel.cons (by decide +kernel) hy <|
    parallel.cons (by decide +kernel) (hr.mul hy) <|
    parallel.cons root_theta hz parallel.nil

lemma cell_congr {r r' x x' y y' z z' : F k} (b : Bool)
    (hr : congrT r r') (hx : congrT x x') (hy : congrT y y') (hz : congrT z z') :
    parallel (cell r (b,x,y,z)) (cell r' (b,x',y',z')) := by
  have h := upper_congr hr hx hy hz
  have g := parallel.integral (integral_sw k)
  cases b
  · exact h
  · exact (g.join h).join g

lemma cell_params {r x y z : F k} {b : Bool}
    (h : integral (cell r (b,x,y,z))) : pole k 0 x ∧ pole k 0 y ∧ pole k 0 z := by
  have f (p) (hp : p ∈ upper r x y z) := (h p (by
    cases b
    · exact hp
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hp))))).2
  exact ⟨f (a 0,x) (by simp [upper]), f (a 3,y) (by simp [upper]),
    f (θ,z) (by simp [upper])⟩

lemma cells_reduce {r r' : F k} (hr : congrT r r') (w : List (Cell (F k)))
    (h : integral (w.flatMap (cell r))) :
    ∃ v : List (Cell k), parallel (w.flatMap (cell r)) ((v.map (mapCell k)).flatMap (cell r')) := by
  induction w with
  | nil => exact ⟨[], parallel.nil⟩
  | cons p w ih =>
    rcases p with ⟨b,x,y,z⟩
    rw [List.flatMap_cons] at h
    have hp : integral (cell r (b,x,y,z)) := fun p h' => h p (List.mem_append.mpr (.inl h'))
    obtain ⟨hx,hy,hz⟩ := cell_params hp
    obtain ⟨x',hx'⟩ := congrT.reduce hx
    obtain ⟨y',hy'⟩ := congrT.reduce hy
    obtain ⟨z',hz'⟩ := congrT.reduce hz
    obtain ⟨v,hv⟩ := ih (fun p h' => h p (List.mem_append.mpr (.inr h')))
    exact ⟨(b,x',y',z')::v, (cell_congr b hr hx' hy' hz').join hv⟩

lemma cells_const {r r' : F k} (hr : congrT r r') (v : List (Cell k)) :
    parallel ((v.map (mapCell k)).flatMap (cell r)) ((v.map (mapCell k)).flatMap (cell r')) := by
  induction v with
  | nil => exact parallel.nil
  | cons p v ih =>
    rcases p with ⟨b,x,y,z⟩
    exact (cell_congr b hr (congrT.refl (pole0_c x)) (congrT.refl (pole0_c y))
      (congrT.refl (pole0_c z))).join ih

variable [CharP k 2]

omit [CharP k 2] in
lemma cells_matrix {r : F k} (hr : pole k 0 r) (v : List (Cell k)) :
    intMat (proj r (v.map (mapCell k))) := by
  induction v with
  | nil => exact intMat.one
  | cons p v ih =>
    rcases p with ⟨b,x,y,z⟩
    rw [List.map_cons,proj,List.map_cons,List.prod_cons]
    refine intMat.mul ?_ ih
    have hm := pole0_add (pole0_pow (pole0_c z) 2) (pole0_mul hr
      (pole0_pow (pole0_add (pole0_pow (pole0_c y) 2) (pole0_mul hr (pole0_pow (pole0_c x) 2))) 2))
    cases b
    · exact intMat.up hm
    · exact intMat.down hm

theorem G_reduce {r r' : F k} (s : Split r) (hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v)) (hr' : pole k 0 r')
    (hp : pole k 0 ((r+r')/t k)) {w : List (Cell (F k))} (hw : intMat (proj r w))
    {X : M (F k)} (hx : X ∈ base k) :
    ∃ v : List (Cell k), ∃ h ∈ base k, G r w X = G r' (v.map (mapCell k)) X + t k • h := by
  obtain ⟨u,hu,hi⟩ := intMat_lift s hr hs hw
  obtain ⟨v,hv⟩ := cells_reduce (congrT.from_param hr' hp) u hi
  rw [← g_equal s _ _ hu]
  exact ⟨v,(hv _ _ (agreeT.refl hx)).output (act_mirror (valid_g _ _) hx.1)
    (act_mirror (valid_g _ _) hx.1)⟩

theorem G_lift {r r' : F k} (hr : pole k 0 r) (hr' : pole k 0 r')
    (hp : pole k 0 ((r+r')/t k)) (v : List (Cell k)) {X : M (F k)} (hx : X ∈ base k) :
    intMat (proj r (v.map (mapCell k))) ∧
    ∃ h ∈ base k, G r (v.map (mapCell k)) X = G r' (v.map (mapCell k)) X + t k • h :=
  ⟨cells_matrix hr v, (cells_const (congrT.from_param hr' hp) v _ _ (agreeT.refl hx)).output
    (act_mirror (valid_g _ _) hx.1) (act_mirror (valid_g _ _) hx.1)⟩

end RankOne
end

noncomputable section
namespace RankOne.RawBridge
open QME

def unit (i j : Fin 6) := if i = j then (1 : ℤ) else 0
def Dform (a b : D) : ℤ :=
  (∑ i, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 - a 0 * b 4 - a 4 * b 5
def vRoot (r : D) := Dform r r = 1
instance (r : D) : Decidable (vRoot r) := inferInstanceAs (Decidable (Dform r r = 1))

lemma unit_eq : unit = e := by
  funext i j
  simp only [unit,e,eq_comm]

lemma pair_eq (r s : D) : Dform r s + Dform s r = b r s := by
  norm_num [Dform,b,C,Fin.sum_univ_six]; ring

lemma vRoot_eq (r : D) : vRoot r ↔ root r := by
  rw [vRoot,root,← pair_eq]
  omega

lemma Dform_pair (r : D) (i : Fin 6) :
    Dform r (unit i) + Dform (unit i) r = C r i := by
  rw [pair_eq,unit_eq,b_e_right]

variable {K : Type} [Field K]

def vStep (v : Raw K) (r : D) (z : K) : Raw K :=
  let h := ∑ j, ((Dform r (unit j) + Dform (unit j) r : ℤ) : K) * v.1 j
  ((fun j : Fin 6 => v.1 j - z * v.2 (-r) * (r j : K)),
   (fun s : D => if vRoot s then v.2 s +
     (if s = r then z ^ 2 * v.2 (-r) - z * h else 0) +
     (if vRoot (s - r) then z * v.2 (s - r) else 0) else 0))

def vMove (v : Raw K) (p : D × K) : Raw K :=
  if flip p.1 = p.1 then vStep v p.1 p.2 else vStep (vStep v p.1 p.2) (flip p.1) p.2

def vAct (w : W K) (v : Raw K) : Raw K := w.reverse.foldl vMove v

def vTor (p : K) (m : ℕ) (v : Raw K) : Raw K :=
  (v.1, fun s => p ^ shift m s * v.2 s)

def vPsi (r : K) (v : Raw K) := v.2 (unit 0) + v.2 (unit 2) + v.2 (unit 3) + r * v.2 (-ρ)

def vInv (v : Raw K) : Prop :=
  v.1 2 = v.1 4 ∧ v.1 3 = v.1 5 ∧
  ∀ s, v.2 (flip s) = v.2 s ∧ (¬ vRoot s → v.2 s = 0)

lemma vInv_emb (v : M K) : vInv (emb v) ↔ Mirror v v := by
  change (v.1 2 = v.1 4 ∧ v.1 3 = v.1 5 ∧
    ∀ s, cf (flip s) v = cf s v ∧ (¬ vRoot s → cf s v = 0)) ↔ _
  constructor
  · rintro ⟨h2,h3,hc⟩
    exact ⟨rfl,rfl,h2,h3,h2.symm,h3.symm,fun s => (hc s).1⟩
  · rintro ⟨_,_,h2,h3,_,_,hc⟩
    exact ⟨h2,h3,fun s => ⟨hc s,fun h => cf_nonroot _ (mt (vRoot_eq s).mpr h) v⟩⟩

def takeM (v : Raw K) : M K := (v.1,fun s => v.2 s.1)

lemma emb_takeM {v : Raw K} (hv : vInv v) : emb (takeM v) = v := by
  refine Prod.ext rfl ?_
  funext s
  change cf s (takeM v) = v.2 s
  by_cases hs : root s
  · exact cf_apply s hs _
  · rw [cf_nonroot _ hs,(hv.2.2 s).2 (mt (vRoot_eq _).mp hs)]

lemma vTor_emb (p : K) (m : ℕ) (x : M K) :
    vTor p m (emb x) = emb (tor p m x) := by
  refine Prod.ext rfl ?_
  funext s
  change p ^ shift m s * cf s x = cf s (tor p m x)
  by_cases hs : root s
  · rw [cf_apply _ hs,cf_apply _ hs]; rfl
  · rw [cf_nonroot _ hs,cf_nonroot _ hs,mul_zero]

lemma vPsi_emb (r : K) (x : M K) : vPsi r (emb x) = ψ r x := by
  unfold vPsi
  rw [unit_eq]
  rfl

variable [CharP K 2]

lemma vStep_eq (v : Raw K) (r : D) (z : K) : vStep v r z = rawAct v (r,z) := by
  apply Prod.ext
  · funext i
    simp only [vStep,rawAct,sub_eq_add_neg,CharTwo.neg_eq]
    ring
  · funext s
    simp only [vStep,rawAct,Dform_pair,vRoot_eq,sub_eq_add_neg,CharTwo.neg_eq]
    split_ifs <;> ring

lemma vMove_emb (v : M K) (p : D × K) (hp : root p.1) :
    vMove (emb v) p = emb (folded p.1 p.2 v) := by
  simp only [vMove,folded,vStep_eq]
  split
  · rw [emb_T _ _ hp]
  · rw [emb_T _ _ ((pFlipRoot _).mpr hp),emb_T _ _ hp]

lemma vAct_emb {w : W K} (hw : valid w) (v : M K) : vAct w (emb v) = emb (act w v) := by
  induction w with
  | nil => rw [act_nil]; rfl
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := List.forall_mem_cons.mp hw
    rw [vAct,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,act_cons,
      ← vAct,ih hw,vMove_emb _ _ hp]

end RankOne.RawBridge
end

noncomputable section
namespace RankOne.RawBridge
open QME

variable {k : Type} [Field k]

def vBase (k : Type) [Field k] : Set (Raw (F k)) := {x |
  vInv x ∧ (∀ i, pole k 0 (x.1 i)) ∧ (∀ s, pole k 0 (x.2 s))}

def vConst (v : Raw (F k)) : Prop :=
  vInv v ∧ v ≠ 0 ∧ (∀ i, v.1 i ∈ Set.range (c k)) ∧ (∀ s, v.2 s ∈ Set.range (c k))

def vInt (w : W (F k)) : Prop := ∀ p ∈ w, vRoot p.1 ∧ pole k 0 p.2
def vLev (w : W (F k)) : Prop :=
  ∀ p ∈ w, vRoot p.1 ∧ p.1 1 = 0 ∧ (∀ i, 0 ≤ p.1 i) ∧ p.2 ∈ Set.range (c k)
def vSame (g h : Raw (F k) → Raw (F k)) : Prop := g '' vBase k = h '' vBase k
def vPos (g : Raw (F k) → Raw (F k)) (m : ℕ) : Prop :=
  ∃ w : W (F k), vInt w ∧ vSame g (vAct w ∘ vTor (t k) m)
def vG (r : F k) (w : List (Cell (F k))) := vAct (w.flatMap (cell r))
def vFlag (r : F k) (m : ℕ) (v : Raw (F k)) : Prop :=
  ∃ (w : List (Cell (F k))) (u : W (F k)) (z : k), dist (proj r w) m ∧ vInt u ∧
    vSame (vG r w) (vAct u ∘ vTor (t k) 2) ∧ z ≠ 0 ∧
    ∃ h ∈ vBase k, vAct u (rawE (-θ)) = c k z • v + t k • h

lemma vInt_iff (u : W (F k)) : vInt u ↔ integral u := by simp only [vInt,integral,vRoot_eq]
lemma vLev_iff (u : W (F k)) : vLev u ↔ lev u := by simp only [vLev,lev,vRoot_eq]

lemma vConst_emb (x : M (F k)) : vConst (emb x) ↔ constant x := by
  have he : emb x ≠ 0 ↔ x ≠ 0 := (map_ne_zero_iff _ emb_inj)
  rw [vConst,constant,vInv_emb,he]
  rfl

lemma vConst_ex {v : Raw (F k)} (hv : vConst v) : ∃ x, constant x ∧ emb x = v := by
  have he := emb_takeM hv.1
  exact ⟨_, (vConst_emb _).mp (he.symm ▸ hv),he⟩

lemma vBase_emb (x : M (F k)) : emb x ∈ vBase k ↔ x ∈ base k := by
  change (vInv (emb x) ∧ _ ∧ _) ↔ _
  rw [vInv_emb]
  rfl

lemma vBase_ex {v : Raw (F k)} (hv : v ∈ vBase k) : ∃ x ∈ base k, emb x = v := by
  have he := emb_takeM hv.1
  exact ⟨_, (vBase_emb _).mp (he.symm ▸ hv),he⟩

def transports (h : Raw (F k) → Raw (F k)) (g : M (F k) → M (F k)) : Prop :=
  ∀ x, h (emb x) = emb (g x)

lemma trans_image {h : Raw (F k) → Raw (F k)} {g : M (F k) → M (F k)}
    (hh : transports h g) : h '' vBase k = emb '' (g '' base k) := by
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨x,hx,rfl⟩ := vBase_ex hv
    exact ⟨_,⟨x,hx,rfl⟩,(hh x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_, (vBase_emb _).mpr hx,hh x⟩

lemma vSame_iff {h₁ h₂ : Raw (F k) → Raw (F k)} {g₁ g₂ : M (F k) → M (F k)}
    (h1 : transports h₁ g₁) (h2 : transports h₂ g₂) : vSame h₁ h₂ ↔ same g₁ g₂ := by
  rw [vSame, same, trans_image h1, trans_image h2]
  exact (Set.image_injective.mpr emb_inj).eq_iff

variable [CharP k 2]

lemma trans_G (r : F k) (w : List (Cell (F k))) : transports (vG r w) (G r w) :=
  vAct_emb (valid_g r w)

lemma trans_act {u : W (F k)} (hu : integral u) (m : ℕ) :
    transports (vAct u ∘ vTor (t k) m) (act u ∘ tor (t k) m) := by
  intro x
  rw [Function.comp_apply,Function.comp_apply,vTor_emb,vAct_emb hu.valid]

lemma vPos_iff {h : Raw (F k) → Raw (F k)} {g : M (F k) → M (F k)}
    (hh : transports h g) (m : ℕ) : vPos h m ↔ pos g m := by
  constructor
  · rintro ⟨w,hw,he⟩
    have h := (vInt_iff _).mp hw
    exact ⟨w,h,(vSame_iff hh (trans_act h m)).mp he⟩
  · rintro ⟨w,hw,he⟩
    exact ⟨w,(vInt_iff _).mpr hw,(vSame_iff hh (trans_act hw m)).mpr he⟩

lemma vFlag_iff (r : F k) (m : ℕ) (x : M (F k)) : vFlag r m (emb x) ↔ flag r m x := by
  constructor
  · rintro ⟨w,u,z,hd,hu,hs,hz,h,hh,he⟩
    have hi := (vInt_iff _).mp hu
    obtain ⟨y,hy,rfl⟩ := vBase_ex hh
    refine ⟨w,u,z,hd,hi,(vSame_iff (trans_G _ _) (trans_act hi 2)).mp hs,hz,y,hy,?_⟩
    rw [← emb_E _ ((root_neg_iff _).mpr root_theta),vAct_emb hi.valid,← map_smul,
      ← map_smul,← map_add] at he
    exact emb_inj he
  · rintro ⟨w,u,z,hd,hu,hs,hz,h,hh,he⟩
    refine ⟨w,u,z,hd,(vInt_iff _).mpr hu,(vSame_iff (trans_G _ _) (trans_act hu 2)).mpr hs,
      hz,emb h,(vBase_emb _).mpr hh,?_⟩
    rw [← emb_E _ ((root_neg_iff _).mpr root_theta),vAct_emb hu.valid,he,map_add,map_smul,map_smul]

end RankOne.RawBridge
end

noncomputable section
namespace RankOne.RawBridge
open QME

def goal (k : Type) [Field k] (r r' : F k) : Prop :=
  (∀ (w : List (Cell (F k))) (m : ℕ), dist (proj r w) m →
    vPos (vG r w) m ∧ ((vSame (vG r w) id ∨ vPos (vG r w) 2) ↔ m ≤ 2)) ∧
  (∀ v : Raw (F k), vConst v →
    (vFlag r 2 v ↔ ∃ (x y z d : k) (b : Bool), d ≠ 0 ∧
      v = c k d • vAct ((if b then sw (F k) else []) ++ upper r' (c k x) (c k y) (c k z))
        (rawE (-θ)))) ∧
  ∃ u : W (F k), vLev u ∧ (∀ v : Raw (F k), vInv v → vPsi r' (vAct u v) = vPsi 0 v) ∧
    ∀ v : Raw (F k), vConst v →
      (vFlag r 1 v ↔ ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧
        v = vAct u (c k x • rawE (-a 13) + c k y • rawE (a 0)))

variable {k : Type} [Field k] [CharP k 2]

lemma chartBridge (v : M (F k)) (r : F k) (x y z d : k) (b : Bool) :
    emb v = c k d • vAct ((if b then sw (F k) else []) ++ upper r (c k x) (c k y) (c k z))
        (rawE (-θ)) ↔
      v = c k d • act ((if b then sw (F k) else []) ++ upper r (c k x) (c k y) (c k z))
        (E (-θ)) := by
  have ht : valid (if b then sw (F k) else []) := by
    split
    · exact valid_sw
    · simp [valid]
  rw [← emb_E _ ((root_neg_iff _).mpr root_theta),vAct_emb (valid_append ht (valid_upper _ _ _ _)),
    ← map_smul,emb_inj.eq_iff]

lemma pencilBridge (v : M (F k)) (u : W (F k)) (hu : valid u) (x y : k) :
    emb v = vAct u (c k x • rawE (-a 13) + c k y • rawE (a 0)) ↔
      v = act u (c k x • E (-a 13) + c k y • E (a 0)) := by
  rw [← emb_E _ (show root (-a 13) by decide +kernel),
    ← emb_E _ (show root (a 0) by decide +kernel), ← map_smul, ← map_smul, ← map_add,
    vAct_emb hu,emb_inj.eq_iff]

theorem from_internal (r r' : F k)
    (h : (∀ (w : List (Cell (F k))) (m : ℕ), dist (proj r w) m →
      pos (G r w) m ∧ ((same (G r w) id ∨ pos (G r w) 2) ↔ m ≤ 2)) ∧
    (∀ v : M (F k), constant v →
      (flag r 2 v ↔ ∃ (x y z d : k) (b : Bool), d ≠ 0 ∧
        v = c k d • act ((if b then sw (F k) else []) ++ upper r' (c k x) (c k y) (c k z))
          (E (-θ)))) ∧
    ∃ u : W (F k), lev u ∧ (∀ v : M (F k), Mirror v v → ψ r' (act u v) = ψ 0 v) ∧
      ∀ v : M (F k), constant v →
        (flag r 1 v ↔ ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧
          v = act u (c k x • E (-a 13) + c k y • E (a 0)))) :
    goal k r r' := by
  obtain ⟨hd,h2,u,hu,hψ,h1⟩ := h
  refine ⟨?_,?_,u,(vLev_iff _).mpr hu,?_,?_⟩
  · intro w m hw
    rw [vPos_iff (trans_G _ _),vSame_iff (trans_G _ _) (show transports id id from fun _ => rfl),
      vPos_iff (trans_G _ _)]
    exact hd _ _ hw
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := vConst_ex hv
    rw [vFlag_iff, h2 _ hx]
    simp_rw [chartBridge]
  · intro v hv
    rw [← emb_takeM hv]
    have h := (vInv_emb (takeM v)).mp (by rw [emb_takeM hv];exact hv)
    rw [vAct_emb (show valid u from fun p hp => (hu p hp).1),vPsi_emb,vPsi_emb,hψ _ h]
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := vConst_ex hv
    rw [vFlag_iff,h1 _ hx]
    simp_rw [pencilBridge _ u (fun p hp => (hu p hp).1)]

end RankOne.RawBridge
end
