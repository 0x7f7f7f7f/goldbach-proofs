import Conjectures.LanglandsBridges.HighestRootCommonFibres.SmallScale
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Conj

noncomputable section
open scoped Classical
namespace HRC.Fund
open EIC
open ERL (F O inc tau)

variable {n : ℕ} {k : Type} [Field k]

-- The number d counts diagonal steps, so the scalar on each fundamental
-- block is independent of the intervening row operations.
structure Track (i : Fin n) (d : ℕ) (g : Op (F k)) (f : X n k → X n k) : Prop where
  surj : Function.Surjective f
  hom : ∀ c : F k, ∀ w, f (c • w) = c • f w
  pos : ∀ r, Block n r → ∀ v, proj n k r (g v) = factor k i r ^ d • f (proj n k r v)
  neg : ∀ r, Block n r → ∀ v w, pair (dual n k r (g v)) (f w) =
    (factor k i r)⁻¹ ^ d * pair (dual n k r v) w
  emb : ∀ r, Block n r → ∀ w, g (embed n k r w) = embed n k r (factor k i r ^ d • f w)
  fixed : ∀ r, Rt r → Quiet n r → ∀ v,
    coord (g v) r = (tau k ^ (-ip (beta i) r)) ^ d * coord v r
  rem : ∀ r, Block n r → ∀ v l, rest n r (g v) l = rest n r v l
  bracket : ∀ v, g * ad v = ad (g v) * g

variable {i : Fin n} {d e : ℕ} {g g' : Op (F k)} {f f' : X n k → X n k}

theorem Track.one (i : Fin n) : Track i 0 (1 : Op (F k)) id where
  surj := Function.surjective_id
  hom := fun _ _ => rfl
  pos := by intros; simp
  neg := by intros; simp
  emb := by intros; simp
  fixed := by intros; simp
  rem := fun _ _ _ _ => rfl
  bracket := by intros; simp

theorem Track.mul (h : Track i d g f) (h' : Track i e g' f') :
    Track i (d+e) (g*g') (fun w => f (f' w)) where
  surj := h.surj.comp h'.surj
  hom := by intro c w; rw [h'.hom,h.hom]
  pos := by
    intro r hr v
    rw [mul_apply_eq_comp,h.pos _ hr,h'.pos _ hr,h.hom,pow_add,smul_smul]
  neg := by
    intro r hr v w
    rw [mul_apply_eq_comp,h.neg _ hr,h'.neg _ hr,pow_add,mul_assoc]
  emb := by
    intro r hr w
    rw [mul_apply_eq_comp,h'.emb _ hr,h.emb _ hr,h.hom,pow_add,smul_smul]
  fixed := by
    intro r hr hq v
    rw [mul_apply_eq_comp,h.fixed _ hr hq,h'.fixed _ hr hq,pow_add,mul_assoc]
  rem := by
    intro r hr v j
    rw [mul_apply_eq_comp,h.rem _ hr,h'.rem _ hr]
  bracket := by
    intro v
    rw [mul_assoc,h'.bracket,← mul_assoc,h.bracket,mul_assoc,mul_apply_eq_comp]

theorem Track.dilation (hn : n = 2 ∨ n = 3) (i : Fin n) :
    Track i 1 (scale k (beta i)) diag where
  surj := diag_surj
  hom := diag_hom
  pos := by intro r _ v; rw [pow_one,proj_scale hn]
  neg := by intro r _ v w; rw [pow_one,dual_scale hn]
  emb := by intro r hr w; rw [pow_one,embed_scale hn i hr]
  fixed := by intro r _ _ v; rw [pow_one,coord_scale]
  rem := fun _ _ _ _ => rfl
  bracket := scale_ad k _

variable [NeZero (2 : F k)]

theorem Track.elementary (hn : n = 2 ∨ n = 3) (i : Fin n) {a b : Fin n} (hab : a ≠ b)
    (z : O k) : Track i 0 (shear a b z) (fun w => row w (a,b,z)) where
  surj := row_surj _ _ _ hab
  hom := row_hom _ _ _
  pos := by intro r hr v; rw [pow_zero,one_smul,proj_shear hn hr hab]
  neg := by
    intro r hr v w
    rw [pow_zero,one_mul,dual_shear hn hr hab,pair_row hab]
  emb := by intro r hr w; rw [pow_zero,one_smul,embed_shear hn hr hab]
  fixed := by intro r hr hq v; rw [pow_zero,one_mul,quiet_shear hn hab hr hq]
  rem := by intro r hr v j; exact rest_x hn hr a b _ v j
  bracket := HRC.x_ad (Aroot_rt hn hab) _

private theorem track_rows (hn : n = 2 ∨ n = 3) (i : Fin n) (l : List (E n k))
    (hl : ∀ p ∈ l, p.1 ≠ p.2.1)
    (g : Op (F k)) (f : X n k → X n k) (h : Track i 0 g f) :
    Track i 0 ((l.map incRow).foldl (fun m p => x p.1 p.2 * m) g)
      (fun w => l.foldl row (f w)) := by
  induction l generalizing g f with
  | nil => exact h
  | cons p l ih =>
    rcases p with ⟨a,b,z⟩
    have hab : a ≠ b := hl _ (List.mem_cons_self ..)
    simp only [List.map_cons,List.foldl_cons,shear_inc hn hab]
    exact ih (fun p hp => hl _ (List.mem_cons_of_mem _ hp)) _ _
      ((Track.elementary hn i hab z).mul h)

theorem track_word (hn : n = 2 ∨ n = 3) (i : Fin n) (l : List (E n k))
    (hl : ∀ p ∈ l, p.1 ≠ p.2.1) :
    Track i 0 (word (l.map incRow)) (fun w => l.foldl row w) :=
  track_rows hn i l hl 1 id (Track.one i)

def body (i : Fin n) : T n k → Op (F k)
  | [] => 1
  | l :: h => body i h * (scale k (beta i) * word (l.map incRow))

theorem track (hn : n = 2 ∨ n = 3) (i : Fin n) (h : T n k)
    (hh : ∀ l ∈ h, ∀ p ∈ l, p.1 ≠ p.2.1) :
    Track i h.length (body i h) (small h) := by
  induction h with
  | nil => exact Track.one i
  | cons l h ih =>
    exact (ih (fun e he => hh _ (List.mem_cons_of_mem _ he))).mul
      ((Track.dilation hn i).mul (track_word hn i l (hh _ (List.mem_cons_self ..))))

omit [NeZero (2 : F k)] in
theorem large_body (q : ℕ) (i : Fin n) (h : T n k) :
    large q i h = body i h * scale k (q • delta i) := by
  unfold large
  generalize scale k (q • delta i) = g
  induction h generalizing g with
  | nil => simp [body]
  | cons l h ih => rw [List.foldl_cons,ih,body,← mul_assoc]

end HRC.Fund
