import Conjectures.TriangleLogSaving.Rg02
import Conjectures.TriangleLogSaving.Rq10.PageCore


section
/- SPDX-License-Identifier: Apache-2.0
   Linear inversion for the JG11 tag and RG02 label, based on the
   dual formula of JG11.Decoder and RGTwo.stripeIndicator. -/
noncomputable section
open Finset PhaseRows JR11Code JG11
open scoped Classical
namespace RQTenPub

def weights : List (ℕ × ℕ) :=
  [(166,0x1a95922c47460d718964eabab011ca1d4945c9476bb),
   (168,0x34e2b06a76907f0a8256f4cecd5542ecb8ca147358a),
   (164,0x1f578d8045a311421d8f623ce419a3c0fecc858f57c),
   (165,0x346b2efc6b75866e82f0ff8b11dec4fb4c1fe0fa30),
   (169,0x10),
   (170,0x30),
   (163,0x1fff5f58944f6fc1dccd4557e1becefc2597d196e4),
   (158,0x3a2d627ff3d52f77de43822d943ef7b81f2db159197),
   (162,0xcf6a9e327c0d4bb163fb69976744ad7021f6c171fb),
   (161,0x233802efcd1bee0462bfcca89468bf673564108e6b0),
   (160,0x1f9211c2c9f1e79865d6f05dbad18f05db20d7efef4),
   (159,0x1721760c71e139e9f00cedc27146a90f32d7738a85f),
   (156,0x13f06ffdb1ac83635ae443e970a8d48ea6d3d47c13d),
   (155,0x2c191f84f90d456e38d1567779324bbe1fdcfd0e5e0),
   (154,0x308868c4910766f05a401b879c46975a1ee41134c5f),
   (148,0x3949cdbf07340d20dd30db60923d7944b08aa2fb8fa),
   (157,0x80cf2fda3107eb765b84fc296c139fcf6f218a6420),
   (151,0x36adca5ee6bdba8ceb03c6f7438c756f248f6abd3d),
   (152,0x3217a774c0b631df570b9ea4654cb0923245f0d6fd2),
   (150,0x976ad15e402807c13f43fd0c2b6476b23653d17b43),
   (147,0x139417eeabb8c313f644a3381fa181d23e269b7d3c8),
   (153,0x397e487fdd7476a98f55dcd894e33c5bb9ba6a1c3a9),
   (149,0x5fcef8f99602c5562064095f6f9d5d0aaa317a28fb),
   (142,0x2a4fd657b0b3c4de04a91ae7a6b8075898e6e6bc14f),
   (146,0x2fb319d6e68ccddb23ef5c71adef477471d6c751628),
   (145,0x22dd7f38ca4bef7d237e5391e02db4c9879b080d16f),
   (141,0x35086153b583efb42d0ef832ccfa33561d07a974ea1),
   (144,0x53d0f0b86eb732c239f254aef65260e3d93e5a9e88),
   (136,0x1f7c70627a09b8f0bdae94ac9e69060f6c22f7f4c64),
   (143,0x380063ab1d79d591a442147712afb9166d047166b32),
   (137,0x1db49b267170aaf3383868d9c10c93d2986e9efdc4f),
   (138,0xf77ef793ab8c237885e664880ff91cf7dc56cb1829),
   (139,0x19318f5a0419e2d64f775bda397e7e9c501f8a67b93),
   (140,0x29e83deeda061208e680c286eeef4a106757f182726),
   (133,0xfdcdeb77ed42e5a919184d916caf10019bf800b5d3),
   (134,0x3dabbadd415cf28452660446190d5e092001a36eacd),
   (135,0x2665e32bb1f2bb540ec848219f54d247cfbf66a8337),
   (131,0xea35f76319e0cb5b7db1f44e2277edd90e8729c95a),
   (129,0x34e8fcf57e2d3e03795d75f8486083dc066a28ba526),
   (128,0x3d64cdc91dfd01e992130d26cd7f8c900289eb73ca1),
   (127,0xfa7cb384d564c5122105247bf55dcbaeb2c9292438),
   (132,0x148beb5f6c2eb3ad310c59294ebb903bd03d11fac8f),
   (124,0x183c35888fc8ac4ed751e4b30efef711083a56050f4),
   (130,0x3fef414fdb170b866717c2e7b4c217c9e91fbb6a1e3),
   (126,0x116cc6bf867896320a005dfe35833a46b38dc5a8305),
   (119,0x26fc600290c48dfcd199b3b772e46d9e5c633501b75),
   (123,0xda74a1461e3fd58c7a697ec7396022bb1b65cce02b),
   (120,0x1006d13f92c0957e85f5267b3875519b8a317ff0e76),
   (116,0x2740ad28c575feef438f0354d14cba1165f83132bcf),
   (118,0x3cc8be2e66c9fe30737c3e131a11aaf29fe83580be6),
   (125,0x20c1b0f6a10e1ab264e94009492791053be877d4736),
   (122,0x30bcd351b51c3ae911ca4d42b452731a2e5dc6e1cd9),
   (121,0x13c3ac66834e7b49dbb62c416c33636ce9dd32422),
   (111,0x3552a269a0b6477e61b7a9820fb8d45fb924960d00),
   (117,0x20163361ce61d574e6bcc7ad1cb80b8b345566ce0a3),
   (115,0x299b17784259050e28389f860f6e8aa9f078c82a821),
   (114,0x38438ccd920572fb1905f2c6db24b61decbfdf15b8a),
   (112,0x26d6028c7154f24feeae1bfa667392fcb336c088cf),
   (113,0x26879dadc10ac0fb0390abc7b99625872857314dcf5),
   (110,0xd8929fe8467496ffd68ce179d4ddd7e688d4855aca),
   (108,0x3dec144c146ca31566ba2b45c2699d9201e72d998bb),
   (107,0x145d2b93f94d355b7bb3cb4822cf3a1727e9d358083),
   (109,0x234e02a5c5bd132bdac782ce58d9e88c93392a3187d),
   (106,0x294c3811e8fdc691dd4de277dba0835d87d440f5920),
   (104,0xf7ad48df348e663f2be6dbffff6082d1691b900822),
   (103,0x287b62cf2d59d4bdc129cb5c7f1b1f39c7e7a825a6),
   (102,0x2895090f26fa5b933fa9a989d79e463847163e62d63),
   (105,0x1b49710f173675b3b9637bceba615f6fa74a715c0b4),
   (100,0x2c632da4c178c9ec3535e6b1d14c2a13f9b74f332d5),
   (99,0xbd5195cee458e325bc4cf414375e3593b978695ee),
   (101,0x3b1dca4f896bf8f25ea889281276d953e89bb3bc2ca),
   (98,0x34134adc162b80bc33dc65eaab92d909748644f93b9),
   (97,0x15b3f83f0a6157a2b4d2319dc617a7371107c12b27b),
   (94,0x3547d778524104b61b23e3dc1677c05eb4b215e6b89),
   (96,0x2f14cb2c16b54f0b036f75ece3948c1241bae6d56cb),
   (95,0x1ff0993bc7c638ab608a39f18a62ce11bf306015fb8),
   (93,0x244d8502da1b064131fa38234c976606e0355992093),
   (91,0x21159162a42aa0cd0188e3b5de470dcb54e38a3e88a),
   (90,0x3ad3e90fd9436eb1aae0cc2d6fed45c4e9195de82e6),
   (89,0x1d4453265848ab643329f7a5c2b737d46804e67f90c),
   (87,0x63c53dab9d02bb8a9c55def4b991166586893357d5),
   (92,0x5a1b29b7d28a26b61bb7815484193f8aa6637d23b3),
   (88,0x17717298707eceb6755d8ab31a692432b21af7e39f8),
   (85,0x15c51e3357c3531e0cd111fe618b9d7f72f1a0210bc),
   (86,0x46f1ab2338b10efa3b6679a09f976992d7b5d3c760),
   (83,0x2e1351e4d1e1f9270992863b932728efe2484b1677f),
   (84,0x4a2d60864bc61a207ea5d6bfa63bf9df2dc93a962),
   (78,0x1404c7b9317e839a5a58a8eeca9aa1ab176835866b),
   (82,0x104cd37b6f89115ce8f871f7e45a20f48a8d4c98808),
   (79,0x380588a8bbe8e880366e12e68fac011d258e19841b),
   (81,0x356e09d09188564f18d530d44ad3d067a3731cf5b86),
   (80,0x4bb29de2e5a3455d69c10aaf7d5b3b065d40dc2d9c),
   (77,0xbe13061196b8af9e52a7e077d13c5b4952ed12884a),
   (75,0x145ba1c19bfdb06963f2206743329963db98f79eb30),
   (76,0x26142a05cd488cae9e22cc0d00e17deecc399777111),
   (71,0x513ed2c634d4ad7e2bbb4c008300f05676a847ea3b),
   (73,0x260948023b2fb7125a50ff0521f823a8ecee747c464),
   (70,0x26a69349bdc7a2f04ca1a41c6594b9b9b528dd6178b),
   (74,0x19a4c35934e058ecec9dbf344557a275b0aea770dcf),
   (72,0x374360c557ffadaecedccc4951cce5186279d878a24),
   (69,0x281cb2a73d21bdd33dc2c3ea34d72689909d79c21ef),
   (68,0x4ac8f870a8c7e2acc8ecc83e0b7df859e073d8daae),
   (66,0x29880ac6fef252fec9b531f1409c1e4ee2fcec8095a),
   (65,0x10441d7197fe514e336e23c93e0da5876cf4d326ed),
   (67,0x17acdb5419ad32135f2fb02002451d89577c6378e14),
   (64,0x32ae2495fba48476733e4c962706d9fe5448a1247a6),
   (63,0x1d444c942874c2f2a891fa0f386e5943a8a2393f83e),
   (60,0xe173a0832c49d54be3d0d051c8c5dfb4c4913a4663),
   (59,0x23c92a9cab552e03c69bb219c1d5b640b0389f07f1e),
   (62,0xc9adcd53a478ad7705437736df3831c11ad15c6fb6),
   (58,0x2d68061036b959e331f0c4e18985e2c9f0ba4d0f3ed),
   (61,0x32779db29bcb1b0ea8ba55fcafe39a502b82ecd0e7b),
   (56,0x35583093b758e898d36f453bc45d41ad1e42cd949b9),
   (51,0x1b70dc05dfb1798fd941c61b88d7a8a449b333491f9),
   (57,0x2c4916c46e51f0a97d14ad323341037aadf72524df8),
   (55,0x1ebaae59101f62f0a2e4fd97f67b909196ad3af4062),
   (49,0x372a0eb4abe623a517e0a4483c1b74a7da6ea6e3394),
   (53,0x1bae2de50135c20a4d06ac762ca881c792162db3fc4),
   (50,0x21dca33b4c26dd3588affdf0803f816a2bf3720af72),
   (52,0x1dcc2c68fcec81e2fbfcc3b00802cc1e8d0f4a441cf),
   (48,0x38aca8ef7f6f7c80f5ca34dd63fb6366b1543a27da0),
   (54,0x3279f9f8f2c08cc2da0cf289121e96599da7de300cc),
   (43,0x18fa0ad65a99324cf43b389c233a5ada7d935f1d951),
   (47,0x36341820bf7f129d8de9093e995b7096ba14569caf3),
   (45,0x215595cbb73e71f2ed1d2465446ec976b59693d597e),
   (42,0xae1b1866e942bdc31c65a34747be4801f0ec96a85e),
   (41,0xd8034618e10b03ce0a8f5b8aa3ed6116ac673e02d7),
   (46,0x368646a6d8a43532c58b3f7d3f6688607362fd1cc9c),
   (44,0x1ba118a0c22d2b0f5fc9c8b28af7cc71e932b587981),
   (40,0x3fbc4e0d9f22efce3c01111c85704d0e82e31f37a10),
   (38,0x30fcaa6de7e9684d4be5b124f0727f7e13516aa1c21),
   (39,0x3e88862eeb74ede1418fc24b2193c56906f2048bc01),
   (37,0x106ebce22f31ccede7881463c7d0090ce2de5154070),
   (35,0xc4523a3e1ed03c20f37aa580e1b95fc23b06f0580d),
   (36,0x8ee5f81d00dc36f2bd300f71ac8e6418afa3cd7a4a),
   (33,0xd09470be61faab46b2a78ad137f092095ca8157a87),
   (34,0x22f5094fe19a444b7741df41927963c2bef38ade545),
   (32,0x6efbbad2a1b70cc7ef6cd4ccfdd27c347391ba38b8),
   (30,0x35554de674e89b1fe3435bb5888c5e5e521a2d04119),
   (25,0xb1452eac4da7cd0d9d560f5ecee0f601db713312f0),
   (31,0x2d63928ca548a7ecf121d993a36486e69e02fc6df01),
   (29,0x3cc328f0d582a47713ff0ff1c121886254174748872),
   (28,0x22552d8d2a9b0e4f0f814b1c21e24ea56d8912daa8b),
   (27,0x370d079f8c9d1e761187b19402c6817aba5c5136a14),
   (24,0xd3903d5e68d2e789b8735e4fd8a1797cd0d0fe6785),
   (20,0x1197fde15337c1d0f1f2aff2f0e0a7a94f16ae2da90),
   (26,0x2c14ec97812496ccc53eb5fc9bc991b685175bdc8a6),
   (21,0x30f65ca716f6260f008a83f57c10a70127445fd0a2),
   (18,0x3d1194763edd29bc61feefaaa7e8e6f33a318f257fa),
   (23,0x28d53fb4da0633b58a2a27031ac08ef35c0af793c2b),
   (17,0x2579c1e32df7781517f326a2ff697bee9a490c1f6c1),
   (19,0x150e1f740fab495fba39e8e448558b15d0375433ad8),
   (16,0x1229a3034e49295198ab3ca96e618d0603f7ab3f351),
   (22,0x3dd5e174f1e55dc0402b0f5ead7569c9df074e8348e),
   (11,0xddc9f10cc8de47aea934375470dae10e04664b692b),
   (15,0x105117d526c5b644b31e0bb173af9169ed6b93076b),
   (12,0x3a39d4ab3d7492c9a8ff2f558ef5d402ef34596379b),
   (14,0x367b4cea4e98dd25dbe3d951f475aaf5361d122227f),
   (13,0x3b08c1fca7370b5b70f413f44f22a7af36e537cbe08),
   (9,0x3992ebca5ed3c45d159f9e66ee5cc2119f0b783e498),
   (10,0x18f249c7702c31c60c7add807bdb7d1c267c92ac9e8),
   (8,0x382a2d3ff4dc0bcb2d01b4a5b85aac3b18bdba43cc3),
   (7,0x1f08970dd356b14477d3f7b790f6318ff9ac254e598),
   (4,0xe358d26f564d5334b6c02abb22508d58dd27afdcdc),
   (6,0xb184a4ffb6aeb043cd606bcb47e6c5a8f4996305a5),
   (5,0x380e0d7edb096191dfd90ce9b43bb88233b6c7474dc),
   (2,0x2bf777ea8727afeaf7e7bdf72be6da5c6ff975ecd74),
   (0,0xa357ce76eaa02504135a33340c47970260a2c54cf6),
   (3,0x3f9b2bf9c0f255c1d79c339fb4cc3a47c0e28c37292),
   (1,0x25236aab594b99587c837922c663f4aaf432d506d34)]

def feature (x k : ℕ) : Bool :=
  if k < 169 then (tag x).testBit k else (RGTwo.code x).testBit (k-169)

def scatter (x : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun a z => (if feature x a.1 then a.2 else 0) ^^^ z) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
lemma basis : ∀ x ∈ D, scatter x weights = if x = 170 then 2^170-1 else unit x := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma zero167 : ∀ x ∈ D, (tag x).testBit 167 = false := by decide +kernel

lemma kern : ker.testBit 167 = true := by decide +kernel

def cells (i : ℕ) := (List.range 171).filter fun x => (incident x).testBit i

lemma cells_set (i : ℕ) : (cells i).toFinset = row i := by
  ext x
  rw [List.mem_toFinset,cells,List.mem_filter,List.mem_range]
  exact ⟨fun h => (incident_iff (mem_range.mpr h.1) i).mp h.2,
    fun h => ⟨mem_range.mp (mem_filter.mp h).1,(incident_iff (mem_filter.mp h).1 i).mpr h⟩⟩

lemma cells_nd (i : ℕ) : (cells i).Nodup := List.nodup_range.filter _

def codeList (σ : ℕ → ℕ) (l : List ℕ) := l.foldr (fun x a => tag (σ x) ^^^ a) 0
def raw (σ : ℕ → ℕ) (i : ℕ) := codeList σ (cells i)
def price (σ : ℕ → ℕ) (i : ℕ) :=
  min (decode (raw σ i)).card (decode (raw σ i ^^^ ker)).card

lemma digits (σ : ℕ → ℕ) (i : ℕ) (l : List ℕ) (h : l.Nodup) :
    dig (codeList σ l) i = ∑ x ∈ l.toFinset, dig (tag (σ x)) i := by
  induction l with
  | nil => simp [codeList,digit_zero]
  | cons x l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, sum_insert (by simpa using ha)]
    change dig (tag (σ x) ^^^ codeList σ l) i = _
    rw [digit_xor, ih hl]

lemma raw_digits (σ : ℕ → ℕ) (i k : ℕ) :
    dig (raw σ i) k = ∑ x ∈ row i, dig (tag (σ x)) k := by
  rw [raw,digits σ k _ (cells_nd i),cells_set]

end RQTenPub
end
end

section
noncomputable section
open Finset PhaseRows JR11Code
open JG11 (K dig digit_xor digit_zero digit_unit)
open scoped Classical
namespace RQTenPub

variable {A B : Finset ℕ}

def stat (A : Finset ℕ) (i : ℕ) := ∑ x ∈ A, if feature x i then (1 : K) else 0

lemma scatter_eval (A : Finset ℕ) (a : ℕ × ℕ) (l : List (ℕ × ℕ)) (j : ℕ) :
    (∑ x ∈ A, dig (scatter x (a :: l)) j) =
      stat A a.1 * dig a.2 j + ∑ x ∈ A, dig (scatter x l) j := by
  rw [stat,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  change dig ((if feature x a.1 then a.2 else 0) ^^^ scatter x l) j = _
  rw [digit_xor]
  split <;> simp [digit_zero]

lemma equal_scatter (ab : ∀ i, stat A i = stat B i) (l : List (ℕ × ℕ)) (j : ℕ) :
    (∑ x ∈ A, dig (scatter x l) j) = ∑ x ∈ B, dig (scatter x l) j := by
  induction l with
  | nil => simp [scatter,digit_zero]
  | cons a l ih => rw [scatter_eval,scatter_eval,ab,ih]

def occ (A : Finset ℕ) (j : ℕ) : K := if j ∈ A then 1 else 0

lemma at_digit (j : ℕ) (hj : j < 170) (sa : A ⊆ D) :
    (∑ x ∈ A, dig (scatter x weights) j) = occ A j + occ A 170 := by
  have total (y : ℕ) : (∑ x ∈ A, if x = y then (1:K) else 0) = occ A y := by
    rw [sum_ite_eq',occ]
  rw [← total,← total,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  rw [basis x (sa hx)]
  by_cases e : x = 170
  · subst x
    have nj : 170 ≠ j := by omega
    rw [ite_eq_left rfl,dig,Nat.testBit_two_pow_sub_one]
    simp [hj,nj]
  · simp [e,digit_unit]

lemma occEq {j : ℕ} : occ A j = occ B j ↔ (j ∈ A ↔ j ∈ B) := by
  by_cases a : j ∈ A <;> by_cases b : j ∈ B <;> simp [occ,a,b]

lemma determines (sa : A ⊆ D) (sb : B ⊆ D) (ab : ∀ i, stat A i = stat B i) :
    A = B ∨ A = D \ B := by
  have digit (j : ℕ) (hj : j < 170) : occ A j + occ A 170 = occ B j + occ B 170 := by
    rw [← at_digit j hj sa,← at_digit j hj sb,equal_scatter ab]
  by_cases t : occ A 170 = occ B 170
  · left
    ext j
    by_cases dj : j ∈ D
    · have h : j < 171 := mem_range.mp dj
      apply occEq.mp
      by_cases e : j = 170
      · rwa [e]
      have u := digit j (by omega)
      rw [t] at u
      exact add_right_cancel u
    · exact iff_of_false (fun m => dj (sa m)) (fun m => dj (sb m))
  right
  ext j
  rw [mem_sdiff]
  by_cases dj : j ∈ D
  · rw [and_iff_right dj]
    have h : j < 171 := mem_range.mp dj
    by_cases e : j = 170
    · subst j
      by_cases aa : 170 ∈ A <;> by_cases bb : 170 ∈ B <;> simp [occ,aa,bb] at t ⊢
    have bad : occ A j ≠ occ B j := by
      intro v
      have u := digit j (by omega)
      rw [v] at u
      exact t (add_left_cancel u)
    rw [ne_eq,occEq] at bad
    tauto
  · exact iff_of_false (fun m => dj (sa m)) (fun m => dj m.1)

lemma images (sa : A ⊆ D) (sb : B ⊆ D) (ab : ∀ i, stat A i = stat B i) :
    A.image q = B.image q ∨ A.image q = rowset \ B.image q := by
  rcases determines sa sb ab with h|h
  · left; rw [h]
  · right
    rw [h,← imageQ]
    ext y
    constructor
    · intro a
      obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      obtain ⟨xd,nb⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ xd,?_⟩
      intro b
      obtain ⟨z,hz,v⟩ := mem_image.mp b
      exact nb (distinct (sb hz) xd v ▸ hz)
    · intro a
      obtain ⟨m,n⟩ := mem_sdiff.mp a
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,fun u => n (mem_image_of_mem _ u)⟩)

end RQTenPub
end
end

section
noncomputable section
open Finset JR11Code
open PhaseRows (rowset)
open JG11 (K dig tag digit_xor digit_zero slice decode ker row slsub sleven dual projected_slice)
open scoped Classical
namespace RQTenPub

variable {A B : Finset ℕ} {σ : ℕ → ℕ}

lemma tagSum (sa : A ⊆ D) (i : ℕ) :
    (∑ x ∈ A,dig (tag x) i) = ((slice i ∩ A.image q).card : K) := by
  have hh : slice i ∩ A.image q =
      (A.image q).filter (· ∈ slice i) := by ext x; simp [and_comm]
  rw [hh,← sum_boole,sum_image (show Set.InjOn q (↑A : Set ℕ) from distinct.mono sa)]
  exact sum_congr rfl fun x hx => (RGTwo.stripeIndicator (sa hx) i).symm

lemma stripe_eq {x : ℕ} (hx : x ∈ D) (j : ℕ) :
    (if q x ∈ RGTwo.stripe j then (1 : K) else 0) = dig (RGTwo.code x) j := by
  have he : q x ∈ RGTwo.stripe j ↔ (RGTwo.code x).testBit j = true := by
    constructor
    · intro h
      obtain ⟨z,hz,e⟩ := mem_image.mp h
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      rwa [← distinct hz hx e]
    exact fun h => mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  simp only [he,dig]

lemma colourSum (sa : A ⊆ D) {u : Finset ℕ} (hu : u ⊆ range 169)
    (hc : cut u = A.image q ∨ cut u = rowset \ A.image q) (i : ℕ) :
    (∑ x ∈ A,dig (RGTwo.code x) i) = 0 := by
  have hh : RGTwo.stripe i ∩ A.image q =
      (A.image q).filter (· ∈ RGTwo.stripe i) := by ext x; simp [and_comm]
  have h := RGTwo.nullCut hu hc i
  rw [hh,← sum_boole,sum_image (show Set.InjOn q (↑A : Set ℕ) from distinct.mono sa)] at h
  exact (sum_congr rfl fun x hx => (stripe_eq (sa hx) i).symm).trans h

lemma moved (perm : D.image σ = D) {x : ℕ} (hx : x ∈ D) : σ x ∈ D :=
  by
  have h := mem_image_of_mem σ hx
  rw [perm] at h
  exact h

lemma perm_inj (perm : D.image σ = D) : Set.InjOn σ (↑D : Set ℕ) :=
  injOn_of_card_image_eq (congrArg Finset.card perm)

lemma clean (perm : D.image σ = D) (i : ℕ) : (raw σ i).testBit 167 = false := by
  have d : dig (raw σ i) 167 = 0 := by
    rw [raw_digits]
    apply sum_eq_zero
    intro x hx
    simp only [dig,zero167 _ (moved perm (mem_filter.mp hx).1),Bool.false_eq_true,↓reduceIte]
  cases h : (raw σ i).testBit 167
  · rfl
  · simp [dig,h] at d

lemma rebuild {a : ℕ} (z : a.testBit 167 = false) {u : Finset ℕ}
    (ch : u = decode a ∨ u = decode (a ^^^ ker)) {k : ℕ} (hk : k < 169) :
    (if k ∈ u then (1:K) else 0) + (if 167 ∈ u then dig ker k else 0) = dig a k := by
  rcases ch with rfl|rfl
  · simp [decode, hk,z,dig]
  · simp only [decode,mem_filter,mem_range,hk,true_and,Nat.testBit_xor,z,kern,dig]
    cases a.testBit k <;> cases ker.testBit k <;>
      decide

def balanced (τ : ℕ → ℕ) := ∀ i ∈ range 175, ∀ k : ℕ,
    (∑ x ∈ row i, dig (RGTwo.code (τ x)) k) = 0

lemma balanced_of (color : ∀ x ∈ D, RGTwo.code (σ x) = RGTwo.code x) : balanced σ := by
  intro i hi k
  have sr : row i ⊆ D := filter_subset _ _
  refine Eq.trans ?_ (colourSum sr (filter_subset _ _) (JG11.realizes i hi) k)
  apply sum_congr rfl
  intro x hx
  rw [color _ (sr hx)]

lemma realizes (perm : D.image σ = D) (color : balanced σ)
    (i : ℕ) (hi : i ∈ range 175) {u : Finset ℕ}
    (ch : u = decode (raw σ i) ∨ u = decode (raw σ i ^^^ ker)) :
    cut u = (row i).image (q ∘ σ) ∨ cut u = rowset \ (row i).image (q ∘ σ) := by
  have sm : u ⊆ range 169 := by rcases ch with rfl|rfl <;> exact filter_subset _ _
  let C := D.filter fun x => q x ∈ cut u
  have sc : C ⊆ D := filter_subset _ _
  have ec : cut u = C.image q := by
    ext y
    constructor
    · intro hy
      have hq : y ∈ D.image q := by rw [imageQ]; exact (mem_filter.mp hy).1
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
      exact mem_image_of_mem q (mem_filter.mpr ⟨hx,hy⟩)
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
  have sr : row i ⊆ D := filter_subset _ _
  have st : (row i).image σ ⊆ D := by
    rw [← perm]
    exact image_mono σ sr
  have ii : Set.InjOn σ (↑(row i) : Set ℕ) := (perm_inj perm).mono sr
  rw [ec,←image_image]
  apply images sc st
  intro k
  by_cases hk : k < 169
  · simp only [stat,feature,ite_eq_left hk]
    change (∑ x ∈ C,dig (tag x) k) = ∑ x ∈ (row i).image σ,dig (tag x) k
    rw [tagSum sc,projected_slice ker slice slsub sleven dual sm (Or.inl ec) k,
      rebuild (clean perm i) ch hk,raw_digits,sum_image ii]
  · simp only [stat,feature,ite_eq_right hk]
    change (∑ x ∈ C,dig (RGTwo.code x) (k-169)) =
      ∑ x ∈ (row i).image σ,dig (RGTwo.code x) (k-169)
    rw [colourSum sc sm (Or.inl ec),sum_image ii]
    exact (color i hi (k-169)).symm

end RQTenPub
end
end

section
noncomputable section
namespace RQTenPub
open Finset PhaseRows JR11Code
open JG11 (row)

def codeRow (i : ℕ) := ∑ x ∈ (cells i).toFinset, (2:ℕ)^x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
lemma rowCert : ((range 175).image codeRow).card = (range 175).card ∧
    ∀ i ∈ range 175, (cells i).length ≤ 60 := by decide +kernel

lemma tiny (i : ℕ) (hi : i ∈ range 175) : (row i).card ≤ 60 := by
  rw [← cells_set,List.toFinset_card_of_nodup (cells_nd i)]
  exact rowCert.2 i hi

lemma rowInj : Set.InjOn row (↑(range 175) : Set ℕ) := by
  intro i hi j hj e
  apply injOn_of_card_image_eq rowCert.1 hi hj
  rw [codeRow,codeRow,cells_set,cells_set,e]

def fits (f : ℕ → ℕ) (i : ℕ) (V : Finset ℕ) :=
  cut V = (row i).image f ∨ cut V = rowset \ (row i).image f

def valid (f : ℕ → ℕ) (m : ℕ → Finset ℕ) :=
  (D.image f = rowset ∧ Set.InjOn f (↑D : Set ℕ)) ∧
  (∀ i ∈ range 175, m i ∈ (range 169).powerset ∧ fits f i (m i)) ∧
  ((range 175).image m).card = 175

def short (f : ℕ → ℕ) (J : Finset ℕ) :=
  ∃ m, valid f m ∧ ∀ i ∈ J, (m i).card ≤ 73

lemma different {f : ℕ → ℕ} {m : ℕ → Finset ℕ} (eq : D.image f = rowset)
    (inj : Set.InjOn f (↑D : Set ℕ)) (ok : ∀ i ∈ range 175, fits f i (m i)) :
    ((range 175).image m).card = 175 := by
  refine (card_image_of_injOn ?_).trans (card_range _)
  intro i hi j hj e
  have out : ¬ D ⊆ row i ∪ row j := by
    intro h
    have h' := (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add (tiny i hi) (tiny j hj)))
    rw [D,card_range] at h'
    omega
  obtain ⟨x,hx,n⟩ := not_subset.mp out
  rw [mem_union,not_or] at n
  have atX (k y : ℕ) (hy : y ∈ D) : f y ∈ (row k).image f ↔ y ∈ row k := by
    refine ⟨?_,mem_image_of_mem _⟩
    intro h
    obtain ⟨z,hz,ze⟩ := mem_image.mp h
    exact inj (mem_filter.mp hz).1 hy ze ▸ hz
  have inQ (y : ℕ) (hy : y ∈ D) : f y ∈ rowset := eq ▸ mem_image_of_mem _ hy
  have a := ok i hi
  rw [e] at a
  have membership (y : ℕ) (hy : y ∈ D) : y ∈ row i ↔ y ∈ row j := by
    rcases a with a|a <;> rcases ok j hj with b|b <;> rw [b] at a
    · rw [← atX i _ hy, ← atX j _ hy,a]
    · have hm : f x ∈ rowset \ (row j).image f := mem_sdiff.mpr
        ⟨inQ x hx, fun u => n.2 ((atX _ _ hx).mp u)⟩
      rw [a] at hm
      exact False.elim (n.1 ((atX _ _ hx).mp hm))
    · have hm : f x ∈ rowset \ (row i).image f := mem_sdiff.mpr
        ⟨inQ x hx, fun u => n.1 ((atX _ _ hx).mp u)⟩
      rw [← a] at hm
      exact False.elim (n.2 ((atX _ _ hx).mp hm))
    · apply not_iff_not.mp
      have t : f y ∈ rowset \ (row j).image f ↔ f y ∈ rowset \ (row i).image f := by rw [a]
      simpa only [mem_sdiff,and_iff_right (inQ y hy),atX _ _ hy] using t.symm
  apply rowInj hi hj
  ext y
  by_cases hy : y ∈ D
  · exact membership _ hy
  exact iff_of_false (fun t => hy (mem_filter.mp t).1) (fun t => hy (mem_filter.mp t).1)

end RQTenPub
end
end

section
noncomputable section
namespace RQTenPub
open Finset PhaseRows JR11Code
open JG11 (row decode ker)

def dataRows : List (List ℕ) := [
  [3,8,14,26,58,59,69,73,88,100,168],
  [3,5,17,58,60,69,74,76,86,88,149,151],
  [6,15,29,30,34,36,38,65,67,107,138,146,148,153,155,158,164],
  [32,35,37,40,66,68,77,78,79,81,94,101,115,118,122,145,156,162,163],
  [2,16,19,21,23,28,31,48,52,70,102,114,119,121,136,160,165],
  [42,44,49,54,55,71,75,82,97,103,106,111,125,128,130,134,142,147,150],
  [43,62,72,90,95,98,108,110,112,113,133,139,140,152,157,166,169],
  [0,1,7,18,20,41,45,61,83,87,92,96,99,116,120,126,132,170],
  [10,13,22,24,27,33,47,50,51,64,84,85,93,105,124,127,129,131,135,141,143,144,154],
  [4,9,11,12,25,39,46,53,56,57,63,80,89,91,104,109,117,123,137,159,161,167],
  [25,26,27,28,41,43,47,65,78,119,141],
  [25,27,31,36,40,54,62,66,74,78,114,126,129],
  [1,2,12,13,15,38,39,44,50,59,63,71,73,77,89,90,102,106,134,136,138,140,144,147,168,170],
  [14,16,51,53,92,99,101,112,113,115,120,124,130,132,143,145,146,148,159,160,165,169],
  [0,8,24,52,56,75,97,98,100,104,105,127,131,142,152,153,158,161,163,164,166],
  [17,22,23,29,30,49,64,68,79,87,135,137,139,149,154,155,167],
  [4,7,18,19,32,33,34,35,48,76,81,83,84,93,103,109,110,111,117,118,121],
  [9,42,57,60,67,70,72,82,85,86,91,95,107,116,122,125,151,156],
  [5,6,10,11,20,21,37,45,46,55,61,80,94,96,108,123,128,133,150,157,162],
  [5,12,22,52,53,65,72,83,89,113,140,150,153,156,162],
  [13,21,26,28,30,33,35,38,43,50,86,92,109,117,119,134,135,142,164],
  [6,18,47,100,102,104,111,120,123,133,136,141,149,163,169],
  [7,9,11,16,34,37,41,46,64,69,77,84,87,93,97,112,121,122,128,132,152],
  [14,19,31,42,63,74,79,81,105,108,114,118,126,127,131,146,148,157],
  [3,44,45,54,56,57,61,67,70,75,85,90,96,101,106,107,110,115,139,145,147,158,159,166],
  [1,20,40,48,66,73,76,82,94,98,103,125,129,130,137,138,151,154,167,168],
  [8,17,24,29,32,36,39,55,59,60,71,80,88,91,95,99,144,155,160,161,165],
  [0,2,4,10,15,23,49,51,58,62,68,116,124,143,170],
  [5,11],
  [5,12],
  [6,18],
  [6,20],
  [0,1],
  [0,2],
  [3,8],
  [3,17],
  [25,28],
  [25,31],
  [22,24],
  [22,29],
  [4,7],
  [4,9],
  [14,16],
  [14,19],
  [10,13],
  [10,15],
  [21,23],
  [21,30],
  [26,27],
  [26,33],
  [32,40],
  [32,48],
  [34,35],
  [34,37],
  [43,47],
  [43,50],
  [42,44],
  [42,57],
  [58,59],
  [58,60],
  [49,51],
  [49,64],
  [52,53],
  [52,56],
  [36,38],
  [36,39],
  [69,73],
  [69,76],
  [41,45],
  [41,46],
  [77,81],
  [77,84],
  [54,55],
  [54,61],
  [85,90],
  [85,95],
  [98,105],
  [98,108],
  [62,66],
  [62,68],
  [110,113],
  [110,115],
  [116,120],
  [116,124],
  [63,71],
  [63,80],
  [70,75],
  [70,82],
  [126,127],
  [126,129],
  [130,134],
  [130,138],
  [139,140],
  [139,147],
  [83,87],
  [83,93],
  [86,88],
  [86,91],
  [92,96],
  [92,101],
  [149,151],
  [149,154],
  [163,166],
  [163,169],
  [65,67],
  [65,72],
  [74,78],
  [74,79],
  [88,100,168],
  [29,107,146,164],
  [15,30,148,153],
  [138,155,158],
  [35,94,145,156],
  [37,68,78,101,118],
  [66,79,115,122,162],
  [2,19,28,165],
  [31,102,121,160],
  [16,48,114,119,136],
  [71,75,111,125],
  [82,97,147,150],
  [103,106,128,142],
  [72,90,152,157,169],
  [95,112,133,166],
  [18,61,132,170],
  [7,20,99],
  [27,50,93,127,143,154],
  [33,64,124,129,131,141,144],
  [47,51,84,105,135],
  [11,89,109,159,161,167],
  [12,56,91,123,137],
  [39,46,53,57,104,117],
  [78,119,141],
  [27,40,114],
  [12,15,73,90,102,134],
  [1,50,59,106],
  [2,38,89,144,147,168],
  [13,39,44,136,138,140,170],
  [51,113,120,145,165],
  [53,99,112,115,143,148],
  [124,132,146,159,160,169],
  [8,104,127,142,152,153],
  [24,75,100,164],
  [97,131,158,161],
  [17,30,68,87,167],
  [23,79,135,137,155],
  [18,33,118,121],
  [19,84,103,117],
  [76,81,109,111],
  [9,67,151,156],
  [60,72,107,122,125],
  [37,61,80,133,150],
  [45,108,123,128,162],
  [46,55,94,96,157],
  [89,113,162],
  [140,150,153,156],
  [13,28,35,142],
  [38,109,135],
  [117,119,134,164],
  [47,100,111,123,136],
  [102,104,120,133,141],
  [7,11,16,64,152],
  [9,87,112,121,128],
  [93,97,122,132],
  [31,81,108,131,148],
  [105,114,118,146,157],
  [44,56,101,107],
  [45,57,145,158],
  [67,96,106,159,166],
  [20,40,103,137,151,168],
  [1,66,76,82,154],
  [48,73,94,125,129,167],
  [8,60,80,99,144,155],
  [17,24,55,59,91,160],
  [29,71,88,95,161,165],
  [23,143,170]]

def quick (i : ℕ) : List ℕ := if i < 175 then dataRows.getD i [] else cells i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 36000000 in
lemma quick_eq : quick = cells := by
  have checked : ∀ i ∈ range 175, quick i = cells i := by decide +kernel
  funext i
  by_cases h : i < 175
  · exact checked _ (mem_range.mpr h)
  simp [quick,h]

def tab (i : ℕ) := (quick i).toFinset
lemma full : row = tab := by
  funext i
  rw [tab,quick_eq,cells_set]

def E := (range 175).filter fun i => (row i).card = 2
def U := E.biUnion row
def B := (range 175).filter fun i => (row i \ U).card ≤ 2
def T := (range 175).filter fun i => (row i \ U).card = 3
def H := T.filter fun i => (row i).card = 4

def eSet := Ico 28 108
def uSet : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,90,91,92,93,95,96,98,101,105,108,110,113,115,116,120,124,126,127,129,130,134,138,139,140,147,149,151,154,163,166,169}
def bSet : Finset ℕ := {0,1,10,11,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,110,111,113,114,115,118,119,121,122,123,124,125,127,129,130,131,132,133,134,136,137,141,143,145,146,147,148,150,152,153,155,156,160,163,165,166,167,169,172,173,174}
def tSet : Finset ℕ := {7,109,112,116,117,126,135,144,149,151,154,157,161,162,168,170,171}
def hSet : Finset ℕ := {109,112,116,154,157,162}


set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma edge_eq : E = eSet := by
  rw [E,full]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma fixed_eq : U = uSet := by
  rw [U,edge_eq,full]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma cheap_eq : B = bSet := by
  rw [B,fixed_eq,full]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma trio_eq : T = tSet := by
  rw [T,fixed_eq,full]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma four_eq : H = hSet := by
  rw [H,trio_eq,full]
  decide +kernel

def unpack (m x : ℕ) : ℕ := (m >>> (8*x)) % 256

def fastPrice (σ : ℕ → ℕ) (i : ℕ) :=
  let a := codeList σ (quick i)
  min (decode a).card (decode (a ^^^ ker)).card

lemma fast_eq : price = fastPrice := by
  funext σ i
  simp only [fastPrice,quick_eq,price,raw]

end RQTenPub
end
end

section
noncomputable section
open Finset JR11Code
open PhaseRows (rowset)
open JG11 (decode ker row)
open scoped Classical
namespace RQTenPub

def pick (σ : ℕ → ℕ) (i : ℕ) :=
  let a := raw σ i
  if (decode a).card ≤ (decode (a ^^^ ker)).card then decode a else decode (a ^^^ ker)

lemma price_pick (σ : ℕ → ℕ) (i : ℕ) : (pick σ i).card = price σ i := by
  simp only [pick,price]
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

lemma by_rows {σ : ℕ → ℕ} (perm : D.image σ = D)
    (color : balanced σ)
    (J : Finset ℕ) (bound : ∀ i ∈ J, price σ i ≤ 73) : short (q ∘ σ) J := by
  have rev : D.image (q ∘ σ) = rowset := by rw [← image_image,perm,imageQ]
  have inj : Set.InjOn (q ∘ σ) (↑D : Set ℕ) := by
    intro x hx y hy e
    exact perm_inj perm hx hy (distinct (moved perm hx) (moved perm hy) e)
  have chosen (i : ℕ) : pick σ i = decode (raw σ i) ∨ pick σ i = decode (raw σ i ^^^ ker) := by
    simp only [pick]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have correct (i : ℕ) (hi : i ∈ range 175) : fits (q ∘ σ) i (pick σ i) :=
    realizes perm color i hi (chosen i)
  refine ⟨pick σ,⟨⟨rev,inj⟩,?_,different rev inj correct⟩,?_⟩
  · intro i hi
    refine ⟨mem_powerset.mpr ?_,correct i hi⟩
    rcases chosen i with h|h <;> rw [h] <;> exact filter_subset _ _
  · intro i hi
    rw [price_pick]
    exact bound i hi

lemma short_of {σ : ℕ → ℕ} (perm : D.image σ = D)
    (color : ∀ x ∈ D, RGTwo.code (σ x) = RGTwo.code x)
    (J : Finset ℕ) (bound : ∀ i ∈ J, price σ i ≤ 73) : short (q ∘ σ) J :=
  by_rows perm (balanced_of color) J bound


def flip (s : Bool) (x : ℕ) :=
  if s then RGTwo.code x ^^^ (2 * (RGTwo.code x % 2)) else RGTwo.code x

def colorList (s : Bool) (l : List ℕ) := l.foldr (fun x a => flip s x ^^^ a) 0

lemma colorDigits (s : Bool) (k : ℕ) (l : List ℕ) (h : l.Nodup) :
    JG11.dig (colorList s l) k = ∑ x ∈ l.toFinset, JG11.dig (flip s x) k := by
  induction l with
  | nil => simp [colorList,JG11.digit_zero]
  | cons x l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, sum_insert (by simpa using ha)]
    change JG11.dig (flip s x ^^^ colorList s l) k = _
    rw [JG11.digit_xor, ih hl]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma flipZero : ∀ i ∈ range 175, colorList true (quick i) = 0 := by decide +kernel

lemma transfer {σ : ℕ → ℕ} {s : Bool}
    (hf : ∀ x ∈ D, RGTwo.code (σ x) = flip s x) : balanced σ := by
  cases s
  · exact balanced_of hf
  intro i hi k
  have qz := flipZero i hi
  rw [quick_eq] at qz
  have z := colorDigits true k (cells i) (cells_nd i)
  rw [qz,JG11.digit_zero,cells_set] at z
  refine Eq.trans ?_ z.symm
  exact sum_congr rfl fun x hx => congrArg (fun a => JG11.dig a k) (hf _ (mem_filter.mp hx).1)

def marked (σ : ℕ → ℕ) (l : List ℕ) : ℕ := l.foldr (fun x t => (2^σ x) ||| t) 0

lemma marked_iff (σ : ℕ → ℕ) (l : List ℕ) (j : ℕ) :
    (marked σ l).testBit j = true ↔ j ∈ l.toFinset.image σ := by
  induction l with
  | nil => simp [marked]
  | cons x l ih =>
    rw [List.toFinset_cons,image_insert,mem_insert]
    change ((2^σ x) ||| marked σ l).testBit j = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,(show σ x = j ↔ j = σ x from eq_comm)]

lemma covers {σ : ℕ → ℕ} (h : marked σ (List.range 171) = 2^171-1) :
    D.image σ = D := by
  ext j
  rw [D,← List.toFinset_range,← marked_iff,h,Nat.testBit_two_pow_sub_one,List.toFinset_range,
    mem_range,decide_eq_true_eq]

def certified (m : ℕ) (s : Bool) : Bool :=
  decide (marked (unpack m) (List.range 171) = 2^171-1 ∧
    ∀ x ∈ D, RGTwo.code (unpack m x) = flip s x)

lemma correct {m : ℕ} {s : Bool} (c : certified m s = true)
    (J : Finset ℕ) (bound : ∀ i ∈ J, price (unpack m) i ≤ 73) :
    short (q ∘ unpack m) J := by
  have h := of_decide_eq_true c
  exact by_rows (covers h.1) (transfer h.2) J bound

end RQTenPub
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Duplicate the low 169 bits eight times, take every eighth bit,
   and sum the resulting base-256 digits modulo 255. -/
namespace RQTenPub
open Finset

def pack (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => 2^b * pack b n (fun i => f (i+1)) + f 0

lemma pack_bit (b n : ℕ) (f : ℕ → ℕ) (hf : ∀ k, f k < 2^b) (i j : ℕ) (hj : j < b) :
    (pack b n f).testBit (b*i+j) = if i < n then (f i).testBit j else false := by
  induction n generalizing i f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_two_pow_mul_add _ (hf 0)]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [Nat.mul_succ,ite_eq_right (show ¬ b*i+b+j < b by omega),
        show b*i+b+j-b = b*i+j by omega,ih _ (fun k => hf (k+1)) i]
      simp only [Nat.succ_lt_succ_iff]

lemma scale (b n x : ℕ) :
    x * pack b n (fun _ => 1) = pack b n (fun _ => x) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,ih]

def multi : ℕ := 0x80000000000000000000000000000000000000000040000000000000000000000000000000000000000020000000000000000000000000000000000000000010000000000000000000000000000000000000000008000000000000000000000000000000000000000004000000000000000000000000000000000000000002000000000000000000000000000000000000000001
def selectBits : ℕ := 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
def weight (x : ℕ) := (((x % 2^169) * multi) &&& selectBits) % 255

lemma multi_eq : multi = pack 169 8 (fun _ => 1) := by decide +kernel
set_option maxRecDepth 2048 in
lemma select_eq : selectBits = pack 8 169 (fun _ => 1) := by decide +kernel

def offset (i : ℕ) := 8*i % 169
def tagBit (x i : ℕ) : ℕ := if x.testBit (offset i) then 1 else 0

lemma sample (x i : ℕ) (hi : i < 169) :
    ((x % 2^169) * multi).testBit (8*i) = x.testBit (offset i) := by
  have e : 169 * (8*i / 169) + offset i = 8*i := Nat.div_add_mod (8*i) 169
  have t : offset i < 169 := Nat.mod_lt _ (by decide)
  have h := pack_bit 169 8 (fun _ => x % 2^169) (fun _ => Nat.mod_lt _ (by decide)) (8*i/169) (offset i) t
  rw [e,ite_eq_left (show 8*i / 169 < 8 by omega),Nat.testBit_mod_two_pow] at h
  rw [multi_eq,scale,h]
  simp [t]

lemma spread (x : ℕ) :
    (((x % 2^169) * multi) &&& selectBits) = pack 8 169 (tagBit x) := by
  have hh (k : ℕ) : tagBit x k < 2^8 := by unfold tagBit; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro u
  obtain ⟨i,j,hj,rfl⟩ : ∃ i j : ℕ, j < 8 ∧ u = 8*i+j :=
    ⟨u/8,u % 8,Nat.mod_lt _ (by decide),(Nat.div_add_mod u 8).symm⟩
  rw [Nat.testBit_and,select_eq,pack_bit 8 169 _ (fun _ => by decide) i j hj,
    pack_bit 8 169 _ hh i j hj]
  by_cases hi : i < 169
  · rw [ite_eq_left hi,ite_eq_left hi]
    by_cases e : j = 0
    · subst j
      rw [Nat.add_zero,sample x i hi]
      unfold tagBit
      cases x.testBit (offset i) <;> decide
    · have z : (1:ℕ).testBit j = false := Bool.eq_false_iff.mpr fun a =>
        e (Nat.testBit_one_eq_true_iff_self_eq_zero.mp a)
      simp only [z,Bool.and_false,tagBit]
      split <;> simp [z]
  · rw [ite_eq_right hi,ite_eq_right hi,Bool.and_false]

lemma pack_mod (n : ℕ) (f : ℕ → ℕ) :
    pack 8 n f % 255 = (∑ i ∈ range n,f i) % 255 := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ',Nat.add_mod,Nat.mul_mod,ih]
    rw [show 2^8 % 255 = 1 by decide,one_mul,Nat.mod_mod,Nat.add_mod (∑ i ∈ range n,f (i+1))]

set_option maxRecDepth 2048 in
lemma offsets : (range 169).image offset = range 169 := by decide +kernel

lemma weight_eq (a : ℕ) : (JG11.decode a).card = weight a := by
  have inj : Set.InjOn offset (↑(range 169) : Set ℕ) :=
    injOn_of_card_image_eq (congrArg Finset.card offsets)
  have eq : (JG11.decode a).card = ∑ i ∈ range 169, tagBit a i := by
    unfold JG11.decode
    rw [Finset.card_filter]
    let f (i : ℕ) := if a.testBit i then (1 : ℕ) else 0
    have e : (∑ i ∈ (range 169).image offset, f i) =
        ∑ j ∈ range 169, f (offset j) := sum_image inj
    rw [offsets] at e
    exact e
  have small : (JG11.decode a).card < 255 :=
    lt_of_le_of_lt (card_le_card (filter_subset _ _)) (by rw [card_range]; decide)
  rw [weight,spread,pack_mod,← eq,Nat.mod_eq_of_lt small]

end RQTenPub
end

section
noncomputable section
namespace RQTenPub
open Finset JR11Code
open JG11 (tag ker)

def tagTable : ℕ := 0x15bdc42bb72d4d337907931d23a077c688d702a31464ca469a9336b359cec1ab2c6be96e556a43f916ab641b2d24a1f8cd9b27cbb3fc23c208b08b4ad57654031709fb0c9e25b22753f3e42837a88d300a1add13cc6f6ea8cb322387f301bc1c0ffa0c491cb518da36ccdc9d006d756599bdd80fc0c1aed30e6ac386bd19ee66f5f79adcc9b2318a9029e36c685c22b17c906f3f95040ca928fce185c2d109a6ea99bb0bda98f197120be5420d6e4ece5d0752477b147c59072e41c73bb34dfa5f24bec6f84acc3305e64e49ee0541d9a9d47407ba1b3123461cbd00e98a1df716a0263aaa0df21fe943377b11c6595180cd5db5fc70daf92dfd85b440f849c1a0bceeb09ab7c6be49b2bd2428faf9393fd84a939c2d84bf46c2229d0e21504e9a4c29d9b55edd366f9cdbfaf56bf225eb7b8768a7176bd82a0f53be6f914f90966828b8a14bdbcb9c0cd9fd182564fe3030c33525df4e0b5fdd3157f5305a1f51a3942b7818ac69b2fcc843a9016c3caecde2d1e8a8c580ea72eba827d0062bcbb04b54d6f07dc74e530ed5d0598d26a9615865a7ce82a37465dc4633f19b091babe8de484770b05f5beb394e38280d065f13ecb4d3b4c7999d8cbc61b2d32e86a910bb6bfa8b5fd0e023ecec60eeb0bf61a1880edc170aa589f688186889c6b09bf0acf93981c0107945282f6760d260b47a1962bc09fd26a3d143166a2e1bd631f7a8cf6c164292c38ab37a0e71e5e464d23d4b5839787310bf866f83c7c12128eebb9d565ea102cd3f3a1bdd30e816a5d26f91b542123e6be20b8887bcfe788c85983f62e07e752745472f1b56e4c04d1d1261380168f32f1eb07899dbf2423d429d7aa3ceeeb4ccf56cbc68be9f4cfcc3e20a50fc93a6f358f822224bdeffebcd1993245a45f6453857cdf1861410bf9e320adaba5e4a5f0ea617eaa6c2fb19df9754650e42d288ff17b2131c17f1adf9d9614c4efd9ae85d2e0ce46a4dc63c14d35c0f192ec3a80ed4c1da345ae8a34f02bd200c529acc8e30a0ea2169bf500e2b1684eed79ba53c44781002b4ba44cd80984bbcc229709039e0b7920365b86613a1510428e0c2f6958e6ce1f44276755070a279f6e2b5c272dd3a3460fbf3393b1f22d6a4f154013f121f5bc0353384114f81d9a63d01ecc0375f4f3c7f6f1b673c7df9d6b08bf7fafe041e3433c554254d1590ff724ed66be9c4e0b4317e4f4ee6f9766903ce787a517c0ca17873493a7da892718ec52c0c873908c5a1a3d53d3cbf3ae480805867a8f4f85509f8a2c0a6b4972ccd2f94efdfdad740b30d2e4f69633d8076ea99e0bfa0e40f3cf861d257572af00c6d20cc54ac50e06ad17c24ca5e7da5afc6b382191567989d34533f08234c847c0222958851252fc8252f67d7cbb97ac63ec3360643b4482dd2be4f814088ca7244ad534c2dcc8d9397b9cb2f302ce9fde72f8bf687b722817302a042f9eca8743f20565c5ae94886536e22c0765c4e098166ca57ff86bfc80ebdb46bc1b14ca92e7d804025a8f33635d577fe49a824934af877a1d547565d6e4cc80096fedb3366f75ae17a74a0a3cc6c29d16d065b10243f3ef99831f7b827a542b842609cbd16a000c972bd7681546fca1a7ce4f051a49ac2de7a92fac95d9e5a15a4025b02d9bea1c1c67b0991c17c1bbea682980538228efc4f29509185e5924728cc32634d98e7df8942a6e94f1345c0d099735e06ad41a3c7fbb94f77c22518d47d1d77db2a05aea531132fbfabb9f8a4a5415627b990c9b9da464a4c750cce2fd7c36a0876cfc70ddd67fe5e18063e45942c14827f59ee04a5bce19e3123501cb8f41f74c1e39fd310146e91553e2b267048f85cd38fe6ecdf627dceee15e5100a7f4fbb20b744be40bf0fdce72086ca7e1bcab29ab066efecc6663bdffbabb6f73e310a1077514ece40e874ffbf118c72e09775787aee8aa25ab64f34beabdae08ea862cf5d9df036ffad91a5743d462f4260c255dae41ab2715e61a74438f48f0587a1ee529552cb769c4e092e420d19af3781fce070665c33876a8faf84812a9bcc26360db1945c40f6b38f124320a55cd5c23b5bc79874e692a6fa9bc474f44affefc8c032f260204066ccc680d466febd52a05d3d8da7b75c45f8329c2190ec91998f34edf1316bdcd8406fe611cabe15c771c842a3ef67d75dfed6dac8e533da5a91e10b0653abcdbe8a157cf119abe6e5e7326fa140f471289fce12eeb70fc366ba15331dd2d9f8cf06c0a250ef961499f539d580f600b1c95b9225105eaa22355a22115fc10ebd2225e1b96ddee00b09fa96febf9e7842d76707bf0c7c18375731cf6efd1ea7f08625f6b62e3095f7b77601c9c67fb17f9f701145b1cbe91e41da8e9dff6f5fcde02f5e7195751a163d3a7b6c6d68462b7caeed27f9d5989596d6befc054372678884309003d5425f963a17efb8a0c705184b39d0500a234891d9590c18ce2054bb4af1c8044890ee77e0812b81f4cfbfe144537d7344b36fbbcfa0b2457dd25193f16af91d1faa59698bf420c299cdeefef8496f13cf7e4b65c2ea57eb0f6d73d1ae57ec25fc1d20a3e33b32369c72b7d28af91d4d4bfadd33efbd5acf563b7d6c5c8c9395b2091ea8d3235cfa17e45c566f3ecc3d074924a39a08ea7319ccef5fac5524b335b02ad96675af65dc2be9afe323aba2c47dc2a0b7774144c3c95a15ea2498fcecbdf7b4d2b08ccec0bff9ee2088f21a69f54f79614323256961dc0830e8bbef99547ad31f00da79f9e944ce3ac546e3415545285903a1a8216b48746e9104af98f072fa50c3e79d959c5184d2e5022c5689af2ef0de0683a07fb951c3df10707e626de3e7485c007712678fc1a8c5d0cc37bfe80061566ecb5f8aec73704d5bb185b7c1b2a25463cc82bf75f42bbaa263b7f731b86bc9720c2ffc9eef768f1824572cdfabb983e31ae41c53176c7f2145cfc6afe2f97774e882e156b60d5c1f59cf84e9ab8fe44e50f2f68e6a1b1df22a297752f1f0d8d20f02c9de8a2a914734ba1d5b770db022a54bd23a83c0227566efa227d7127ec03f70b8d509706c71cec40f1587408e759a059afb9861dc1f72493e31ecb14d5ea3989e3113d18cfeebc4681080116f600ae1f5827d8c319f0e6633818e171c8edde3245b960f6a942590b0eebae06974da14745f184ec31b3d0e93d4abd061360b7a756ee13a3ab568308dd88d4ae5b62159c7c9a108d1ff2063ba3dbe39afd652732250e9150da1309f7264e8639a2bd1a540a2525f42e6ecd5d85e139ce1620dc86f5791224c8297733f8f2cbc157fc5ff857c10ac66d66de3da0cd36bf7c7990829f390b6e8fab19a6c5a2c976dbd834d349067e135a40c2d65bad8739bdfb93d9c7353faf2de7636916bbd1f130e98f08ce3538e88e4e0918a7cf7ffc76938f09c8349dee01d247e4b1324aacb82a62286768cef15169e0c9d0f0fbcaf3073de55e578ffb69b6bcee646f4dc549fe2c41af9ea0be36396990f72e9d4d36ea7d818061ccf1d7984523be75d6ae802cdfa752aaf4ef59fb60a5b57d8c4ccf15eb163458cd9b93f83d2f743237a17dd92472b4f56407f1393a82a820cd888caabd78026522d7acee36b763cd836bcdb7289a04380bf21b3b55c5d5049650bd441701ec2387bc28e31d2750e1b688d9892544b7ef2c1ba85875780fbbce139f7ec8ee4dc8974dd9040790564358449c191084a4a482922eee788215504559263428b72a75e6933614ec1c6b3389bffb31071f0ea9c3e1559225cf90bc288f94f2f1d81f92fec968e3b80cd5ea6e361b8b92089fa6c0f9cdae6edd82bd02afea8342f225d13d552e07da6d7b6bcb1416d0646430fcb13ebcbbad14781f64a86a952acfa5cf742f918fbd85a01f01e75c811932d7e9ee8941ff5b593f08b1450521675b4781e2878bf4ff4dfa70d69f572c77135ed1167a881acd3cebedf7d60fe6c6658cad344885b738fb7fb1d45a7e60c1380b3048df8436e3d99e4f5c3fa8a6567f614120e116a9ce72b5cb912800a50e655a9d74a55f07eecdb849d3fc1a44cb808e66cbe24c038cdef4f7572f3e32ddf29bb8231116a1c4bcd1692835d652e637960bf2496304f9a8d8c926d2d6e290ec6aa6727b6c3456b1a9972dd8a97047a22e59f5f48e092b2a9c6efb73fb8fe47df57c5491efd32eaeee6ddd8d29a2eae4454eabbfa25cf4ce3b53daf2f716b7ff2b33c5e69cf911e2eeab9b41caccfb9281e6e9dbda517d260127fc05082680025ee8fa40b78a3f143036836d77ca85274f31b765823777d151a8a12c279b950b8b99c77bd9ccbe1f55814db01e4f755418f312215ea9144639ad93fe4fdd283355f9d0aeb17ac0699b46ec9152ec161da2a750001e3a24c55a4c90b9aee2dfd0f1df35219ea1d62e0f484fb8160e6a73db711ecf776a34b61e7569e2ac50550c8b297b6321775d5d7a74f4049dadddff46a3fb92e3421de0181e2b1a15ed51bc456347739db1ba531a4bed12f4a590c2472846a60f9bd5aa0140e0400d7d73cfc232d413406af284b8a4f88411640528509a9c532b04e01f9a86e8b42ec4b67e5f340933f17b89d562b3e50cd3e244dcdec0956c71981fe4cc66073045daafe16a7910da975b8e2ae33f7fb9d01af59c3b4cd8eab2f1bc602f7c003e8b41b21b5701e916eefd8a7f42dd2c2f93083ed9d18558fbe23be289c455d0078a491767687f3b1087871ee0b1c61c047e3a93b0c267ec82e8f6a9fdf1d0d978bb7a2c1782922a55e4ed5dcfdab581e9c3ed249cb3f14537fb0c2fa63aac49491de73e276ebf5de4d0d36bd4955723266a5c1e3115e3178bb8fb3c422a06c910a25e7342a602b106558b51bbd1379d8e49cb6c764ea411ee3e8cb0bf174bb063af45f47b022b1f4dd6befe9dc847dae4b9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000084cb0fa9ed43dc20e0464eca4bbd9a9789d2471f879a24c5d9c13172f6a6f3d423c2453b1465c8fd3c072b0ae975e3c39711122b5c85c62765b1712ea550cce7f0d2725ecb1e2b4626a0a3b2d73683b992b1fdb65

def packedTag (x : ℕ) := if x < 171 then (tagTable >>> (169*x)) % (2^169) else tag x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma tag_eq : tag = packedTag := by
  have h : ∀ x ∈ D, tag x = packedTag x := by decide +kernel
  funext x
  by_cases xt : x < 171
  · exact h x (mem_range.mpr xt)
  simp [packedTag,xt]

def cheap (m i : ℕ) : Bool :=
  let a := (quick i).foldr (fun x u => packedTag (unpack m x) ^^^ u) 0
  decide (weight a ≤ 73) || decide (weight (a ^^^ ker) ≤ 73)

lemma cheap_spec (m i : ℕ) : cheap m i = true ↔ price (unpack m) i ≤ 73 := by
  rw [fast_eq]
  simp only [cheap,fastPrice,codeList,weight_eq,tag_eq,min_le_iff,Bool.or_eq_true,decide_eq_true_eq]

lemma witness {m : ℕ} {s : Bool} {J : Finset ℕ} (c : certified m s = true)
    (b : ∀ i ∈ J, cheap m i = true) : short (q ∘ unpack m) J :=
  correct c J (fun i hi => (cheap_spec m i).mp (b i hi))

end RQTenPub
end
end

section
/- Derived from the bit projection and parity-check lemmas of Jg11 and Rg02,
   goldbach-proofs revision cd44c8710a3f920943b1be83e880c8fca9abab4a. -/
open Finset
noncomputable section
namespace RQTenNeed
open PhaseRows JR11Code JG11

def cells (i : ℕ) := (List.range 171).filter fun x => (incident x).testBit i
def valTag (σ : ℕ → ℕ) (l : List ℕ) := l.foldr (fun x a => tag (σ x) ^^^ a) 0
def price (σ : ℕ → ℕ) (i : ℕ) :=
  min (decode (valTag σ (cells i))).card (decode (valTag σ (cells i) ^^^ ker)).card

lemma valTag_eq (σ : ℕ → ℕ) (j : ℕ) (l : List ℕ) (hl : l.Nodup) :
    dig (valTag σ l) j = ∑ x ∈ l.toFinset, dig (tag (σ x)) j := by
  induction l with
  | nil => simp [valTag,digit_zero]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,sum_insert (by simpa using hx)]
    change dig (tag (σ x) ^^^ valTag σ l) j = _
    rw [digit_xor,ih hl]

lemma cells_eq (i : ℕ) : (cells i).toFinset = row i := by
  ext x
  simp only [cells,List.mem_toFinset,List.mem_filter,List.mem_range,row,mem_filter,D,mem_range]
  by_cases hx : x < 171
  · have hxd : x ∈ D := mem_range.mpr hx
    rw [incident_iff hxd]
    simp [row,D,hx]
  simp [hx]

lemma value (σ : ℕ → ℕ) (hσ : ∀ x ∈ D, σ x ∈ D) (hi : Set.InjOn (q ∘ σ) (↑D : Set ℕ))
    (i : ℕ) {u : Finset ℕ} (hu : u ⊆ range 169)
    (hc : cut u = (row i).image (q ∘ σ) ∨ cut u = rowset \ (row i).image (q ∘ σ)) :
    price σ i ≤ u.card := by
  let a := valTag σ (cells i)
  have test (j : ℕ) : dig a j =
      (if j ∈ u then 1 else 0) + (if 167 ∈ u then dig ker j else 0) := by
    rw [← projected_slice ker slice slsub sleven dual hu hc j]
    have hh : slice j ∩ (row i).image (q ∘ σ) =
        ((row i).image (q ∘ σ)).filter (· ∈ slice j) := by ext x; simp [and_comm]
    rw [hh,← sum_boole, sum_image (show Set.InjOn (q ∘ σ) (↑(row i) : Set ℕ) from hi.mono (filter_subset _ _))]
    rw [show dig a j = ∑ x ∈ row i, dig (tag (σ x)) j by
      simpa only [cells_eq] using valTag_eq σ j (cells i)
        (List.nodup_range.filter (fun x => (incident x).testBit i))]
    apply sum_congr rfl
    intro x hx
    exact (RGTwo.stripeIndicator (hσ x (mem_filter.mp hx).1) j).symm
  have hm : u = JG11.decode a ∨ u = JG11.decode (a ^^^ ker) := by
    by_cases hb : 167 ∈ u
    · right
      ext j
      by_cases hj : j ∈ range 169
      · have t := test j
        rw [ite_eq_left hb] at t
        simp only [dig] at t
        simp only [JG11.decode,mem_filter,hj,true_and,Nat.testBit_xor]
        by_cases hh : j ∈ u <;> cases ha : a.testBit j <;> cases hk : ker.testBit j <;>
          simp [ha,hk,hh,CharTwo.add_self_eq_zero] at t ⊢
      · exact iff_of_false (fun h' => hj (hu h')) (fun h' => hj (mem_filter.mp h').1)
    · left
      ext j
      by_cases hj : j ∈ range 169
      · have t := test j
        simp only [ite_eq_right hb,add_zero,dig] at t
        simp only [JG11.decode,mem_filter,hj,true_and]
        by_cases hh : j ∈ u <;> cases ha : a.testBit j <;> simp [ha,hh] at t ⊢
      · exact iff_of_false (fun h' => hj (hu h')) (fun h' => hj (mem_filter.mp h').1)
  rcases hm with rfl|rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma stripe_eq {x : ℕ} (hx : x ∈ D) (j : ℕ) :
    (if q x ∈ RGTwo.stripe j then (1 : K) else 0) = dig (RGTwo.code x) j := by
  have he : q x ∈ RGTwo.stripe j ↔ (RGTwo.code x).testBit j = true := by
    constructor
    · intro h
      obtain ⟨z,hz,e⟩ := mem_image.mp h
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      rwa [← distinct hz hx e]
    exact fun h => mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  simp only [he,dig]

lemma color_sum (σ : ℕ → ℕ) (hσ : ∀ x ∈ D, σ x ∈ D) (hi : Set.InjOn (q ∘ σ) (↑D : Set ℕ))
    (i : ℕ) {u : Finset ℕ} (hu : u ⊆ range 169)
    (hc : cut u = (row i).image (q ∘ σ) ∨ cut u = rowset \ (row i).image (q ∘ σ)) (j : ℕ) :
    (∑ x ∈ row i,dig (RGTwo.code (σ x)) j) = 0 := by
  have hh : RGTwo.stripe j ∩ (row i).image (q ∘ σ) =
      ((row i).image (q ∘ σ)).filter (· ∈ RGTwo.stripe j) := by ext x; simp [and_comm]
  have h := RGTwo.nullCut hu hc j
  rw [hh,← sum_boole,sum_image (show Set.InjOn (q ∘ σ) (↑(row i) : Set ℕ) from hi.mono (filter_subset _ _))] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro x hx
  exact (stripe_eq (hσ x (mem_filter.mp hx).1) j).symm


def freeBits : ℕ := 0x5b7fb57e3b92ee5adda420000000000000000000000
def coeff : List ℕ := [
  0x4102354213800810012000000000000000000000000,
  0x0,
  0x4066105611104800800020000000000000000000000,
  0x406484423182880a802000000000000000000000000,
  0x5168211013904210990000000000000000000000000,
  0x5168041611104a00992000000000000000000000000,
  0x402ca50231908a10182000000000000000000000000,
  0x5122314611800a00198020000000000000000000000,
  0x400c841219000800002020000000000000000000000,
  0x514235461392481a112020000000000000000000000,
  0x116eb5462282c21a192020000000000000000000000,
  0x1166b5022280c850812020000000000000000000000,
  0x114484123000c800812000000000000000000000000,
  0x2690442012800a800000000000000000000000000,
  0x114c84542082c20a192000000000000000000000000,
  0xa10442012800a800000000000000000000000000,
  0x1106901020928208990000000000000000000000000,
  0x1106901420908000810000000000000000000000000,
  0x0,
  0x402e940231908a00182000000000000000000000000,
  0x400694563112880a802020000000000000000000000,
  0x402ca50233908a10182000000000000000000000000,
  0x516214561112480a012000000000000000000000000,
  0x400e941231108a00182020000000000000000000000,
  0x512e940231928a0a992020000000000000000000000,
  0x402ca50633908810002000000000000000000000000,
  0x406c80123102c80a000020000000000000000000000,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x4e14400012420a182000000000000000000000000,
  0x112634100082000a812000000000000000000000000,
  0x0,
  0x4821440212001a800400000000000000000000000,
  0x1152145000902600192000000000000000000000000,
  0x0,
  0x206902620908800000400000000000000000000000,
  0x1132314602800a10190020000000000000000000000,
  0x0,
  0x42310402124210180000000000000000000000000,
  0x114694142080c000810000000000000000000000000,
  0x0,
  0x20311000800010000020000000000000000000000,
  0x0,
  0x66b5542180c20098a020000000000000000000000,
  0x0,
  0x5142354e3982ca0a192020000000000000000000000,
  0x114e94540812400a012000000000000000000000000,
  0x0,
  0x4231000212421a080000000000000000000000000,
  0x1164800420104000910020000000000000000000000,
  0x0,
  0x0,
  0x0,
  0x1132314612800a101d0020000000000000000000000,
  0x110214061082080ac12020000000000000000000000,
  0x6a145610104800802000000000000000000000000,
  0x0,
  0x1124a16022108210190420000000000000000000000,
  0x1168211000904200990000000000000000000000000,
  0x0,
  0x22141000800000002020000000000000000000000,
  0x106214140092400a012000000000000000000000000,
  0x0,
  0x1926b1040202021a990020000000000000000000000,
  0x0,
  0x3e94102090a202182020000000000000000000000,
  0x42310002124018080000000000000000000000000,
  0x0,
  0x1105a11022908210990400000000000000000000000,
  0x0,
  0x0,
  0xa10400012020a980000000000000000000000000,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0]
def c (i : ℕ) := coeff.getD i 0
def chain (y : ℕ) (l : List ℕ) :=
  l.foldr (fun i v => (if (incident y).testBit i then c i else 0) ^^^ v) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
lemma chainOK : ∀ y ∈ D, freeBits.testBit y = true → chain y (List.range 175) =
    unit y := by decide +kernel

lemma chain_eval {y : ℕ} (hy : y ∈ D) (x : ℕ) (l : List ℕ) (hl : l.Nodup) :
    dig (chain y l) x = ∑ i ∈ l.toFinset, if y ∈ row i then dig (c i) x else 0 := by
  induction l with
  | nil => simp [chain, digit_zero]
  | cons i l ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, sum_insert (by simpa using hi)]
    change dig ((if (incident y).testBit i then c i else 0) ^^^ chain y l) x = _
    rw [digit_xor, ih hnd]
    simp only [incident_iff hy]
    split <;> simp [digit_zero]

lemma force (b : ℕ → K) (hb : ∀ i ∈ range 175, ∑ y ∈ row i, b y = 0)
    (hu : ∀ y ∈ D, freeBits.testBit y = false → b y = 0) {x : ℕ} (hx : x ∈ D) : b x = 0 := by
  calc
    b x = ∑ y ∈ D, (if y = x then (1 : K) else 0) * b y := by simp [ite_mul,hx]
    _ = ∑ y ∈ D, ∑ i ∈ range 175, if y ∈ row i then dig (c i) x * b y else 0 := by
      refine sum_congr rfl fun y hy => ?_
      cases h : freeBits.testBit y with
      | false => simp [hu y hy h]
      | true =>
        have hh := chain_eval hy x (List.range 175) List.nodup_range
        rw [List.toFinset_range,chainOK y hy h,digit_unit] at hh
        rw [hh,sum_mul]
        simp only [ite_mul,zero_mul]
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun i hi => ?_
      rw [← sum_filter, ← mul_sum]
      have he : D.filter (fun y => y ∈ row i) = row i := by
        ext y
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
      rw [he,hb i hi,mul_zero]

theorem forces_color {σ : ℕ → ℕ} (hσ : ∀ x ∈ D, σ x ∈ D) (hi : Set.InjOn (q ∘ σ) (↑D : Set ℕ))
    {m : ℕ → Finset ℕ} (hm : RGTwo.atRow (q ∘ σ) m)
    (hu : ∀ x ∈ D, freeBits.testBit x = false → RGTwo.code (σ x) = RGTwo.code x)
    (x : ℕ) (hx : x ∈ D) : RGTwo.code (σ x) = RGTwo.code x := by
  apply Nat.eq_of_testBit_eq
  intro j
  let b := fun y => dig (RGTwo.code (σ y)) j - dig (RGTwo.code y) j
  have hb (i : ℕ) (hi' : i ∈ range 175) : ∑ y ∈ row i, b y = 0 := by
    have ha := color_sum σ hσ hi i (hm i hi').1 (hm i hi').2 j
    have hi0 : Set.InjOn (q ∘ id) (↑D : Set ℕ) := distinct
    have hc := color_sum id (fun _ h => h) hi0 i (filter_subset _ _) (realizes i hi') j
    simp only [id_eq] at hc
    unfold b
    rw [sum_sub_distrib,ha,hc,sub_zero]
  have hh := force b hb (fun y hy he => by unfold b; rw [hu y hy he,sub_self]) hx
  have hq := sub_eq_zero.mp hh
  simp only [dig] at hq
  cases h₁ : (RGTwo.code (σ x)).testBit j <;> cases h₂ : (RGTwo.code x).testBit j <;>
    simp [h₁,h₂] at hq ⊢

end RQTenNeed
end
end

section
open Finset JG11 RQTenRefine
noncomputable section
namespace RQTenData

variable {σ : ℕ → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma tag_append (σ : ℕ → ℕ) (l q : List ℕ) :
    RQTenNeed.valTag σ (l ++ q) = RQTenNeed.valTag σ l ^^^ RQTenNeed.valTag σ q := by
  induction l with
  | nil => simp [RQTenNeed.valTag]
  | cons x l ih =>
    change tag (σ x) ^^^ RQTenNeed.valTag σ (l ++ q) =
      (tag (σ x) ^^^ RQTenNeed.valTag σ l) ^^^ RQTenNeed.valTag σ q
    rw [ih,Nat.xor_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma tag_congr {τ : ℕ → ℕ} {l : List ℕ} (h : ∀ x ∈ l, σ x = τ x) :
    RQTenNeed.valTag σ l = RQTenNeed.valTag τ l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change tag (σ x) ^^^ RQTenNeed.valTag σ l = tag (τ x) ^^^ RQTenNeed.valTag τ l
    rw [h x List.mem_cons_self,ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma deck_cost (σ : ℕ → ℕ) (r : ℕ) (hr : r < 73) (i : ℕ)
    (hi : i ∈ [number.get r,nested.get r,third.get r]) :
    RQTenNeed.valTag σ (deck r i) = RQTenNeed.valTag σ (RQTenNeed.cells i) := by
  obtain ⟨hn,he⟩ := (arranged r (mem_range.mpr hr)).2.2 i hi
  change (deck r i).toFinset = (RQTenNeed.cells i).toFinset at he
  apply Nat.eq_of_testBit_eq
  intro j
  have hs := RQTenNeed.valTag_eq σ j (deck r i) hn
  rw [he,← RQTenNeed.valTag_eq σ j (RQTenNeed.cells i) (List.nodup_range.filter _)] at hs
  simp only [dig] at hs
  cases h : (RQTenNeed.valTag σ (deck r i)).testBit j <;>
    cases hk : (RQTenNeed.valTag σ (RQTenNeed.cells i)).testBit j <;> simp [h,hk] at hs ⊢

def Tail (σ : ℕ → ℕ) (i : ℕ) (xs : List ℕ) := RQTenNeed.valTag σ (xs.flatMap (part i))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma tag_next (s : Bool) (hl : Law σ) (i x : ℕ) (xs : List ℕ) (t : ℕ) (a : ℕ) (ha : a < 971)
    (hc : chosen σ a) (he : xindex.get a = x) :
    t ^^^ Tail (rotate s ∘ σ) i (x::xs) =
    (t ^^^ RQTenNeed.valTag (rotate s ∘ readChoice a) (part i x)) ^^^ Tail (rotate s ∘ σ) i xs := by
  have hm : RQTenNeed.valTag (rotate s ∘ σ) (part i x) = RQTenNeed.valTag (rotate s ∘ readChoice a) (part i x) := by
    apply tag_congr
    intro y hy
    exact congrArg (rotate s) (hl.image a ha hc y (he.symm ▸ (List.mem_filter.mp hy).1))
  simp only [Tail,List.flatMap_cons,tag_append,hm,Nat.xor_assoc]

def Clear (σ : ℕ → ℕ) (seen : ℕ) (xs : List ℕ) : Prop :=
  ∀ k, seen.testBit k = true →
    ∃ a, a < 971 ∧ chosen σ a ∧ yindex.get a = k ∧ xindex.get a ∉ xs

def Output (σ : ℕ → ℕ) (mask : ℕ) (xs : List ℕ) : Prop :=
  ∃ i, mask.testBit i = true ∧
    ∀ x ∈ xs, ∃ a ∈ xlist x, chosen σ a ∧ (atoms.get a).testBit i = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma keep (hp : Legal σ) {seen x a : ℕ} {xs : List ℕ}
    (hs : Clear σ seen (x::xs)) (hx : x ∉ xs)
    (ha : a < 971) (hc : chosen σ a) (he : xindex.get a = x) :
    seen &&& (1 <<< yindex.get a) = 0 ∧ Clear σ (seen ||| (1 <<< yindex.get a)) xs := by
  have hg : seen.testBit (yindex.get a) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨b,hb,cb,hy,hx'⟩ := hs _ h
    obtain ⟨hya,hma⟩ := (facts ha).2.2.2
    have hmb := (facts hb).2.2.2.2
    rw [hy] at hmb
    have hab := unique testY hp hya hma hmb hc cb
    apply hx'
    rw [hab,he]
    exact List.mem_cons_self
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    by_cases h : yindex.get a = k
    · subst k; simp [Nat.testBit_and,hg]
    simp [Nat.testBit_and,Nat.one_shiftLeft,h]
  intro k h
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
    decide_eq_true_eq] at h
  rcases h with h|h
  · obtain ⟨b,hb,cb,hy,hx'⟩ := hs _ h
    exact ⟨b,hb,cb,hy,fun hh => hx' (List.mem_cons_of_mem _ hh)⟩
  exact ⟨a,ha,hc,h,he.symm ▸ hx⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma retained {a b : ℕ} {xs : List ℕ} (h : dose (a ^^^ Tail σ b xs) = true) :
    lost b xs a = false := by
  unfold lost
  cases he : xs.flatMap (part b) with
  | nil =>
    simp only [Tail,he,RQTenNeed.valTag,List.foldr_nil,Nat.xor_zero] at h
    simp [h]
  | cons => rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma trial_ok (s : Bool) (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    (i j k : ℕ) (xs : List ℕ) (nd : xs.Nodup) (bd : ∀ x ∈ xs, x < 91)
    (t u v mask seen : ℕ) (hs : Clear σ seen xs)
    (h : trial i j k xs (issue s i j k xs) t u v mask seen = true)
    (ht : dose (t ^^^ Tail (rotate s ∘ σ) i xs) = true) (hu : dose (u ^^^ Tail (rotate s ∘ σ) j xs) = true)
    (hv : dose (v ^^^ Tail (rotate s ∘ σ) k xs) = true) :
    Output σ mask xs := by
  induction xs generalizing t u v mask seen with
  | nil =>
    simp only [Tail,List.flatMap_nil,RQTenNeed.valTag,List.foldr_nil,Nat.xor_zero] at ht hu hv
    have hmask : mask ≠ 0 := by
      simpa only [issue,List.map_nil,trial,ht,hu,hv,Bool.not_true,Bool.and_false,
        Bool.or_false,bne_iff_ne] using h
    have live : ∃ k, mask.testBit k = true := by
      by_contra hn
      apply hmask
      apply Nat.eq_of_testBit_eq
      intro k
      have h0 : mask.testBit k = false := Bool.eq_false_iff.mpr fun hh => hn ⟨k,hh⟩
      simp [h0]
    obtain ⟨k,hk⟩ := live
    exact ⟨k,hk,by simp⟩
  | cons x xs ih =>
    obtain ⟨hx,hnd⟩ := List.nodup_cons.mp nd
    have hb := bd x List.mem_cons_self
    obtain ⟨a,ha,ca⟩ := hc x hb
    obtain ⟨hb',he,_⟩ := (gro testX hb).2 a ha
    obtain ⟨hz,hs'⟩ := keep hp hs hx hb' ca he
    have ok1 := retained hu
    have ok2 := retained hv
    rw [tag_next s hl k x xs v a hb' ca he] at hv
    rw [tag_next s hl i x xs t a hb' ca he] at ht
    rw [tag_next s hl j x xs u a hb' ca he] at hu
    rw [issue,List.map_cons,trial] at h
    simp only [ok1,ok2,Bool.and_false,Bool.or_false,Bool.false_or] at h
    have h' := List.all_eq_true.mp h (showCard s i j k x a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    simp only [showCard,hz,show ((0 : ℕ) != 0) = false from rfl,Bool.false_or] at h'
    obtain ⟨k,hk,hpick⟩ := ih hnd (fun y hy => bd y (List.mem_cons_of_mem _ hy))
      _ _ _ _ _ hs' h' ht hu hv
    rw [Nat.testBit_and,Bool.and_eq_true] at hk
    refine ⟨k,hk.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with hxy|hy
    · subst y; exact ⟨a,ha,ca,hk.2⟩
    exact hpick y hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma dose_ok (s : Bool) (hl : Law σ) (r : ℕ) (hr : r < 73) (i : ℕ)
    (hi : i ∈ [number.get r,nested.get r,third.get r]) (hp : RQTenNeed.price (rotate s ∘ σ) i ≤ 73) :
    dose (RQTenNeed.valTag (rotate s ∘ baseline.get) (fixed i) ^^^ Tail (rotate s ∘ σ) i (scope r)) = true := by
  have h : RQTenNeed.valTag (rotate s ∘ σ) (fixed i) = RQTenNeed.valTag (rotate s ∘ baseline.get) (fixed i) :=
    tag_congr fun x hx => congrArg (rotate s) (hl.fixed x (List.mem_filter.mp hx).1)
  have he := deck_cost (rotate s ∘ σ) r hr i hi
  rw [deck,tag_append,h] at he
  rw [Tail,he]
  have hw : RQTenLite.weight = RQTenPub.weight := rfl
  have hk : RQTenLite.ker = JG11.ker := rfl
  simpa only [dose,hw,hk,Bool.or_eq_true,decide_eq_true_eq,RQTenNeed.price,RQTenPub.weight_eq,min_le_iff] using hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma woven_of (s : Bool) (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    {r : ℕ} (hr : r < 73) (h : exam s r = true)
    (cost : ∀ i ∈ [number.get r,nested.get r,third.get r], RQTenNeed.price (rotate s ∘ σ) i ≤ 73) : Woven σ r := by
  obtain ⟨nd,bd,_⟩ := arranged r (mem_range.mpr hr)
  have zero : Clear σ 0 (scope r) := by intro k hk; simp at hk
  exact trial_ok s hp hc hl (number.get r) (nested.get r) (third.get r) (scope r) nd bd
    (RQTenNeed.valTag (rotate s ∘ baseline.get) (fixed (number.get r)))
    (RQTenNeed.valTag (rotate s ∘ baseline.get) (fixed (nested.get r)))
    (RQTenNeed.valTag (rotate s ∘ baseline.get) (fixed (third.get r))) (rows.get r) 0 zero h
    (dose_ok s hl r hr _ (by simp) (cost _ (by simp)))
    (dose_ok s hl r hr _ (by simp) (cost _ (by simp)))
    (dose_ok s hl r hr _ (by simp) (cost _ (by simp)))

end RQTenData
end
end

section
open Finset JR11Code JG11 RQTenRefine
noncomputable section
namespace RQTenData
def owner : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x31) (.tip 0x0))) (.fork (.fork (.tip 0x20) (.tip 0x0)) (.fork (.tip 0x5c) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xe) (.tip 0x0)) (.fork (.tip 0x3f) (.tip 0x0))) (.fork (.fork (.tip 0x20) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x3) (.tip 0x0)) (.fork (.tip 0x41) (.tip 0x0))) (.fork (.fork (.tip 0x20) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x16) (.tip 0x0)) (.fork (.tip 0x56) (.tip 0x0))) (.fork (.fork (.tip 0x34) (.tip 0x0)) (.fork (.tip 0x74) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x4) (.tip 0x0)) (.fork (.tip 0x3e) (.tip 0x0))) (.fork (.fork (.tip 0x24) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6) (.tip 0x0)) (.fork (.tip 0x4d) (.tip 0x0))) (.fork (.fork (.tip 0x34) (.tip 0x0)) (.fork (.tip 0x74) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x5) (.tip 0x8b)) (.fork (.tip 0x45) (.tip 0x0))) (.fork (.fork (.tip 0x2a) (.tip 0x0)) (.fork (.tip 0x62) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x19) (.tip 0x0)) (.fork (.tip 0x5c) (.tip 0x0))) (.fork (.fork (.tip 0x3a) (.tip 0x0)) (.fork (.tip 0x74) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x82)) (.fork (.tip 0x3e) (.tip 0x0))) (.fork (.fork (.tip 0x22) (.tip 0x0)) (.fork (.tip 0x62) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6) (.tip 0x0)) (.fork (.tip 0x46) (.tip 0x0))) (.fork (.fork (.tip 0x2b) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xa) (.tip 0x82)) (.fork (.tip 0x4a) (.tip 0x0))) (.fork (.fork (.tip 0x2a) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1a) (.tip 0x95)) (.fork (.tip 0x55) (.tip 0x0))) (.fork (.fork (.tip 0x3a) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x6) (.tip 0x82)) (.fork (.tip 0x46) (.tip 0x0))) (.fork (.fork (.tip 0x24) (.tip 0xa3)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x16) (.tip 0x0)) (.fork (.tip 0x56) (.tip 0x0))) (.fork (.fork (.tip 0x36) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xe) (.tip 0x0)) (.fork (.tip 0x4a) (.tip 0x0))) (.fork (.fork (.tip 0x29) (.tip 0x0)) (.fork (.tip 0x6e) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x15) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x3e) (.tip 0x0)) (.fork (.tip 0x7e) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x7e)) (.fork (.tip 0x41) (.tip 0x0))) (.fork (.fork (.tip 0x1a) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x3) (.tip 0x0)) (.fork (.tip 0x4d) (.tip 0x0))) (.fork (.fork (.tip 0x31) (.tip 0x0)) (.fork (.tip 0x6e) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x4) (.tip 0x0)) (.fork (.tip 0x45) (.tip 0x0))) (.fork (.fork (.tip 0x29) (.tip 0xa3)) (.fork (.tip 0x62) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x19) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x2a) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5) (.tip 0x0)) (.fork (.tip 0x45) (.tip 0x0))) (.fork (.fork (.tip 0x22) (.tip 0x0)) (.fork (.tip 0x5c) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x15) (.tip 0x95)) (.fork (.tip 0x55) (.tip 0x0))) (.fork (.fork (.tip 0x34) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xa) (.tip 0x0)) (.fork (.tip 0x4d) (.tip 0x0))) (.fork (.fork (.tip 0x29) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x16) (.tip 0x0)) (.fork (.tip 0x53) (.tip 0x0))) (.fork (.fork (.tip 0x36) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x3) (.tip 0x0)) (.fork (.tip 0x41) (.tip 0x0))) (.fork (.fork (.tip 0x22) (.tip 0xa3)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xe) (.tip 0x8b)) (.fork (.tip 0x53) (.tip 0x0))) (.fork (.fork (.tip 0x31) (.tip 0x0)) (.fork (.tip 0x6e) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x5) (.tip 0x8b)) (.fork (.tip 0x46) (.tip 0x0))) (.fork (.fork (.tip 0x2b) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1a) (.tip 0x0)) (.fork (.tip 0x56) (.tip 0x0))) (.fork (.fork (.tip 0x3a) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x4) (.tip 0x0)) (.fork (.tip 0x3f) (.tip 0x0))) (.fork (.fork (.tip 0x24) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x15) (.tip 0x95)) (.fork (.tip 0x53) (.tip 0x0))) (.fork (.fork (.tip 0x36) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xa) (.tip 0x0)) (.fork (.tip 0x4a) (.tip 0x0))) (.fork (.fork (.tip 0x2b) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x19) (.tip 0x0)) (.fork (.tip 0x55) (.tip 0x0))) (.fork (.fork (.tip 0x3f) (.tip 0x0)) (.fork (.tip 0x7e) (.tip 0x0)))))))))
def lhs : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x1) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x28) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x7) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x26) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x35) (.tip 0x0)) (.fork (.tip 0x78) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x60) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x86)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x23) (.tip 0x0)) (.fork (.tip 0x69) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xd) (.tip 0x0)) (.fork (.tip 0x4e) (.tip 0x0))) (.fork (.fork (.tip 0x2c) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1b) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x3b) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x12) (.tip 0x0)) (.fork (.tip 0x4b) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x18) (.tip 0x0)) (.fork (.tip 0x58) (.tip 0x0))) (.fork (.fork (.tip 0x37) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x10) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x71) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x42) (.tip 0x0)) (.fork (.tip 0x7f) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x43) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x33) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x2d) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1c) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0xb) (.tip 0x0)) (.fork (.tip 0x49) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x17) (.tip 0x97)) (.fork (.tip 0x5a) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x51) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x8) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0xa6)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x57) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x8c)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x2f) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x47) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))))))
def rhs : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x2) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x30) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x9) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x27) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x38) (.tip 0x0)) (.fork (.tip 0x7c) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x65) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x8a)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x25) (.tip 0x0)) (.fork (.tip 0x6c) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xf) (.tip 0x0)) (.fork (.tip 0x4f) (.tip 0x0))) (.fork (.fork (.tip 0x39) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x21) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x3c) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x14) (.tip 0x0)) (.fork (.tip 0x52) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1d) (.tip 0x0)) (.fork (.tip 0x5b) (.tip 0x0))) (.fork (.fork (.tip 0x3d) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x13) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x73) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x44) (.tip 0x0)) (.fork (.tip 0x81) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x48) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x40) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x2e) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1f) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0xc) (.tip 0x0)) (.fork (.tip 0x4c) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1e) (.tip 0x9a)) (.fork (.tip 0x5f) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x54) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x11) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0xa9)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x5d) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x93)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x32) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x50) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))))))
def vpoint : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x24)) (.fork (.tip 0x91) (.tip 0x0))) (.fork (.fork (.tip 0x77) (.tip 0x55)) (.fork (.tip 0xa7) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6a) (.tip 0x3e)) (.fork (.tip 0x9d) (.tip 0x0))) (.fork (.fork (.tip 0x85) (.tip 0x8b)) (.fork (.tip 0xa) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x64) (.tip 0x31)) (.fork (.tip 0x98) (.tip 0x0))) (.fork (.fork (.tip 0x7d) (.tip 0x6e)) (.fork (.tip 0x3) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x70) (.tip 0x46)) (.fork (.tip 0xa1) (.tip 0x0))) (.fork (.fork (.tip 0x8d) (.tip 0x0)) (.fork (.tip 0x19) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x2a)) (.fork (.tip 0x94) (.tip 0x0))) (.fork (.fork (.tip 0x7a) (.tip 0x5c)) (.fork (.tip 0xaa) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6d) (.tip 0x41)) (.fork (.tip 0x9f) (.tip 0x0))) (.fork (.fork (.tip 0x88) (.tip 0xa3)) (.fork (.tip 0x15) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x67) (.tip 0x36)) (.fork (.tip 0x9b) (.tip 0x0))) (.fork (.fork (.tip 0x83) (.tip 0x7e)) (.fork (.tip 0x5) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x75) (.tip 0x4d)) (.fork (.tip 0xa4) (.tip 0x0))) (.fork (.fork (.tip 0x8f) (.tip 0x0)) (.fork (.tip 0x20) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x29)) (.fork (.tip 0x92) (.tip 0x0))) (.fork (.fork (.tip 0x79) (.tip 0x56)) (.fork (.tip 0xa8) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6b) (.tip 0x3f)) (.fork (.tip 0x9e) (.tip 0x0))) (.fork (.fork (.tip 0x87) (.tip 0x95)) (.fork (.tip 0xe) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x66) (.tip 0x34)) (.fork (.tip 0x99) (.tip 0x0))) (.fork (.fork (.tip 0x80) (.tip 0x74)) (.fork (.tip 0x4) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x72) (.tip 0x4a)) (.fork (.tip 0xa2) (.tip 0x0))) (.fork (.fork (.tip 0x8e) (.tip 0x0)) (.fork (.tip 0x1a) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x63) (.tip 0x2b)) (.fork (.tip 0x96) (.tip 0x0))) (.fork (.fork (.tip 0x7b) (.tip 0x62)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6f) (.tip 0x45)) (.fork (.tip 0xa0) (.tip 0x0))) (.fork (.fork (.tip 0x89) (.tip 0x0)) (.fork (.tip 0x16) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x68) (.tip 0x3a)) (.fork (.tip 0x9c) (.tip 0x0))) (.fork (.fork (.tip 0x84) (.tip 0x82)) (.fork (.tip 0x6) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x76) (.tip 0x53)) (.fork (.tip 0xa5) (.tip 0x0))) (.fork (.fork (.tip 0x90) (.tip 0x0)) (.fork (.tip 0x22) (.tip 0x0))))))))
def inverseRank : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x51) (.tip 0x89)) (.fork (.tip 0x6c) (.tip 0x0))) (.fork (.fork (.tip 0x73) (.tip 0xa7)) (.fork (.tip 0x7) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x2d) (.tip 0xa8)) (.fork (.tip 0x80) (.tip 0x0))) (.fork (.fork (.tip 0x8c) (.tip 0x0)) (.fork (.tip 0x5c) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x78) (.tip 0x98)) (.fork (.tip 0x10) (.tip 0x0))) (.fork (.fork (.tip 0xa6) (.tip 0xaa)) (.fork (.tip 0x3a) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x23) (.tip 0x9f)) (.fork (.tip 0x1e) (.tip 0x0))) (.fork (.fork (.tip 0x4b) (.tip 0x0)) (.fork (.tip 0x2) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x2c) (.tip 0x92)) (.fork (.tip 0x32) (.tip 0x0))) (.fork (.fork (.tip 0x64) (.tip 0xa5)) (.fork (.tip 0x4f) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6) (.tip 0x3d)) (.fork (.tip 0x49) (.tip 0x0))) (.fork (.fork (.tip 0x7a) (.tip 0x0)) (.fork (.tip 0x7f) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x28)) (.fork (.tip 0x54) (.tip 0x0))) (.fork (.fork (.tip 0x4) (.tip 0x0)) (.fork (.tip 0x8a) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x53)) (.fork (.tip 0x2a) (.tip 0x0))) (.fork (.fork (.tip 0x3b) (.tip 0x0)) (.fork (.tip 0x81) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x5a) (.tip 0x1f)) (.fork (.tip 0x7d) (.tip 0x0))) (.fork (.fork (.tip 0x76) (.tip 0xa4)) (.fork (.tip 0x4d) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6b) (.tip 0x37)) (.fork (.tip 0x52) (.tip 0x0))) (.fork (.fork (.tip 0x18) (.tip 0x0)) (.fork (.tip 0x41) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x6d) (.tip 0x82)) (.fork (.tip 0x36) (.tip 0x0))) (.fork (.fork (.tip 0x17) (.tip 0x14)) (.fork (.tip 0x8f) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xe) (.tip 0xa3)) (.fork (.tip 0xa9) (.tip 0x0))) (.fork (.fork (.tip 0x15) (.tip 0x0)) (.fork (.tip 0x5d) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x66) (.tip 0x7e)) (.fork (.tip 0x87) (.tip 0x0))) (.fork (.fork (.tip 0x21) (.tip 0x30)) (.fork (.tip 0x8d) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x75) (.tip 0x9e)) (.fork (.tip 0x85) (.tip 0x0))) (.fork (.fork (.tip 0x29) (.tip 0x0)) (.fork (.tip 0x44) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x1b) (.tip 0x94)) (.fork (.tip 0xc) (.tip 0x0))) (.fork (.fork (.tip 0xb) (.tip 0x0)) (.fork (.tip 0x8) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x7b) (.tip 0x39)) (.fork (.tip 0x83) (.tip 0x0))) (.fork (.fork (.tip 0x38) (.tip 0x0)) (.fork (.tip 0x7c) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x71) (.tip 0x74)) (.fork (.tip 0x72) (.tip 0x0))) (.fork (.fork (.tip 0x63) (.tip 0x58)) (.fork (.tip 0x84) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x97) (.tip 0x99)) (.fork (.tip 0x31) (.tip 0x0))) (.fork (.fork (.tip 0x19) (.tip 0x0)) (.fork (.tip 0x1c) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x68) (.tip 0x9b)) (.fork (.tip 0x20) (.tip 0x0))) (.fork (.fork (.tip 0x6a) (.tip 0x4c)) (.fork (.tip 0x55) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1) (.tip 0xa2)) (.fork (.tip 0x79) (.tip 0x0))) (.fork (.fork (.tip 0xa) (.tip 0x0)) (.fork (.tip 0x91) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x96)) (.fork (.tip 0x33) (.tip 0x0))) (.fork (.fork (.tip 0x57) (.tip 0x48)) (.fork (.tip 0x3c) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x70) (.tip 0x93)) (.fork (.tip 0x45) (.tip 0x0))) (.fork (.fork (.tip 0x22) (.tip 0x0)) (.fork (.tip 0x3e) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xd) (.tip 0x9d)) (.fork (.tip 0x40) (.tip 0x0))) (.fork (.fork (.tip 0x24) (.tip 0x0)) (.fork (.tip 0x3f) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x2f) (.tip 0x1d)) (.fork (.tip 0x34) (.tip 0x0))) (.fork (.fork (.tip 0x2e) (.tip 0x0)) (.fork (.tip 0x9c) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x86) (.tip 0x43)) (.fork (.tip 0x27) (.tip 0x0))) (.fork (.fork (.tip 0x16) (.tip 0x11)) (.fork (.tip 0x8e) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x61) (.tip 0x9a)) (.fork (.tip 0x2b) (.tip 0x0))) (.fork (.fork (.tip 0x69) (.tip 0x0)) (.fork (.tip 0x62) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x5) (.tip 0x8b)) (.fork (.tip 0x12) (.tip 0x0))) (.fork (.fork (.tip 0x25) (.tip 0x0)) (.fork (.tip 0x90) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x4e) (.tip 0xa0)) (.fork (.tip 0xf) (.tip 0x0))) (.fork (.fork (.tip 0x60) (.tip 0x0)) (.fork (.tip 0x65) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x67) (.tip 0x46)) (.fork (.tip 0x50) (.tip 0x0))) (.fork (.fork (.tip 0x1a) (.tip 0x5b)) (.fork (.tip 0x9) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x77) (.tip 0x95)) (.fork (.tip 0x42) (.tip 0x0))) (.fork (.fork (.tip 0x26) (.tip 0x0)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x6f) (.tip 0x4a)) (.fork (.tip 0x13) (.tip 0x0))) (.fork (.fork (.tip 0x35) (.tip 0x0)) (.fork (.tip 0x56) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x3) (.tip 0xa1)) (.fork (.tip 0x5f) (.tip 0x0))) (.fork (.fork (.tip 0x47) (.tip 0x0)) (.fork (.tip 0x6e) (.tip 0x0)))))))))
def startPack : ℕ := 7084036123302300199217467688750299621093086587221592295488588962438471911243944494557113350746604108913251001119540558692831657928660264031627775682935576710362137279042297399664605297906912824965438716144395800827974809144090878283446425779435717489869428572225403385067485048612552874925165518356064338890273450963685193783767131644532866775058604274421049352050048876444986508785887063382924496743124690580449462670817080485087341943665266896873898030224343112123720811818786332493305436590083285316298472774978943545805766151012477471243461424118780657221649671497694857818282549415405155559789707316831340477326163259987085292216115834323263425165291908261433225629797202791408007988135045876383013073318304768713480011038188316315299564980207333237103080237146351349

def fzero (x : ℕ) := (startPack / 2^(15*x)) % 32768
def near (x : ℕ) := RQTenPub.U.filter fun y =>
  x ≠ y ∧ ∃ i ∈ RQTenPub.E, x ∈ row i ∧ y ∈ row i
def turn (f g : ℕ → ℕ) : Prop :=
  ∀ x ∈ RQTenPub.U, (near x).card = 2 → g x = f x ∧ (near x).image g = (near x).image f

def twist (f g : ℕ → ℕ) : Prop :=
  ∀ c ∈ centers, g c = f c ∧
    ((g (lhs.get c) = f (lhs.get c) ∧ g (rhs.get c) = f (rhs.get c)) ∨
      (g (lhs.get c) = f (rhs.get c) ∧ g (rhs.get c) = f (lhs.get c)))

def adjacent (x : ℕ) := ((RQTenPub.eSet.filter fun i => x ∈ RQTenPub.tab i).biUnion RQTenPub.tab).erase x
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma near_eq (x : ℕ) : near x = adjacent x := by
  ext y
  simp only [near,RQTenPub.U,mem_filter,mem_biUnion,RQTenPub.edge_eq,RQTenPub.full,
    adjacent,mem_erase]
  constructor
  · rintro ⟨_,h,i,hi,hx,hy⟩
    exact ⟨Ne.symm h,i,⟨hi,hx⟩,hy⟩
  rintro ⟨h,i,⟨hi,hx⟩,hy⟩
  exact ⟨⟨i,hi,hy⟩,Ne.symm h,i,hi,hx,hy⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem centers_ok : ∀ c ∈ centers,
    c ∈ RQTenPub.uSet ∧ (adjacent c).card = 2 ∧ adjacent c = {lhs.get c,rhs.get c} ∧
      c ∈ D ∧ lhs.get c ∈ D ∧ rhs.get c ∈ D := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem deg_ok : ∀ c ∈ RQTenPub.uSet, (adjacent c).card = 2 → c ∈ centers := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem turn_iff (f g : ℕ → ℕ) : turn f g ↔ twist f g := by
  simp only [turn,RQTenPub.fixed_eq,near_eq]
  constructor
  · intro h c hc
    obtain ⟨hu,hn,he,_⟩ := centers_ok c hc
    obtain ⟨hh,hh'⟩ := h c hu hn
    rw [he,image_insert,image_singleton,image_insert,image_singleton] at hh'
    refine ⟨hh,?_⟩
    have hm : ∀ y, y = g (lhs.get c) ∨ y = g (rhs.get c) ↔
        y = f (lhs.get c) ∨ y = f (rhs.get c) := by
      intro y
      simpa only [mem_insert,mem_singleton] using Finset.ext_iff.mp hh' y
    have h₁ := hm (g (lhs.get c))
    have h₂ := hm (g (rhs.get c))
    have h₃ := hm (f (lhs.get c))
    have h₄ := hm (f (rhs.get c))
    grind
  intro h c hu hn
  have hc := deg_ok c hu hn
  obtain ⟨hh,h'⟩ := h c hc
  refine ⟨hh,?_⟩
  rw [(centers_ok c hc).2.2.1,image_insert,image_singleton,image_insert,image_singleton]
  rcases h' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]
  rw [h₁,h₂]
  ext y
  simp [or_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem base_ok : ∀ x ∈ D, baseline.get x ∈ D ∧ q (baseline.get x) = fzero x ∧
    baseline.get (inverseRank.get x) = x ∧
    (RQTenNeed.freeBits.testBit x = false → x ∈ RQTenPub.uSet) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem owner_ok : ∀ x ∈ RQTenPub.uSet,
    let c := owner.get x
    c ∈ centers ∧ (x = c ∨ x = lhs.get c ∨ x = rhs.get c) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem path_ok : ∀ c ∈ centers, c ∈ RQTenPub.uSet ∧ lhs.get c ∈ RQTenPub.uSet ∧ rhs.get c ∈ RQTenPub.uSet ∧
    RGTwo.code (baseline.get c) = RGTwo.code c ∧
    RGTwo.code (baseline.get (lhs.get c)) = RGTwo.code (lhs.get c) ∧
    RGTwo.code (baseline.get (rhs.get c)) = RGTwo.code (rhs.get c) ∧
    RGTwo.code (lhs.get c) = RGTwo.code (rhs.get c) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem free_ok : ∀ i ∈ range 51, vpoint.get i ∈ D ∧ vpoint.get i ∉ RQTenPub.uSet ∧
    ∀ t ∈ D, RGTwo.code t = RGTwo.code (vpoint.get i) →
      inverseRank.get t ∈ RQTenPub.uSet ∨ ∃ a ∈ xlist i,
        source.get a = vpoint.get i ∧ target.get a = t := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem leaf_ok : ∀ i ∈ Ico 51 91,
    vpoint.get i ∈ centers ∧ ∀ y ∈ [lhs.get (vpoint.get i),rhs.get (vpoint.get i)],
      ∃ a ∈ xlist i, source.get a = lhs.get (vpoint.get i) ∧ target.get a = baseline.get y := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem choice_ok : ∀ i ∈ range 91, ∀ a ∈ xlist i, ∀ y ∈ piece i,
    (y = source.get a ∧ readChoice a y = target.get a) ∨
    (vpoint.get i ∈ centers ∧ source.get a = lhs.get (vpoint.get i) ∧
      y = rhs.get (vpoint.get i) ∧
      (target.get a = baseline.get (lhs.get (vpoint.get i)) →
        readChoice a y = baseline.get (rhs.get (vpoint.get i))) ∧
      (target.get a = baseline.get (rhs.get (vpoint.get i)) →
        readChoice a y = baseline.get (lhs.get (vpoint.get i)))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem included : RQTenPub.uSet ⊆ D := by decide +kernel

def swp := Equiv.swap (22 : ℕ) 83 * Equiv.swap (24 : ℕ) 87 * Equiv.swap (29 : ℕ) 93
def sourceF (s : Bool) (x : ℕ) := if s then fzero (swp x) else fzero x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma rotate_ok : ∀ s : Bool, ∀ v ∈ D,
    rotate s v ∈ D ∧ RGTwo.code (rotate s v) = RGTwo.code v ∧ rotate s (rotate s v) = v := by
  decide +kernel

lemma twice (s : Bool) (v : ℕ) : rotate s (rotate s v) = v := by
  by_cases h : v < 171
  · exact (rotate_ok s v (mem_range.mpr h)).2.2
  simp [rotate,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma source_ok : ∀ s : Bool, ∀ x ∈ D, q (rotate s (baseline.get x)) = sourceF s x := by
  decide +kernel

end RQTenData
end
end

section
open Finset JR11Code JG11 RQTenRefine
noncomputable section
namespace RQTenData

variable {σ : ℕ → ℕ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma frozen (ht : twist baseline.get σ) (x : ℕ) (hx : x ∈ RQTenPub.uSet) :
    RGTwo.code (σ x) = RGTwo.code x ∧
      ∃ y ∈ RQTenPub.uSet, σ y = baseline.get x := by
  let c := owner.get x
  have facts : c ∈ centers ∧ (x = c ∨ x = lhs.get c ∨ x = rhs.get c) := owner_ok x hx
  obtain ⟨hc,hl,hr,hcc,hcl,hcr,hlr⟩ := path_ok c facts.1
  obtain ⟨fc,hpair⟩ := ht c facts.1
  rcases facts.2 with e|e|e
  · rw [e]
    exact ⟨by rw [fc,hcc],c,hc,fc⟩
  · rw [e]
    rcases hpair with h|h
    · exact ⟨by rw [h.1,hcl],_,hl,h.1⟩
    exact ⟨by rw [h.1,hcr,hlr],_,hr,h.2⟩
  rw [e]
  rcases hpair with h|h
  · exact ⟨by rw [h.2,hcr],_,hr,h.2⟩
  exact ⟨by rw [h.2,hcl,hlr],_,hl,h.1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma coverX (ht : twist baseline.get σ) (hp : Legal σ)
    (hd : ∀ x ∈ D, σ x ∈ D)
    (hc : ∀ x ∈ D, RGTwo.code (σ x) = RGTwo.code x) : Cover σ xlist := by
  intro i hi
  by_cases hf : i < 51
  · obtain ⟨hx,hx',h⟩ := free_ok i (mem_range.mpr hf)
    have hy := hd _ hx
    rcases h _ hy (hc _ hx) with hin|⟨a,ha,hs,he⟩
    · obtain ⟨y,hy',hh⟩ := (frozen ht _ hin).2
      rw [(base_ok _ hy).2.2.1] at hh
      have eq := hp y (mem_range.mp (included hy')) _ (mem_range.mp hx) hh
      exact (hx' (eq ▸ hy')).elim
    exact ⟨a,ha,by rw [chosen,hs,he]⟩
  obtain ⟨hv,h⟩ := leaf_ok i (mem_Ico.mpr ⟨le_of_not_gt hf,hi⟩)
  rcases (ht _ hv).2 with h1|h1
  · obtain ⟨a,ha,hs,he⟩ := h (lhs.get (vpoint.get i)) (by simp)
    exact ⟨a,ha,by rw [chosen,hs,he,h1.1]⟩
  obtain ⟨a,ha,hs,he⟩ := h (rhs.get (vpoint.get i)) (by simp)
  exact ⟨a,ha,by rw [chosen,hs,he,h1.1]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma readLaw (ht : twist baseline.get σ) : Law σ := by
  refine ⟨fun c hc => (ht c hc).1,?_⟩
  intro a ha ca y hy
  obtain ⟨hi,hmem⟩ := (facts ha).2.2.1
  rcases choice_ok _ (mem_range.mpr hi) a hmem y hy with ⟨he,hh⟩|⟨hc,hs,hy',h1,h2⟩
  · rw [hh,he]; exact ca
  unfold chosen at ca
  rw [hs] at ca
  rcases (ht _ hc).2 with h|h
  · rw [h1 (ca.symm.trans h.1),hy',h.2]
  rw [h2 (ca.symm.trans h.1),hy',h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma lower (s : Bool) {g : ℕ → ℕ} {J : Finset ℕ} (ht : turn (sourceF s) g) (hs : RQTenPub.short g J) :
    ∃ σ : ℕ → ℕ, Legal σ ∧ Cover σ xlist ∧ Law σ ∧
      ∀ i ∈ J, i < 175 → RQTenNeed.price (rotate s ∘ σ) i ≤ 73 := by
  obtain ⟨m,⟨⟨im,inj⟩,valid,_⟩,small⟩ := hs
  have ex (x) : ∃ y, x ∈ D → y ∈ D ∧ q y = g x := by
    by_cases hx : x ∈ D
    · have hg : g x ∈ D.image q := by rw [imageQ,← im]; exact mem_image_of_mem _ hx
      obtain ⟨y,hy,e⟩ := mem_image.mp hg
      exact ⟨y,fun _ => ⟨hy,e⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose raw hq using ex
  have hd (x) (hx : x ∈ D) : raw x ∈ D := (hq x hx).1
  have hi : Set.InjOn (q ∘ raw) (↑D : Set ℕ) := by
    intro x hx y hy he
    exact inj hx hy ((hq x hx).2.symm.trans (he.trans (hq y hy).2))

  let σ := rotate s ∘ raw
  have hd' (x) (hx : x ∈ D) : σ x ∈ D := (rotate_ok s _ (hd _ hx)).1
  have er : rotate s ∘ σ = raw := funext (fun x => twice s (raw x))
  have hp : Legal σ := by
    intro x hx y hy he
    have hx' : raw x = raw y := by
      have hh : (rotate s ∘ σ) x = (rotate s ∘ σ) y := congrArg (rotate s) he
      rwa [er] at hh
    exact hi (mem_range.mpr hx) (mem_range.mpr hy) (congrArg q hx')
  have lift {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (he : g x = sourceF s y) :
      σ x = baseline.get y := by
    have h := distinct (hd _ hx) (rotate_ok s _ (base_ok _ hy).1).1
      ((hq _ hx).2.trans (he.trans (source_ok s y hy).symm))
    change rotate s (raw x) = baseline.get y
    rw [h,twice]
  have ht' : twist baseline.get σ := by
    intro c hc
    obtain ⟨_,_,_,hc',hl,hr⟩ := centers_ok c hc
    obtain ⟨ha,hb⟩ := (turn_iff _ _).mp ht c hc
    refine ⟨lift hc' hc' ha,?_⟩
    rcases hb with h|h
    · exact Or.inl ⟨lift hl hl h.1,lift hr hr h.2⟩
    exact Or.inr ⟨lift hl hr h.1,lift hr hl h.2⟩
  have hm : RGTwo.atRow (q ∘ raw) m := by
    intro i h
    have hrow : (row i).image (q ∘ raw) = (row i).image g := image_congr fun x hx =>
      (hq x (mem_filter.mp hx).1).2
    rw [hrow]
    exact ⟨mem_powerset.mp (valid i h).1,(valid i h).2⟩

  have col := RQTenNeed.forces_color hd hi hm fun x hx he =>
    (rotate_ok s _ (hd _ hx)).2.1.symm.trans (frozen ht' x ((base_ok x hx).2.2.2 he)).1
  have colors (x) (hx : x ∈ D) : RGTwo.code (σ x) = RGTwo.code x :=
    (rotate_ok s _ (hd _ hx)).2.1.trans (col _ hx)
  refine ⟨σ,hp,coverX ht' hp hd' colors,readLaw ht',?_⟩
  intro i hJ hi'
  have hv := hm i (mem_range.mpr hi')
  rw [er]
  exact (RQTenNeed.value raw hd hi i hv.1 hv.2).trans (small i hJ)

end RQTenData
end
end
