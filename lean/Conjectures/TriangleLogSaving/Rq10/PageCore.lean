import Conjectures.TriangleLogSaving.Rq10.Geometry

section
/- Computational forms of the constants from Jg11.Decoder and Jg11.Forward,
   goldbach-proofs cd44c8710a3f920943b1be83e880c8fca9abab4a. The companion
   module identifies these functions with the published definitions. -/
namespace RQTenLite
def tags : List ℕ := [ 0x7f0d2725ecb1e2b4626a0a3b2d73683b992b1fdb65,
    0x158574baf1e1cb888915ae42e313b2d8b89752a8667,
    0x6893176704c5cbda9bcf508f0914ec519723f4f01c,
    0x109961f53da87b841c08c9d94977b352f13a48e3f0f,
    0x0,
    0x0,
    0x5d2ec18ebd17d1ec08ac7d375afbfa77211f6b92e7,
    0xcab16a377a26f3b1c9396d8ec9d4823dc7d19617e,
    0x1e3115e3178bb8fb3c422a06c910a25e7342a602b1,
    0x15624a48ef39f13b75faef26869b5ea4aab9193352e,
    0x1793b5773f6ad607a70fb49272cfc514dfec30be98e,
    0x76184cfd905d1ed53fbe3a1b2f176f4582f052454a,
    0x15d0078a491767687f3b1087871ee0b1c61c047e3a9,
    0x177ec53fa16e9617c9841f6ce8c2ac7df11df144e22,
    0x70ed3363aacbc6f180bdf000fa2d06c86d5c07a45b,
    0xe608bb55fc2d4f221b52eb71c55c67eff73a035eb,
    0x17b89d562b3e50cd3e244dcdec0956c71981fe4cc66,
    0x284d4e299582700fcd43745a17625b3f2f9a0499f8,
    0x10035f5cf3f08cb504d01abca12e293e210459014a,
    0x374a63497da25e94b21848e508d4c1f37ab540281c,
    0x6a3fb92e3421de0181e2b1a15ed51bc456347739db,
    0x1156282a864594bdb190bbaeaebd3a7a024ed6eeffa,
    0x158b83d213ee05839a9cf6dc47b3ddda8d2d879d5a7,
    0x14ea0003c74498ab49921735dc5bfa1e3be6a433d43,
    0x4fdd283355f9d0aeb17ac0699b46ec9152ec161da2,
    0x10faac0a6d80f27baaa0c798910af548a231cd6c9ff,
    0x6dd9608dddf4546a284b09e6e542e2e671def6732f,
    0x104d0004bdd1f4816f147e28606d06daef950a4e9e6,
    0x2eeab9b41caccfb9281e6e9dbda517d260127fc050,
    0x15dfd12e7a671da9ed797b8b5bff9599e2f34e7c88f,
    0x3f91f7d5f15247bf4cbabbb9b77634a68bab91153a,
    0x1532e5bb152e08f445cb3ebe91c12565538ddf6e7f7,
    0x496304f9a8d8c926d2d6e290ec6aa6727b6c3456b1,
    0x16ef94ddc11888b50e25e68b4941aeb29731bcb05f9,
    0x1274ff069132e02399b2f89300e337bd3dd5cbcf8c,
    0x22d539ce56b972250014a1ccab53ae94abe0fdd9b7,
    0x1380b3048df8436e3d99e4f5c3fa8a6567f614120e,
    0x16fbeb07f36332c6569a2442db9c7dbfd8ea2d3f306,
    0x2fd3fd37e9c35a7d5cb1dc4d7b4459ea206b34f3af,
    0x65afd3dd1283feb6b27e11628a0a42ceb68f03c50f,
    0x164a86a952acfa5cf742f918fbd85a01f01e75c8119,
    0x103ed36bdb5e58a0b683232187e589f5e5dd68a3c0f,
    0x27e9b03e736b9bb760af40abfaa0d0bc89744f554b,
    0x111f29e5e3b03f25fd92d1c77019abd4dc6c3717241,
    0x14ec1c6b3389bffb31071f0ea9c3e1559225cf90bc2,
    0x1252414917773c410aa822ac931a145b953af3499b0,
    0x4e7dfb23b937225d3764101e41590d611270644212,
    0x3a4ea1c36d11b3124a896fde583750b0eaf01f779c,
    0x380bf21b3b55c5d5049650bd441701ec2387bc28e3,
    0x46555ebc0132916bd6771b5bb1e6c1b5e6db944d02,
    0x14bdd0c8de85f76491cad3d5901fc4e4ea0aa083362,
    0x15e9deb3f6c14b6afb18999e2bd62c68b19b3727f07,
    0x16ea7d818061ccf1d7984523be75d6ae802cdfa752a,
    0x173237a6e2a4ff1620d7cf505f1b1cb4c87b974ea69,
    0x13bc545a7832743c3ef2bcc1cf795795e3feda6daf3,
    0x1271e1390693bdc03a48fc9626495597054c450ced1,
    0x116bbd1f130e98f08ce3538e88e4e0918a7cf7ffc76,
    0x109ad20616b2dd6c39cdefdc9ece39a9fd796f3b1b4,
    0x6420a7ce42dba3eac669b168b25db6f60d34d2419f,
    0x11e59782aff8bff0af82158cdacdbc7b419a6d7ef8f,
    0x142e6ecd5d85e139ce1620dc86f5791224c8297733f,
    0x1399128748a86d0984fb9327431cd15e8d2a051292f,
    0x2352b96d885671f26842347fc818ee8f6f8e6bf594,
    0x6367a1d27a957a0c26c16f4eaddc274756ad0611bb,
    0x3245b960f6a942590b0eebae06974da14745f184ec,
    0x8b7b00570fac13ec618cf873319c0c70b8e476ef,
    0x7dc924f8c7b2c5357a8e6278c44f4633fbaf11a042,
    0x171aa12e0d8e39d881e2b0e811ceb340b35f730c3b8,
    0x10db022a54bd23a83c0227566efa227d7127ec03f70,
    0x11514bba978f86c69078164ef451548a39a5d0eadbb,
    0x55ad835707d673e13a6ae3f913943cbda39a86c77c,
    0x1307c635c838a62ed8fe428b9f8d5fc5f2eee9d105c,
    0x3b7f731b86bc9720c2ffc9eef768f1824572cdfabb,
    0x1639b826add8c2dbe0d9512a31e6415fbafa15dd513,
    0x17001dc499e3f06a3174330deffa0018559bb2d7e2b,
    0x1135e5de1bc0d0740ff72a387be20e0fcc4dbc7ce90,
    0x6e9104af98f072fa50c3e79d959c5184d2e5022c56,
    0x13cfcf4a2671d62a371a0aaa2942c81d0d410b5a43a,
    0x153de5850c8c95a5877020c3a2efbe6551eb4c7c036,
    0x144931f9d97bef69a561199d817ff3dc4111e434d3e,
    0x5dc2be9afe323aba2c47dc2a0b7774144c3c95a15e,
    0x1251cd0475398ce677afd62a92599ad8156cb33ad7b,
    0x324e56c8247aa34c8d73e85f917159bcfb30f41d24,
    0x138e56fa515f23a9a97f5ba67df7ab59eac76fad8b9,
    0x165c2ea57eb0f6d73d1ae57ec25fc1d20a3e33b3236,
    0x17c8e8fd52cb4c5fa10614ce6f77f7c24b789e7bf25,
    0x133eff85114df5cd12cdbeef3e82c915f749464fc5a,
    0x3b2b218319c40a97695e390089121dcefc1025703e,
    0x1003d5425f963a17efb8a0c705184b39d0500a23489,
    0x315be577693fceacc4acb6b5f7e02a1b933c442184,
    0x16a3a77fdbd7f3780bd79c655d46858f4e9edb1b5a1,
    0x5c612bef6eec03938cff62ff3ee0228b6397d23c83,
    0x42d76707bf0c7c18375731cf6efd1ea7f08625f6b6,
    0x11108afe0875e9112f0dcb6ef700584fd4b7f5fcf3c,
    0x3be585267d4e75603d802c7256e4894417aa888d56,
    0x2513f9c25dd6e1f86cd742a663ba5b3f19e0d8144a,
    0x10b0653abcdbe8a157cf119abe6e5e7326fa140f47,
    0x55f0ae3b8e42151f7b3ebaeff6b6d647299ed2d48f,
    0x117e0ca708643b246663cd3b7c4c5af736101bf9847,
    0x65e4c04080cd998d01a8cdfd7aa540ba7b1b4f6eb8,
    0x15cd5c23b5bc79874e692a6fa9bc474f44affefc8c0,
    0x147d7c240954de6131b06d8ca2e207b59c789219052,
    0x154b2dda713824b9083466bcde07f381c19970ce1da,
    0x4c184abb5c83564e2bcc34e8871e91e0b0f43dca52,
    0x14beabdae08ea862cf5d9df036ffad91a5743d462f4,
    0x76720743a7fdf88c639704bbabc3d7745512d5b279,
    0x12aca6ac19bbfb31998ef7feeaedbdcf8c42841dd45,
    0x2bca2014fe9f76416e897c817e1fb9ce410d94fc37,
    0x110146e91553e2b267048f85cd38fe6ecdf627dceee,
    0x413facf70252de70cf1891a80e5c7a0fba60f1cfe9,
    0x1338bf5f0da821db3f1c37759ff9786018f91650b05,
    0x2265f7f5773f1494a82ac4f73219373b48c9498ea1,
    0x6ad41a3c7fbb94f77c22518d47d1d77db2a05aea53,
    0x394661931a6cc73efc4a15374a789a2e0684cb9af0,
    0x264705f06efa9a0a6014e08a3bf13ca54246179649,
    0x13585bcf525f592bb3cb42b4804b605b37d43838cf6,
    0x42609cbd16a000c972bd7681546fca1a7ce4f051a4,
    0x51e63614e8b6832d88121f9f7ccc18fbdc13d2a15c,
    0x1de87551d5975b93320025bfb6ccd9bdd6b85e9d28,
    0x36299525cfb00804b51e66c6baaeffc9350492695f,
    0x6536e22c0765c4e098166ca57ff86bfc80ebdb46bc,
    0x5fb43db9140b98150217cf6543a1f902b2e2d74a44,
    0x2329c912b54d30b732364e5ee72cbcc0b3a7f79cbe,
    0x4a5ecfaf9772f58c7d866c0c8768905ba57c9f0281,
    0x191567989d34533f08234c847c0222958851252fc8,
    0x178063690662a5628703568be12652f3ed2d7e359c1,
    0x14b93da58cf601dbaa6782fe83903cf3e187495d5ca,
    0x11e9f0aa13f145814d692e599a5f29dfbfb5ae81661,
    0x118ec52c0c873908c5a1a3d53d3cbf3ae480805867a,
    0x7a7737cbb3481e73c3d28be0650bc39a49d3ed4493,
    0x1078d0cf155095345643fdc93b59afa71382d0c5f9,
    0x7a03d9806ebe9e78fede36ce78fbf3ad6117eff5fc,
    0x13b1f22d6a4f154013f121f5bc0353384114f81d9a6,
    0x70fa213b3aa838513cfb715ae1396e9d1a307df99c,
    0x5c240e782de480d96e1984e854410a3830bda5639b,
    0x162d09ddaf374a7888f020056974899b01309779845,
    0x145ae8a34f02bd200c529acc8e30a0ea2169bf500e2,
    0x142e9706723526e31e0a69ae078c9761d4076a60ed1,
    0x15194390b4a23fc5ec84c705fc6b7e76585313bf66b,
    0x28217f3c6415b574bc94be1d4c2fd54d85f633bf2e,
    0x158f822224bdeffebcd1993245a45f6453857cdf186,
    0x151e7775a667ab65e345f4fa67e61f105287e49d379,
    0x130134744984e005a3ccbc7ac1e2676fc908f50a75e,
    0x417110f79fcf1190b307ec5c0fcea4e8a8e5e36adc,
    0x165ea102cd3f3a1bdd30e816a5d26f91b542123e6be,
    0x1232691ea5ac1cbc39885fc337c1e3e09094775dcea,
    0x10c59a8b86f58c7dea33db0590a4b0e2acde839c797,
    0x1038020f28a505ecec1a4c168f432c57813fa4d47a2,
    0x161a1880edc170aa589f688186889c6b09bf0acf939,
    0x30d969974354885db5fd45afe87011f6763077585f,
    0x2c17d6face538e0a034197c4fb2d34ed31e667632f,
    0x2b0cb4f9d0546e8cbb88c67e336123757d1bc908ee,
    0x7d0062bcbb04b54d6f07dc74e530ed5d0598d26a96,
    0x14d97e6421d480b61e5766f168f45462c0753975d41,
    0x10cd4977d382d7f74c55fd4c1687d468e50ade062b1,
    0x1229f212cd051714297b7973819b3fa304ac9fc6061,
    0x6f9cdbfaf56bf225eb7b8768a7176bd82a0f53be6f,
    0x149ce16c25fa361114e8710a8274d2614ecdaaf6e9b,
    0x1270682f3bac26adf1af926caf490a3ebe4e4ff612,
    0x12866ef6238cb2a3019abb6bf8e1b5f25bfb0b6881f,
    0x7ba1b3123461cbd00e98a1df716a0263aaa0df21fe,
    0x6fd2f925f637c25661982f32724f702a0ecd4ea3a0,
    0x2f950835b93b39741d491dec51f1641cb9071ceecd,
    0x12a08195251f9c30b85a2134dd5337617b531e32e24,
    0x66f5f79adcc9b2318a9029e36c685c22b17c906f3f,
    0x6e4e8036bab2ccdeec07e060d769873561c35e8cf7,
    0x11bdbaa32cc88e1fcc06f0703fe8312472d46368db3,
    0x62e13f6193c4b644ea7e7c8506f511a601435ba279,
    0x41b2d24a1f8cd9b27cbb3fc23c208b08b4ad576540,
    0x1265234d499b59ace760d59635f4b72ab521fc8b55b,
    0x56f710aedcb534cde41e4c748e81df1a235c0a8c51 ]
def tag (x : ℕ) := tags.getD x 0
def ker : ℕ := 0xf85d4fc37b20c01d2c4cb405e2fd471bf4c8f4f6f2
def tape : ℕ := 49015477768323113037693431032479005366124546488577395532876866348182464089039892595634842680280456982072754497318181909695750610079724134915354948163829532967745915050510842869726299290518533365589265300354211524454307310412393239900248180570514643611325489151810015883347030248500034381248294938729835242182588619059866131673238148097360387487502582612979532269689901445553443169542043022117901614751132132493125466845788887399511230601498184568777859750881213485856592474608501633625485228719414083440115436977579640326321494625918691237169599324710576970910273521141340719057952938950464220245381880281372963860378160127726537233278582462540746316742927158572723518895096552697698984448066712353835570223812906106062401658168667651565629802856289892297391463259252623660759903182556905994707792936486988670832773634536161387453685001641152430103220422584823323835646471361720555687579504353550339075486133416757658620240375444484998672181844816852006535340410213566680241949239509245611734664268804348213037404343543608399288780454690908191090478877558691537310894578288322389629697322243650589806613317417973143064925650735492051539679600300794962469745327021774626811428159978185390114648459989788486820435941566497625308872478569682427091985066199677960102444587830029526078755607871530787912864607162261788417906511078240990695986085596530032454461470994939990341044326548568896570608142867752363420406829903970240591044075051346174843115465880682404773750068125368960442384644740859679148278712220428463100108288505912877638696183018802098807696087702665099015325252587936763943299265989261828902417865471654713757508097605319340369557186426926340798012753801217482442877619322060201653753693832117947791150334842098355765649714171829024854305798083270641584542310395878760834410419945150637587394844646880894047082852649309727143174382492571785119220380713959502828353128239718735327009650928234998024649936136929244103171122988291859233181782788264192205528232027057343713599704862892659284270616566606125773745061690379077536847411315944883050841975432960169159053083159265780186872858672333772838893116820206622452277340912123097444027017050301849502579282981455506842345988563828517157844327641633394527283868732259092863458705405299932015267924257618168771517283272238507048051425968028986654822073627321269687984833499359813993254954245647387169886618913776851544176151971009382634108601265498827568863319676399621559986596268710162343725661022325307084552
def byteAt (x k : ℕ) : ℕ := (tape / 2^(8*(6*x+k))) % 256

def incident (x : ℕ) : ℕ :=
  (2 ^ byteAt x 0 ||| 2 ^ byteAt x 1 ||| 2 ^ byteAt x 2 |||
   2 ^ byteAt x 3 ||| 2 ^ byteAt x 4 ||| 2 ^ byteAt x 5) >>> 1


def cells (i : ℕ) := (List.range 171).filter fun x => (incident x).testBit i
def valTag (σ : ℕ → ℕ) (l : List ℕ) := l.foldr (fun x a => tag (σ x) ^^^ a) 0

def multi : ℕ := 0x80000000000000000000000000000000000000000040000000000000000000000000000000000000000020000000000000000000000000000000000000000010000000000000000000000000000000000000000008000000000000000000000000000000000000000004000000000000000000000000000000000000000002000000000000000000000000000000000000000001
def selectBits : ℕ := 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
def weight (x : ℕ) := (((x % 2^169) * multi) &&& selectBits) % 255
end RQTenLite
end

section
open Finset RQTenLite RQTenRefine
noncomputable section
namespace RQTenData
def baseline : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x1c) (.tip 0x50)) (.fork (.tip 0x4d) (.tip 0x0))) (.fork (.fork (.tip 0x49) (.tip 0x9b)) (.fork (.tip 0x3b) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x48) (.tip 0x6b)) (.fork (.tip 0x47) (.tip 0x0))) (.fork (.fork (.tip 0xa6) (.tip 0x0)) (.fork (.tip 0x15) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x6e) (.tip 0x77)) (.fork (.tip 0xa5) (.tip 0x0))) (.fork (.fork (.tip 0x8c) (.tip 0x90)) (.fork (.tip 0x9) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x32) (.tip 0x88)) (.fork (.tip 0xa1) (.tip 0x0))) (.fork (.fork (.tip 0x3e) (.tip 0x0)) (.fork (.tip 0x8) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x2c) (.tip 0x61)) (.fork (.tip 0x76) (.tip 0x0))) (.fork (.fork (.tip 0x2d) (.tip 0xa2)) (.fork (.tip 0x24) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xaa) (.tip 0x8e)) (.fork (.tip 0x4c) (.tip 0x0))) (.fork (.fork (.tip 0x5d) (.tip 0x0)) (.fork (.tip 0x81) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x4e) (.tip 0x30)) (.fork (.tip 0xa9) (.tip 0x0))) (.fork (.fork (.tip 0x4) (.tip 0x0)) (.fork (.tip 0x40) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x71) (.tip 0x7d)) (.fork (.tip 0x70) (.tip 0x0))) (.fork (.fork (.tip 0x65) (.tip 0x0)) (.fork (.tip 0x7e) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x78) (.tip 0x8a)) (.fork (.tip 0x57) (.tip 0x0))) (.fork (.fork (.tip 0x35) (.tip 0x99)) (.fork (.tip 0x73) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x4b) (.tip 0x84)) (.fork (.tip 0x52) (.tip 0x0))) (.fork (.fork (.tip 0x44) (.tip 0x0)) (.fork (.tip 0x41) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x39) (.tip 0x6c)) (.fork (.tip 0x8f) (.tip 0x0))) (.fork (.fork (.tip 0x5c) (.tip 0xa8)) (.fork (.tip 0x29) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x27) (.tip 0x93)) (.fork (.tip 0x2) (.tip 0x0))) (.fork (.fork (.tip 0x68) (.tip 0x0)) (.fork (.tip 0x34) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x14) (.tip 0x3)) (.fork (.tip 0x87) (.tip 0x0))) (.fork (.fork (.tip 0x37) (.tip 0x28)) (.fork (.tip 0x6) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x23) (.tip 0x85)) (.fork (.tip 0x6f) (.tip 0x0))) (.fork (.fork (.tip 0x4a) (.tip 0x0)) (.fork (.tip 0x22) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x1a) (.tip 0x63)) (.fork (.tip 0x1b) (.tip 0x0))) (.fork (.fork (.tip 0x3d) (.tip 0x0)) (.fork (.tip 0x7f) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x58) (.tip 0x96)) (.fork (.tip 0xc) (.tip 0x0))) (.fork (.fork (.tip 0x75) (.tip 0x0)) (.fork (.tip 0x86) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x19) (.tip 0x7c)) (.fork (.tip 0x72) (.tip 0x0))) (.fork (.fork (.tip 0x26) (.tip 0x9f)) (.fork (.tip 0x13) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xa3) (.tip 0x79)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x51) (.tip 0x0)) (.fork (.tip 0x1) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x67) (.tip 0x80)) (.fork (.tip 0x54) (.tip 0x0))) (.fork (.fork (.tip 0x36) (.tip 0x5a)) (.fork (.tip 0x33) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x31) (.tip 0x91)) (.fork (.tip 0x5) (.tip 0x0))) (.fork (.fork (.tip 0x9e) (.tip 0x0)) (.fork (.tip 0x59) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0xb) (.tip 0x56)) (.fork (.tip 0x55) (.tip 0x0))) (.fork (.fork (.tip 0x2b) (.tip 0xa4)) (.fork (.tip 0x7b) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x3a) (.tip 0x97)) (.fork (.tip 0x69) (.tip 0x0))) (.fork (.fork (.tip 0x2f) (.tip 0x0)) (.fork (.tip 0x16) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xd) (.tip 0x66)) (.fork (.tip 0x62) (.tip 0x0))) (.fork (.fork (.tip 0x10) (.tip 0x0)) (.fork (.tip 0xa) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x9d) (.tip 0x8d)) (.fork (.tip 0x7a) (.tip 0x0))) (.fork (.fork (.tip 0x94) (.tip 0x0)) (.fork (.tip 0x42) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x1f) (.tip 0x5e)) (.fork (.tip 0x83) (.tip 0x0))) (.fork (.fork (.tip 0x18) (.tip 0x9a)) (.fork (.tip 0x21) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x4f) (.tip 0x95)) (.fork (.tip 0x9c) (.tip 0x0))) (.fork (.fork (.tip 0x45) (.tip 0x0)) (.fork (.tip 0x20) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x2e) (.tip 0x8b)) (.fork (.tip 0x38) (.tip 0x0))) (.fork (.fork (.tip 0x53) (.tip 0x0)) (.fork (.tip 0x12) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xe) (.tip 0x89)) (.fork (.tip 0xa7) (.tip 0x0))) (.fork (.fork (.tip 0x3c) (.tip 0x0)) (.fork (.tip 0x1e) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x60) (.tip 0x46)) (.fork (.tip 0x3f) (.tip 0x0))) (.fork (.fork (.tip 0x43) (.tip 0xa0)) (.fork (.tip 0x7) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x2a) (.tip 0x11)) (.fork (.tip 0x25) (.tip 0x0))) (.fork (.fork (.tip 0x92) (.tip 0x0)) (.fork (.tip 0x17) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x5b) (.tip 0x6a)) (.fork (.tip 0x64) (.tip 0x0))) (.fork (.fork (.tip 0x1d) (.tip 0x0)) (.fork (.tip 0xf) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x82) (.tip 0x98)) (.fork (.tip 0x5f) (.tip 0x0))) (.fork (.fork (.tip 0x6d) (.tip 0x0)) (.fork (.tip 0x74) (.tip 0x0)))))))))
def otherTarget : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x60)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x8))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x2f)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0xe)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x1b)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x48)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x11))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x3f)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x10)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0xa1)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x4b)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x3))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x3c)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x18)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x25)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x32)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x54)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x1d)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x33)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x19))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x2e)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x74))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x92)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x8c)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x2a)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x28))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x83)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x4)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x3b)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0xd)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x30))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x57)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x37)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x2)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x71)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x38)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x45)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x1)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x6e))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x4e)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x7c))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x94)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0xa6)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x4c)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x58)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x5a))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0xa5)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x9e)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x7b)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x5b)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x95))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x76)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x43)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x5f)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x82)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x52)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x4d)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x20)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0xa3))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0xaa)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x6c))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x65)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x2b)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x7a)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x9d)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0xa9)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x44)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x40)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x78))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x4f)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x93))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x47)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x3d)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0xa7)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x26)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x64)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x3e)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x7e)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x67))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))))))))
def piece : ℕ → List ℕ := fun i =>
  ([[89],
   [94],
   [97],
   [99],
   [100],
   [102],
   [103],
   [104],
   [106],
   [107],
   [109],
   [111],
   [112],
   [114],
   [117],
   [118],
   [119],
   [121],
   [122],
   [123],
   [125],
   [128],
   [131],
   [132],
   [133],
   [135],
   [136],
   [137],
   [141],
   [142],
   [143],
   [144],
   [145],
   [146],
   [148],
   [150],
   [152],
   [153],
   [155],
   [156],
   [157],
   [158],
   [159],
   [160],
   [161],
   [162],
   [164],
   [165],
   [167],
   [168],
   [170],
   [1, 2],
   [8, 17],
   [7, 9],
   [11, 12],
   [18, 20],
   [13, 15],
   [16, 19],
   [23, 30],
   [24, 29],
   [28, 31],
   [27, 33],
   [40, 48],
   [35, 37],
   [38, 39],
   [45, 46],
   [44, 57],
   [47, 50],
   [51, 64],
   [53, 56],
   [55, 61],
   [59, 60],
   [66, 68],
   [71, 80],
   [67, 72],
   [73, 76],
   [75, 82],
   [78, 79],
   [81, 84],
   [87, 93],
   [90, 95],
   [88, 91],
   [96, 101],
   [105, 108],
   [113, 115],
   [120, 124],
   [127, 129],
   [134, 138],
   [140, 147],
   [151, 154],
   [166, 169]] : List (List ℕ)).getD i []
def centers : List ℕ := [0, 3, 4, 5, 6, 10, 14, 21, 22, 25, 26, 32, 34, 36, 41, 42, 43, 49, 52, 54, 58, 62, 63, 65, 69, 70, 74, 77, 83, 85, 86, 92, 98, 110, 116, 126, 130, 139, 149, 163]
def number : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0xa5) (.tip 0x87)) (.fork (.tip 0x1b) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x82) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x71) (.tip 0x7e)) (.fork (.tip 0x79) (.tip 0x0))) (.fork (.fork (.tip 0x7d) (.tip 0x0)) (.fork (.tip 0x7) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x84) (.tip 0x97)) (.fork (.tip 0xa6) (.tip 0x0))) (.fork (.fork (.tip 0xac) (.tip 0x0)) (.fork (.tip 0x95) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x7f) (.tip 0x0)) (.fork (.tip 0xa3) (.tip 0x0))) (.fork (.fork (.tip 0x92) (.tip 0x0)) (.fork (.tip 0x6d) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x1) (.tip 0xa1)) (.fork (.tip 0x93) (.tip 0x0))) (.fork (.fork (.tip 0x83) (.tip 0x0)) (.fork (.tip 0xad) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x86) (.tip 0x0)) (.fork (.tip 0x98) (.tip 0x0))) (.fork (.fork (.tip 0x7d) (.tip 0x0)) (.fork (.tip 0x9a) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x94) (.tip 0xab)) (.fork (.tip 0x7a) (.tip 0x0))) (.fork (.fork (.tip 0x6f) (.tip 0x0)) (.fork (.tip 0xa2) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x8f) (.tip 0x0)) (.fork (.tip 0x89) (.tip 0x0))) (.fork (.fork (.tip 0x8d) (.tip 0x0)) (.fork (.tip 0x9d) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0xa9) (.tip 0x75)) (.fork (.tip 0x7b) (.tip 0x0))) (.fork (.fork (.tip 0xae) (.tip 0x0)) (.fork (.tip 0xad) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x73) (.tip 0x0)) (.fork (.tip 0x72) (.tip 0x0))) (.fork (.fork (.tip 0x9c) (.tip 0x0)) (.fork (.tip 0x74) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xb) (.tip 0xa8)) (.fork (.tip 0x6e) (.tip 0x0))) (.fork (.fork (.tip 0xac) (.tip 0x0)) (.fork (.tip 0x6d) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x8f) (.tip 0x0)) (.fork (.tip 0x81) (.tip 0x0))) (.fork (.fork (.tip 0x76) (.tip 0x0)) (.fork (.tip 0x7) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x7c) (.tip 0xa1)) (.fork (.tip 0x8d) (.tip 0x0))) (.fork (.fork (.tip 0x85) (.tip 0x0)) (.fork (.tip 0x88) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xa) (.tip 0x0)) (.fork (.tip 0x96) (.tip 0x0))) (.fork (.fork (.tip 0x99) (.tip 0x0)) (.fork (.tip 0xa2) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x9b) (.tip 0xaa)) (.fork (.tip 0x77) (.tip 0x0))) (.fork (.fork (.tip 0x6c) (.tip 0x0)) (.fork (.tip 0x70) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xa0) (.tip 0x0)) (.fork (.tip 0xa7) (.tip 0x0))) (.fork (.fork (.tip 0x91) (.tip 0x0)) (.fork (.tip 0x90) (.tip 0x0))))))))
def nested : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0xa5) (.tip 0x87)) (.fork (.tip 0xae) (.tip 0x0))) (.fork (.fork (.tip 0x6c) (.tip 0x0)) (.fork (.tip 0x82) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x71) (.tip 0x7e)) (.fork (.tip 0x79) (.tip 0x0))) (.fork (.fork (.tip 0x7d) (.tip 0x0)) (.fork (.tip 0x7b) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x84) (.tip 0x97)) (.fork (.tip 0xa6) (.tip 0x0))) (.fork (.fork (.tip 0xac) (.tip 0x0)) (.fork (.tip 0x95) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x7f) (.tip 0x0)) (.fork (.tip 0xa3) (.tip 0x0))) (.fork (.fork (.tip 0x92) (.tip 0x0)) (.fork (.tip 0x6d) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x1) (.tip 0xa1)) (.fork (.tip 0x93) (.tip 0x0))) (.fork (.fork (.tip 0x83) (.tip 0x0)) (.fork (.tip 0xad) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x86) (.tip 0x0)) (.fork (.tip 0x98) (.tip 0x0))) (.fork (.fork (.tip 0x7d) (.tip 0x0)) (.fork (.tip 0x9a) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x94) (.tip 0xab)) (.fork (.tip 0x7a) (.tip 0x0))) (.fork (.fork (.tip 0x6f) (.tip 0x0)) (.fork (.tip 0xa2) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x8f) (.tip 0x0)) (.fork (.tip 0x89) (.tip 0x0))) (.fork (.fork (.tip 0x8d) (.tip 0x0)) (.fork (.tip 0x9d) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0xa9) (.tip 0x75)) (.fork (.tip 0x7b) (.tip 0x0))) (.fork (.fork (.tip 0xae) (.tip 0x0)) (.fork (.tip 0xad) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x73) (.tip 0x0)) (.fork (.tip 0x72) (.tip 0x0))) (.fork (.fork (.tip 0x9c) (.tip 0x0)) (.fork (.tip 0x74) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x84) (.tip 0xa8)) (.fork (.tip 0x6e) (.tip 0x0))) (.fork (.fork (.tip 0xac) (.tip 0x0)) (.fork (.tip 0x6d) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x8f) (.tip 0x0)) (.fork (.tip 0x81) (.tip 0x0))) (.fork (.fork (.tip 0x76) (.tip 0x0)) (.fork (.tip 0x7b) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x7c) (.tip 0xa1)) (.fork (.tip 0x8d) (.tip 0x0))) (.fork (.fork (.tip 0x85) (.tip 0x0)) (.fork (.tip 0x88) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x83) (.tip 0x0)) (.fork (.tip 0x96) (.tip 0x0))) (.fork (.fork (.tip 0x99) (.tip 0x0)) (.fork (.tip 0xa2) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x9b) (.tip 0xaa)) (.fork (.tip 0x77) (.tip 0x0))) (.fork (.fork (.tip 0x6c) (.tip 0x0)) (.fork (.tip 0x70) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xa0) (.tip 0x0)) (.fork (.tip 0xa7) (.tip 0x0))) (.fork (.fork (.tip 0x91) (.tip 0x0)) (.fork (.tip 0x90) (.tip 0x0))))))))
def third : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0xa5) (.tip 0x87)) (.fork (.tip 0x1b) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x82) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x71) (.tip 0x7e)) (.fork (.tip 0x79) (.tip 0x0))) (.fork (.fork (.tip 0x7d) (.tip 0x0)) (.fork (.tip 0x7c) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x84) (.tip 0x97)) (.fork (.tip 0xa6) (.tip 0x0))) (.fork (.fork (.tip 0xac) (.tip 0x0)) (.fork (.tip 0x95) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x7f) (.tip 0x0)) (.fork (.tip 0xa3) (.tip 0x0))) (.fork (.fork (.tip 0x92) (.tip 0x0)) (.fork (.tip 0x6d) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x1) (.tip 0xa1)) (.fork (.tip 0x93) (.tip 0x0))) (.fork (.fork (.tip 0x83) (.tip 0x0)) (.fork (.tip 0xad) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x86) (.tip 0x0)) (.fork (.tip 0x98) (.tip 0x0))) (.fork (.fork (.tip 0x7d) (.tip 0x0)) (.fork (.tip 0x9a) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x94) (.tip 0xab)) (.fork (.tip 0x7a) (.tip 0x0))) (.fork (.fork (.tip 0x6f) (.tip 0x0)) (.fork (.tip 0xa2) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x8f) (.tip 0x0)) (.fork (.tip 0x89) (.tip 0x0))) (.fork (.fork (.tip 0x8d) (.tip 0x0)) (.fork (.tip 0x9d) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0xa9) (.tip 0x75)) (.fork (.tip 0x7b) (.tip 0x0))) (.fork (.fork (.tip 0xae) (.tip 0x0)) (.fork (.tip 0xad) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x73) (.tip 0x0)) (.fork (.tip 0x72) (.tip 0x0))) (.fork (.fork (.tip 0x9c) (.tip 0x0)) (.fork (.tip 0x74) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xb) (.tip 0xa8)) (.fork (.tip 0x6e) (.tip 0x0))) (.fork (.fork (.tip 0xac) (.tip 0x0)) (.fork (.tip 0x6d) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x8f) (.tip 0x0)) (.fork (.tip 0x81) (.tip 0x0))) (.fork (.fork (.tip 0x76) (.tip 0x0)) (.fork (.tip 0x7c) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x7c) (.tip 0xa1)) (.fork (.tip 0x8d) (.tip 0x0))) (.fork (.fork (.tip 0x85) (.tip 0x0)) (.fork (.tip 0x88) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xa) (.tip 0x0)) (.fork (.tip 0x96) (.tip 0x0))) (.fork (.fork (.tip 0x99) (.tip 0x0)) (.fork (.tip 0xa2) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x9b) (.tip 0xaa)) (.fork (.tip 0x77) (.tip 0x0))) (.fork (.fork (.tip 0x6c) (.tip 0x0)) (.fork (.tip 0x70) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xa0) (.tip 0x0)) (.fork (.tip 0xa7) (.tip 0x0))) (.fork (.fork (.tip 0x91) (.tip 0x0)) (.fork (.tip 0x90) (.tip 0x0))))))))
def readChoice (a y : ℕ) := if y = source.get a then target.get a else otherTarget.get a

structure Law (σ : ℕ → ℕ) : Prop where
  fixed : ∀ y ∈ centers, σ y = baseline.get y
  image : ∀ a, a < 971 → chosen σ a →
    ∀ y ∈ piece (xindex.get a), σ y = readChoice a y

def fixed (i : ℕ) := centers.filter fun y => (incident y).testBit i
def part (i x : ℕ) := (piece x).filter fun y => (incident y).testBit i
def deck (r i : ℕ) := fixed i ++ (scope r).flatMap (part i)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem arranged : ∀ r ∈ range 73,
    (scope r).Nodup ∧ (∀ x ∈ scope r, x < 91) ∧
    ∀ i ∈ [number.get r,nested.get r,third.get r],
      (deck r i).Nodup ∧ (deck r i).toFinset = (RQTenLite.cells i).toFinset := by decide +kernel

def dose (t : ℕ) : Bool := decide (RQTenLite.weight t ≤ 73) || decide (RQTenLite.weight (t ^^^ ker) ≤ 73)


def rotor : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x80)) (.fork (.tip 0x40) (.tip 0x0))) (.fork (.fork (.tip 0x20) (.tip 0xa0)) (.fork (.tip 0x60) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x10) (.tip 0x90)) (.fork (.tip 0x50) (.tip 0x0))) (.fork (.fork (.tip 0x30) (.tip 0x0)) (.fork (.tip 0x70) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x8) (.tip 0x88)) (.fork (.tip 0x48) (.tip 0x0))) (.fork (.fork (.tip 0x28) (.tip 0xa8)) (.fork (.tip 0x68) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x18) (.tip 0x98)) (.fork (.tip 0x58) (.tip 0x0))) (.fork (.fork (.tip 0x38) (.tip 0x0)) (.fork (.tip 0x78) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x4) (.tip 0x84)) (.fork (.tip 0x44) (.tip 0x0))) (.fork (.fork (.tip 0x24) (.tip 0xa4)) (.fork (.tip 0x64) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x14) (.tip 0x94)) (.fork (.tip 0x54) (.tip 0x0))) (.fork (.fork (.tip 0x34) (.tip 0x0)) (.fork (.tip 0x74) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xc) (.tip 0x8c)) (.fork (.tip 0x4c) (.tip 0x0))) (.fork (.fork (.tip 0x2c) (.tip 0x0)) (.fork (.tip 0x6c) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1c) (.tip 0x23)) (.fork (.tip 0x5c) (.tip 0x0))) (.fork (.fork (.tip 0x3c) (.tip 0x0)) (.fork (.tip 0x7c) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x2) (.tip 0x82)) (.fork (.tip 0x42) (.tip 0x0))) (.fork (.fork (.tip 0x22) (.tip 0xa2)) (.fork (.tip 0x62) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x12) (.tip 0x92)) (.fork (.tip 0x52) (.tip 0x0))) (.fork (.fork (.tip 0x25) (.tip 0x0)) (.fork (.tip 0x72) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xa) (.tip 0x8a)) (.fork (.tip 0x4a) (.tip 0x0))) (.fork (.fork (.tip 0x2a) (.tip 0xaa)) (.fork (.tip 0x6a) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1a) (.tip 0x9a)) (.fork (.tip 0x5a) (.tip 0x0))) (.fork (.fork (.tip 0x3a) (.tip 0x0)) (.fork (.tip 0x9d) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x6) (.tip 0x86)) (.fork (.tip 0x46) (.tip 0x0))) (.fork (.fork (.tip 0x26) (.tip 0xa6)) (.fork (.tip 0x66) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x16) (.tip 0x96)) (.fork (.tip 0x56) (.tip 0x0))) (.fork (.fork (.tip 0x36) (.tip 0x0)) (.fork (.tip 0x76) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xe) (.tip 0x8e)) (.fork (.tip 0x4e) (.tip 0x0))) (.fork (.fork (.tip 0x2e) (.tip 0x0)) (.fork (.tip 0x6e) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1e) (.tip 0x9e)) (.fork (.tip 0x5e) (.tip 0x0))) (.fork (.fork (.tip 0x3e) (.tip 0x0)) (.fork (.tip 0x7e) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x1) (.tip 0x81)) (.fork (.tip 0x41) (.tip 0x0))) (.fork (.fork (.tip 0x21) (.tip 0xa1)) (.fork (.tip 0x61) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x11) (.tip 0x91)) (.fork (.tip 0x51) (.tip 0x0))) (.fork (.fork (.tip 0x31) (.tip 0x0)) (.fork (.tip 0x71) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x9) (.tip 0x89)) (.fork (.tip 0x49) (.tip 0x0))) (.fork (.fork (.tip 0x29) (.tip 0xa9)) (.fork (.tip 0x69) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x19) (.tip 0x99)) (.fork (.tip 0x59) (.tip 0x0))) (.fork (.fork (.tip 0x39) (.tip 0x0)) (.fork (.tip 0x79) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5) (.tip 0x85)) (.fork (.tip 0x45) (.tip 0x0))) (.fork (.fork (.tip 0x32) (.tip 0xa5)) (.fork (.tip 0x65) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x15) (.tip 0x95)) (.fork (.tip 0x55) (.tip 0x0))) (.fork (.fork (.tip 0x35) (.tip 0x0)) (.fork (.tip 0x75) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xd) (.tip 0x8d)) (.fork (.tip 0x4d) (.tip 0x0))) (.fork (.fork (.tip 0x2d) (.tip 0x0)) (.fork (.tip 0x6d) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1d) (.tip 0x7a)) (.fork (.tip 0x5d) (.tip 0x0))) (.fork (.fork (.tip 0x3d) (.tip 0x0)) (.fork (.tip 0x7d) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x3) (.tip 0x83)) (.fork (.tip 0x43) (.tip 0x0))) (.fork (.fork (.tip 0x9c) (.tip 0xa3)) (.fork (.tip 0x63) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x13) (.tip 0x93)) (.fork (.tip 0x53) (.tip 0x0))) (.fork (.fork (.tip 0x33) (.tip 0x0)) (.fork (.tip 0x73) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xb) (.tip 0x8b)) (.fork (.tip 0x4b) (.tip 0x0))) (.fork (.fork (.tip 0x2b) (.tip 0x0)) (.fork (.tip 0x6b) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1b) (.tip 0x9b)) (.fork (.tip 0x5b) (.tip 0x0))) (.fork (.fork (.tip 0x3b) (.tip 0x0)) (.fork (.tip 0x7b) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x7) (.tip 0x87)) (.fork (.tip 0x47) (.tip 0x0))) (.fork (.fork (.tip 0x27) (.tip 0xa7)) (.fork (.tip 0x67) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x17) (.tip 0x97)) (.fork (.tip 0x57) (.tip 0x0))) (.fork (.fork (.tip 0x37) (.tip 0x0)) (.fork (.tip 0x77) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xf) (.tip 0x8f)) (.fork (.tip 0x4f) (.tip 0x0))) (.fork (.fork (.tip 0x2f) (.tip 0x0)) (.fork (.tip 0x6f) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1f) (.tip 0x9f)) (.fork (.tip 0x5f) (.tip 0x0))) (.fork (.fork (.tip 0x3f) (.tip 0x0)) (.fork (.tip 0x7f) (.tip 0x0)))))))))
def rotate (s : Bool) (v : ℕ) : ℕ :=
  if s && decide (v < 171) then rotor.get v else v

structure Ticket where
  atom : ℕ
  col : ℕ
  prim : ℕ
  aux : ℕ
  last : ℕ

def showCard (s : Bool) (i j k x a : ℕ) : Ticket :=
  ⟨a,yindex.get a,RQTenLite.valTag (rotate s ∘ readChoice a) (part i x),
    RQTenLite.valTag (rotate s ∘ readChoice a) (part j x),
    RQTenLite.valTag (rotate s ∘ readChoice a) (part k x)⟩

def issue (s : Bool) (i j k : ℕ) (xs : List ℕ) : List (List Ticket) :=
  xs.map fun x => (xlist x).map (showCard s i j k x)

def lost (i : ℕ) (xs : List ℕ) (v : ℕ) :=
  (xs.flatMap (part i)).isEmpty && !dose v

def trial (i j k : ℕ) :
    List ℕ → List (List Ticket) → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], [], t, u, v, mask, _ =>
      mask != 0 || !dose t || (i != j && !dose u) || (i != k && !dose v)
  | x::xs, lots :: rem, t, u, v, mask, seen =>
      (i == 7 && ((xs.length == 7 && lost k (x::xs) v) ||
                    (xs.length == 4 && lost j (x::xs) u))) ||
      lots.all fun a =>
        let c := 1 <<< a.col
        seen &&& c != 0 || trial i j k xs rem (t ^^^ a.prim) (u ^^^ a.aux) (v ^^^ a.last)
          (mask &&& atoms.get a.atom) (seen ||| c)
  | _, _, _, _, _, _, _ => false

def exam (s : Bool) (r : ℕ) : Bool :=
  let i := number.get r
  let j := nested.get r
  let k := third.get r
  let h := rotate s ∘ baseline.get
  trial i j k (scope r) (issue s i j k (scope r)) (RQTenLite.valTag h (fixed i))
    (RQTenLite.valTag h (fixed j)) (RQTenLite.valTag h (fixed k)) (rows.get r) 0

end RQTenData
end
end
