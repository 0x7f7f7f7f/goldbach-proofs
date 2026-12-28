import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll0
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll1
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll10
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll11
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll12
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll13
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll14
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll15
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll16
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll17
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll18
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll19
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll2
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll20
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll21
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll22
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll3
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll4
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll5
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll6
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll7
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll8
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Roll9

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def route := (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link leg0 leg1) (Tape.Folder.link leg2 (Tape.Folder.link leg3 leg4))) (Tape.Folder.link (Tape.Folder.link leg5 (Tape.Folder.link leg6 leg7)) (Tape.Folder.link leg8 (Tape.Folder.link leg9 leg10)))) (Tape.Folder.link (Tape.Folder.link (Tape.Folder.link leg11 (Tape.Folder.link leg12 leg13)) (Tape.Folder.link leg14 (Tape.Folder.link leg15 leg16))) (Tape.Folder.link (Tape.Folder.link leg17 (Tape.Folder.link leg18 leg19)) (Tape.Folder.link leg20 (Tape.Folder.link leg21 leg22)))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def whole := (TotalsOf.link (TotalsOf.link (TotalsOf.link (TotalsOf.link net0 net1) (TotalsOf.link net2 (TotalsOf.link net3 net4))) (TotalsOf.link (TotalsOf.link net5 (TotalsOf.link net6 net7)) (TotalsOf.link net8 (TotalsOf.link net9 net10)))) (TotalsOf.link (TotalsOf.link (TotalsOf.link net11 (TotalsOf.link net12 net13)) (TotalsOf.link net14 (TotalsOf.link net15 net16))) (TotalsOf.link (TotalsOf.link net17 (TotalsOf.link net18 net19)) (TotalsOf.link net20 (TotalsOf.link net21 net22)))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def manifest : TotalsOf route.logs := whole

noncomputable def aggregate := manifest.value.pack

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
noncomputable def journal : {n : Nat // aggregate = n} := by
  have h : aggregate = aggregate := rfl
  conv_rhs at h => whnf
  exact ⟨_,h⟩

noncomputable def certificate := manifest.cache journal.2 (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
theorem safe : certificate.value.total < cellBase := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
theorem recovered : axis.readback certificate.value.aux 0 Axis.count = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
theorem numbered : Tape.count marks route.lengths = 1008296 := by decide +kernel

noncomputable def dataWord := certificate.value.normal

noncomputable def meter1 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter2 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter3 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter4 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter5 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter6 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter7 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter8 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter9 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter10 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter11 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter12 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter13 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter14 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter15 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter16 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter17 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter18 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter19 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter20 : Meter := ⟨0x0,0x0,true⟩

noncomputable def meter21 : Meter := ⟨0x370665150000e45cd0486a6500000141b64f0fd40000000037511fd50000e640c7366e18000001446420a430,0x3653f06e0000ddb633e3d0090000013875f1a13f00000000369b36950000df8134473c670000013b010eccc6,true⟩

noncomputable def meter22 : Meter := ⟨0xa1365daa000474cbce0fb57800000610ba29b08300000000a1cd6196000477c88e554ed100000614e273db25,0xa03f2c8a00046c1e8a08a61b000006055712c16000000000a0c5bc4100046e93ec4d877b00000608cdbdb1ab,true⟩

noncomputable def meter23 : Meter := ⟨0x1242900c000085d2748e29ff800000b0b051f0d5e0000000124ecc61100085fe5b447732e00000b0ed9bf9a2d,0x122fda8fc000853aff1b9150200000aff501fb9330000000123c47cdc0008568d8cab98a300000b034b5b54e8,true⟩

noncomputable def meter24 : Meter := ⟨0x1cb16b40a000c135b442b8c4200000f7facfbed0f00000001cc00367f000c15a807d21ed800000f82f7d6b6f4,0x1c9e68b97000c0a923addac0900000f757307f8d000000001cad3a843000c0cd405ab8b1f00000f78b113d34b,true⟩

noncomputable def meter25 : Meter := ⟨0x25279f064000f5b718b140e8d0000133457f568b100000002539a28ec000f5d8d4f8ebf8a000013376a12541b,0x2515cde09000f53626d2ae1040000132b86610ef9000000025270d3af000f5539ca5c55a60000132e4da076ef,true⟩

noncomputable def meter26 : Meter := ⟨0x300081b6a00125352c9da79900000165a48bb6762000000030143b67d00125526fe345df40000165d0c9f5288,0x2ff23bb7600124d3c033137f6000016540756e50a000000030056a7bf00124edcdce0078c000016569679e73b,true⟩

noncomputable def meter27 : Meter := ⟨0x3afde4091001529cfa058b73b0000192d1bab6fbe00000003b12b063d00152b695cded3220000192fa2bcf21c,0x3aebf1c7a001522a20d068c710000192631b81f5500000003b0062da900152428a75e701f00001928a65dd0fd,true⟩

noncomputable def meter28 : Meter := ⟨0x44163ab450017eac2f829b1e300001bbe0d2879740000000442c007b30017ec205b2d0ce200001bc05aa4a41a,0x4404020780017e3b0058017ce00001bb7ac14018600000004419f17180017e50c038a1da800001bb9f84b6782,true⟩

noncomputable def meter29 : Meter := ⟨0x4c8cc0338001aa5592656bf8200001e1f3e63ae5200000004ca34d0a3001aa662ca9ed55900001e2144c842c4,0x4c7b5efca001a9ef65d581bde00001e19dc33138d00000004c90d0941001a9fa3b11c2fff00001e1b94c2b13d,true⟩

noncomputable def meter30 : Meter := ⟨0x578d5c28f001d6db9d97bbe69000020635e064b0b000000057a542285001d6ef3dc844a7f000020658cc0b53a,0x57778ab3f001d663bf4fd0c870000205d78d2c7d40000000578fdea53001d67753f860c180000205fa6fa02d6,true⟩

noncomputable def meter31 : Meter := ⟨0x6508c5a4700204ba96ef5483b00002290caabfcbe0000000652375fd900204ce43efa313800002292f8d6ebcb,0x645e2736d00204484bb1cae3d0000228b8da3f30f00000006478320750020458d6976949e0000228d970f62bf,true⟩

noncomputable def meter32 : Meter := ⟨0x712c3cb08002333ed801b7d4c0000249f7903653800000007149aa5fe00233501e29e32af000024a18b9b5dd0,0x7114d318c00232c75f4fe73040000249a60e6962700000007130b807e00232cfea719f0a20000249c1431c429,true⟩

noncomputable def meter33 : Meter := ⟨0x7c9809a9f0025f6e5f71c7b12000026708a5eb5dc00000007cb7be7890025f7ce654846b60000267280a113ab,0x7c396b97c0025ef70e3bec9ec0000266bd0df72ab00000007c587e5800025f024bf2315c60000266da5d4b519,true⟩

noncomputable def meter34 : Meter := ⟨0x89d06a2060028c304a8e76d5c000028258371fef3000000089f294fd80028c3b55e46abfb00002827572c885c,0x89b75e7e10028bc2f4ccb1969000028218020d0d4000000089d851a610028bc790a89fe8a00002823175ed8f7,true⟩

noncomputable def meter35 : Meter := ⟨0x952e7eb81002b38452d6cc4bf00002989d5d22c0300000009554aaf91002b391b4e552bb90000298bbc3e241d,0x952062db2002b349e2fc3b49500002987d9e7bfe40000000954525e62002b35580cf1812c00002989b0fc0d82,true⟩

noncomputable def meter36 : Meter := ⟨0xa3c4b30be002d8d370fb2fb2b00002ac1af0150660000000a3eb06535002d8d51fd1fb8ba00002ac332008020,0xa3b33eaeb002d89438e19129c00002abfb3bec9cd0000000a3daca2d2002d89ae409290e100002ac15ebdcc5d,true⟩

noncomputable def meter37 : Meter := ⟨0xb734becb6002fe7a4928c2d7500002be38b0eac770000000b75933e10002fe737d5a45fab00002be4cd622034,0xb7197ce74002fe19cb2e622ae00002be0c1c3e1ab0000000b73f0b213002fe16927ef6ee000002be21e86bf53,true⟩

noncomputable def meter38 : Meter := ⟨0xcb0f1b667003221483766eba300002ce00be415c30000000cb35495a0003220ba14e9208300002ce14012120f,0xcaf53262100321c3b914a901300002cdde70792b70000000cb1bededa00321bc27edd991d00002cdf24256a9f,true⟩

noncomputable def meter39 : Meter := ⟨0xddeabe57100342eb40a7fa43100002db5d86bf89b0000000de141680b00342e23bf54c6d700002db70aa14f12,0xddd2568ef00342a3d1521315900002db41b7e9a420000000ddf9d166000342953793b758400002db52aedf89e,true⟩

noncomputable def meter40 : Meter := ⟨0xf21554e2900360c1df7e4d64700002e67b1fb61de0000000f23c2487000360a8f1530f42b00002e6885701290,0xf1839f8b20036075a30f03ff500002e65ffca35f30000000f1ac510a1003606103852c2ba00002e66ebc54210,true⟩

noncomputable def meter41 : Meter := ⟨0x1089b055350037e8fabc72d80a00002f09d8c00b1b000000108c4673b70037e79addc6fedb00002f0abe2b0958,0x1082ecd2970037e41aa643396300002f08439a0f120000001085932e500037e2cb856c5ce500002f092e7372f7,true⟩

noncomputable def meter42 : Meter := ⟨0x1247f5eb280039c280f1ebc53700002f9c6b431e02000000124ae5d5080039c161faf96a6300002f9d6368083d,0x123be3878c0039bdaf60294fed00002f9aff2b5009000000123ea86a140039bc48d7a3213900002f9be23193c8,true⟩

noncomputable def meter43 : Meter := ⟨0x14431dd969003b8aa5c7536bf40000301cc331c3030000001445b8a707003b885f6a8429250000301d68f21784,0x144119f477003b86483bf4c4ee0000301b983847210000001443b3f506003b83f5429345490000301c3a9699f6,true⟩

noncomputable def meter44 : Meter := ⟨0x163a3cb0ec003d4faf9aad5a180000308fe9782324000000163d186584003d4d3eb5650b4100003090870d297b,0x16332cbde4003d4b2200e451120000308ecfc0c8e1000000163634b197003d4915fb0172d40000308f85b6156a,true⟩

noncomputable def meter45 : Meter := ⟨0x181d0037c6003f10e6ee73143a000030f6fbe0c4b5000000182061d4b4003f0e94224fdd27000030f7a106dbd7,0x181a86ca9d003f0c1f469abe9e000030f5f1a35ad7000000181de49552003f09e44e24d684000030f69bf9f231,true⟩

noncomputable def meter46 : Meter := ⟨0x1a8408d9f90040c760e47dba860000315170b760620000001a87958f1f0040c47bb298167a00003151f7541876,0x1a7c3940350040c31bd06e97af000031509b6f822b0000001a7fd5b4b60040c05057f4362b00003151271180c8,true⟩

noncomputable def meter47 : Meter := ⟨0x1cff90509e00426881654fb33f0000319e69ca76650000001d037dbb1b00426508289a6eb70000319ed5ee912b,0x1cf8f47ffc00426457c3e9dc270000319db0188b810000001cfcdfe308004260ede8e05e730000319e1eebbf8e,true⟩

noncomputable def meter48 : Meter := ⟨0x1fc1332f560043ecb31250891a000031de425952d40000001fc5e209f00043e93583149b95000031deae5c2839,0x1fb67278380043e85ed782ac85000031dd96a319af0000001fbb3f0dba0043e5070180088b000031de087e26c7,true⟩

noncomputable def meter49 : Meter := ⟨0x22596ef681004568a445dda71a00003215b0dc6395000000225eb298e800456492fe8434390000321607db4d68,0x2243f0c26300456463b346f5a6000032151b9b1c2d0000002249776a84004560aae796a537000032157ebc75d9,true⟩

noncomputable def meter50 : Meter := ⟨0x256f875eed0046d8cea2b78f09000032451c6165ea0000002575b1b9a60046d484eaa91fb0000032456c8893c3,0x256cd1ba200046d5b7489c96bd00003244bcdc9fb80000002572b1ab540046d134f33d7cee00003245062eb62f,true⟩

noncomputable def meter51 : Meter := ⟨0x28c9c176ba0048325130d91c700000326c292051d200000028d095c8ac00482dadf2b852f40000326c6f710ab0,0x28c687b55f00482f33a2e91f190000326bd4dc145300000028cd28bbc000482a5d5d9bbc9e0000326c15c7c694,true⟩

noncomputable def meter52 : Meter := ⟨0x2d41b06d3200497ec52cd7e3fa0000328cf373c4830000002d4948ffc9004979c121e5e1fc0000328d30939d95,0x2d3daa31a500497b2a3a42c3050000328c9e9dd37d0000002d4559abd50049763dec71209c0000328cdded4e55,true⟩

noncomputable def meter53 : Meter := ⟨0x31a055857c004abc8940becee7000032a822e15f3600000031a9ab1010004ab73556f9eceb000032a8594a573e,0x31943676b6004ab9f308617ba9000032a7ee48d498000000319d0a25d1004ab439cd4a046c000032a81ca65801,true⟩

noncomputable def meter54 : Meter := ⟨0x3719201813004be5f51589b616000032be0b3f21ca00000037235d73a0004bdfcee8a311ae000032be3279c4d6,0x36d0a7e9db004be34ba06069e8000032bddcd4e1cf00000036db4e2e54004bdd6a397e9149000032be08bf3d9b,true⟩

noncomputable def meter55 : Meter := ⟨0x3d0c15ca2f004cf4b596ad0162000032cf198d0d410000003d181d6feb004cee40a795ec94000032cf3c4e40ff,0x3d022a4d6b004cf21121e46814000032cef25c9bb80000003d0e6ab6bb004cebb6599f1267000032cf16a15539,true⟩

noncomputable def meter56 : Meter := ⟨0x438be572cc004df636f8562509000032dcd1cf952e000000439aa7acd5004defa60d0aa11b000032dcf31f173c,0x437984234d004df3f20a93109e000032dcb572588f0000004389021c0f004dedad10daa5c9000032dcda7751ac,true⟩

noncomputable def meter57 : Meter := ⟨0x4ad556d46d004ee1120b299093000032e7549c18580000004ae5e08e6e004ed9ba3f967f53000032e76d152178,0x4acaded0b3004edeb5cf518da6000032e73c0136f10000004adafa8a69004ed75ea51fb699000032e754813905,true⟩

noncomputable def meter58 : Meter := ⟨0x539963f201004fb31b22076ecd000032ef1ef1f6d500000053acf3fcff004fab47ca0e3702000032ef3337bc63,0x538d3204f5004fb0c06941094e000032ef0ab5ea1000000053a0d37d06004fa8fb5fc55179000032ef1f768528,true⟩

noncomputable def meter59 : Meter := ⟨0x5e32f77172005071e8c0ccec2f000032f4e9efde2a0000005e4a12935e005069bccc3cf8d4000032f4fbc00f74,0x5e1626dc1e0050705b4c8969de000032f4df150f860000005e2d64098b005068418f787551000032f4f164fec4,true⟩

noncomputable def meter60 : Meter := ⟨0x6d123bfd1e005124183eac386b000032f94a7144bc0000006d2be4022800511b88aaea2604000032f959a598b2,0x6ce550fd74005122f01e82f189000032f943f6df190000006cfd41d7dc00511a027865369d000032f9511c1d5f,true⟩

noncomputable def meter61 : Meter := ⟨0x82a42abe730051c3a7a60e38c6000032fc6a8aa18300000082b920f0a80051b9b9266e1597000032fc72d285d5,0x82637e80180051c226ac1a5f98000032fc63e9b006000000827988da180051b853ab10f4ff000032fc6caa7eb8,true⟩

noncomputable def meter62 : Meter := ⟨0xa0b259f1c8005248df5282aba6000032fe71aff039000000a0c92bef9600523e419f28c5ae000032fe77793132,0xa0547c9c22005247a74c2947c8000032fe6d8b744e000000a06c0ab96400523d213d50ed9e000032fe73a5233c,true⟩

noncomputable def meter63 : Meter := ⟨0xcfcc1021040052b8c3d577af33000032ffbe199956000000cfe1971ff20052ad8d8ba733e2000032ffc226ef71,0xcf3b4c8e0f0052b79a27353aa4000032ffbb209ea8000000cf52a59d230052ac7bc91f7a3a000032ffbf6b2052,true⟩

noncomputable def meter64 : Meter := ⟨0x124d7392fc9005316ba33818405000033008d54ec3500000124d7392fc9005309728c7a22b0000033008d54ec35,0x123c6912d3e005314ac72d33d76000033008980e3f800000123d7d7ba12005308afdb354002000033008be9c42e,true⟩

end
end ReciprocalSeed.Bridge.InitialData
