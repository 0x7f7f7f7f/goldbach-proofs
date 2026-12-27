import Conjectures.GaussianBeal.FiveFivePrime.TwinTable
namespace Twin

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row33 : Row := ⟨11,0,1,0,59⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections33 : List Gate := [
⟨2,1,0x2,0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩,
⟨5,2,0x2,0x2108421084210842108421084210842⟩,
⟨5,3,0x2,0x2108421084210842108421084210842⟩,
⟨13,5,0x72a,0xce867433a19d0ce867433a19d0ce867433a⟩,
⟨13,8,0x72a,0xce867433a19d0ce867433a19d0ce867433a⟩,
⟨17,4,0x1c492,0xb14558a2ac515628ab14558a2ac515628a⟩,
⟨17,13,0x1c492,0xb14558a2ac515628ab14558a2ac515628a⟩,
⟨29,12,0x89039ce,0x11b48b448da45a246d22d1236916891b48b448da45a2⟩,
⟨29,17,0x89039ce,0x11b48b448da45a246d22d1236916891b48b448da45a2⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof33 : Complete row33 := complete (gs:=projections33) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row34 : Row := ⟨11,0,1,1,59⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections34 : List Gate := [
⟨5,2,0x2,0x2108421084210842108421084210842⟩,
⟨5,3,0x2,0x2108421084210842108421084210842⟩,
⟨13,5,0xa1e,0x1b28d946ca3651b28d946ca3651b28d946ca⟩,
⟨13,8,0xa1e,0x1b28d946ca3651b28d946ca3651b28d946ca⟩,
⟨17,4,0x12a70,0xd8386c1c360e1b070d8386c1c360e1b070⟩,
⟨17,13,0x12a70,0xd8386c1c360e1b070d8386c1c360e1b070⟩,
⟨29,12,0x19cd440a,0x2e18170d70c0b86b8605c35c302e1ae18170d70c0b86⟩,
⟨29,17,0x19cd440a,0x2e18170d70c0b86b8605c35c302e1ae18170d70c0b86⟩,
⟨37,6,0xa9811ae16,0x70e08386e387041c371c3820e1b8e1c1070dc70e08386e⟩,
⟨37,31,0xa9811ae16,0x70e08386e387041c371c3820e1b8e1c1070dc70e08386e⟩,
⟨41,9,0x167016a0c0b,0x92240d27c1c9120693e0e4890349f0724481a4f83⟩,
⟨53,23,0xce8512949143a,0x71b26591c900938d932c8e48049c6c9964724024e364cb2392012⟩,
⟨53,30,0xce8512949143a,0x71b26591c900938d932c8e48049c6c9964724024e364cb2392012⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof34 : Complete row34 := complete (gs:=projections34) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row35 : Row := ⟨11,0,1,2,59⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections35 : List Gate := [
⟨2,1,0x2,0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩,
⟨5,2,0x1,0x1084210842108421084210842108421⟩,
⟨5,3,0x2,0x2108421084210842108421084210842⟩,
⟨13,5,0x12ca,0x683b41da0ed07683b41da0ed07683b41da0e⟩,
⟨13,8,0xa1e,0x1b28d946ca3651b28d946ca3651b28d946ca⟩,
⟨17,4,0x1248e,0xa28d5146a8a35451aa28d5146a8a35451a⟩,
⟨17,13,0x3952,0x1c1b0e0d8706c38361c1b0e0d8706c3836⟩,
⟨29,12,0x61d122e,0x34e0aac1a705560d382ab069c155834e0aac1a70556⟩,
⟨29,17,0xd39e090,0xf7940507bca0283de50141ef280a0f7940507bca028⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof35 : Complete row35 := complete (gs:=projections35) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row36 : Row := ⟨11,0,2,0,59⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections36 : List Gate := [
⟨5,2,0x2,0x2108421084210842108421084210842⟩,
⟨5,3,0x2,0x2108421084210842108421084210842⟩,
⟨13,5,0x12ca,0x683b41da0ed07683b41da0ed07683b41da0e⟩,
⟨13,8,0x12ca,0x683b41da0ed07683b41da0ed07683b41da0e⟩,
⟨17,4,0x1248e,0xa28d5146a8a35451aa28d5146a8a35451a⟩,
⟨17,13,0x1248e,0xa28d5146a8a35451aa28d5146a8a35451a⟩,
⟨29,12,0x72245e2,0xce3b024671d812338ec0919c76048ce3b024671d812⟩,
⟨29,17,0x72245e2,0xce3b024671d812338ec0919c76048ce3b024671d812⟩,
⟨37,6,0x71b859430,0xa66533888533299c4429994ce2214cca67110a66533888⟩,
⟨53,23,0x4c512d6804766,0x1ce1ca26488e10e70e513244708738728992238439c3944c911c2⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof36 : Complete row36 := complete (gs:=projections36) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row37 : Row := ⟨11,0,2,1,59⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections37 : List Gate := [
⟨2,1,0x2,0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩,
⟨5,2,0x2,0x2108421084210842108421084210842⟩,
⟨5,3,0x1,0x1084210842108421084210842108421⟩,
⟨13,5,0xa1e,0x1b28d946ca3651b28d946ca3651b28d946ca⟩,
⟨13,8,0x12ca,0x683b41da0ed07683b41da0ed07683b41da0e⟩,
⟨17,4,0x3952,0x1c1b0e0d8706c38361c1b0e0d8706c3836⟩,
⟨17,13,0x1248e,0xa28d5146a8a35451aa28d5146a8a35451a⟩,
⟨29,12,0xd39e090,0xf7940507bca0283de50141ef280a0f7940507bca028⟩,
⟨29,17,0x61d122e,0x34e0aac1a705560d382ab069c155834e0aac1a70556⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof37 : Complete row37 := complete (gs:=projections37) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row38 : Row := ⟨11,1,1,0,55⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections38 : List Gate := [
⟨2,1,0x2,0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩,
⟨5,2,0x2,0x842108421084210842108421084210⟩,
⟨13,5,0x12ca,0x33859c2ce1670b3859c2ce1670b3859c2⟩,
⟨13,8,0xa1e,0x2e61730b985cc2e61730b985cc2e61730⟩,
⟨17,4,0x1248e,0x5a682d34169a0b4d05a682d34169a0b4d0⟩,
⟨17,13,0x1c492,0x652332919948cca46652332919948cca46⟩,
⟨29,12,0x72245e2,0x34c586a1a62c350d3161a8698b0d434c586a⟩,
⟨29,17,0x13968914,0x1b31bc00d98de006cc6f0036637801b31bc⟩,
⟨37,6,0xcee0454d0,0xe0e47642270723b21138391d9089c1c8ec844⟩,
⟨41,9,0xad4049c67,0xa1349c8285d09a4e4142e84d2720a17426939050b⟩,
⟨53,23,0x858051799f8a0,0xe74dc0232045973a6e0119022cb9d37008c81165ce9b8046408b2⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof38 : Complete row38 := complete (gs:=projections38) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row39 : Row := ⟨11,2,1,0,55⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections39 : List Gate := [
⟨2,1,0x2,0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩,
⟨5,3,0x2,0x842108421084210842108421084210⟩,
⟨13,5,0xa1e,0x2e61730b985cc2e61730b985cc2e61730⟩,
⟨13,8,0x12ca,0x33859c2ce1670b3859c2ce1670b3859c2⟩,
⟨17,4,0x1c492,0x652332919948cca46652332919948cca46⟩,
⟨17,13,0x1248e,0x5a682d34169a0b4d05a682d34169a0b4d0⟩,
⟨29,12,0x13968914,0x1b31bc00d98de006cc6f0036637801b31bc⟩,
⟨29,17,0x72245e2,0x34c586a1a62c350d3161a8698b0d434c586a⟩,
⟨37,6,0x71b859430,0xd0ad0a8a9685685454b42b42a2a5a15a15152⟩,
⟨37,31,0xcee0454d0,0xe0e47642270723b21138391d9089c1c8ec844⟩,
⟨41,9,0xad4049c67,0x1b1121d2d08d8890e96846c44874b42362243a5a1⟩,
⟨53,23,0x4c512d6804766,0x5055538544366282aa9c2a21b3141554e1510d98a0aaa70a886cc⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof39 : Complete row39 := complete (gs:=projections39) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row40 : Row := ⟨13,0,1,0,32⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections40 : List Gate := [
⟨2,1,0x2,0xaaaaaaaaaaaaaaaaa⟩,
⟨5,2,0x2,0x42108421084210842⟩,
⟨5,3,0x2,0x42108421084210842⟩,
⟨13,5,0x72a,0xe5472a3951ca8e5472a⟩,
⟨13,8,0x72a,0xe5472a3951ca8e5472a⟩,
⟨17,4,0x1c492,0x118568c2b4615a30ad1856⟩,
⟨17,13,0x1c492,0x118568c2b4615a30ad1856⟩,
⟨53,23,0x11d18e8a212d22,0x4b75c0cc0ebb4a5bae066075da52dd703303aed2⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof40 : Complete row40 := complete (gs:=projections40) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row41 : Row := ⟨13,0,1,1,32⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections41 : List Gate := [
⟨5,2,0x2,0x42108421084210842⟩,
⟨5,3,0x2,0x42108421084210842⟩,
⟨13,5,0x12ca,0x25952ca9654b2a5952ca⟩,
⟨13,8,0x12ca,0x25952ca9654b2a5952ca⟩,
⟨17,4,0x3952,0x269a134d09a684d34269a⟩,
⟨17,13,0x3952,0x269a134d09a684d34269a⟩,
⟨29,12,0xd39e090,0x568c7062b4638315a31c18ad18e0c⟩,
⟨29,17,0xd39e090,0x568c7062b4638315a31c18ad18e0c⟩,
⟨41,9,0x3407179981,0x2ab0164b3055580b25982aac0592cc1⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof41 : Complete row41 := complete (gs:=projections41) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row42 : Row := ⟨13,0,1,2,32⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections42 : List Gate := [
⟨2,1,0x2,0xaaaaaaaaaaaaaaaaa⟩,
⟨5,2,0x1,0x21084210842108421⟩,
⟨5,3,0x2,0x42108421084210842⟩,
⟨13,5,0xa1e,0x143ca1e50f287943ca1e⟩,
⟨13,8,0x12ca,0x25952ca9654b2a5952ca⟩,
⟨17,4,0x1248e,0x1a862d4316a18b50c5a862⟩,
⟨17,13,0x12a70,0x16590b2c859642cb216590⟩,
⟨29,12,0x2e39e80,0x7991c483cc8e241e647120f323890⟩,
⟨29,17,0x61d122e,0xcbae50065d728032eb9401975ca⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof42 : Complete row42 := complete (gs:=projections42) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row43 : Row := ⟨13,0,2,0,32⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections43 : List Gate := [
⟨5,2,0x2,0x42108421084210842⟩,
⟨5,3,0x2,0x42108421084210842⟩,
⟨13,5,0xa1e,0x143ca1e50f287943ca1e⟩,
⟨13,8,0xa1e,0x143ca1e50f287943ca1e⟩,
⟨17,4,0x1248e,0x1a862d4316a18b50c5a862⟩,
⟨17,13,0x1248e,0x1a862d4316a18b50c5a862⟩,
⟨29,12,0x13968914,0xcf3a0c0679d06033ce83019e74180⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof43 : Complete row43 := complete (gs:=projections43) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row44 : Row := ⟨13,0,2,1,32⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections44 : List Gate := [
⟨2,1,0x2,0xaaaaaaaaaaaaaaaaa⟩,
⟨5,2,0x2,0x42108421084210842⟩,
⟨5,3,0x1,0x21084210842108421⟩,
⟨13,5,0x12ca,0x25952ca9654b2a5952ca⟩,
⟨13,8,0xa1e,0x143ca1e50f287943ca1e⟩,
⟨17,4,0x12a70,0x16590b2c859642cb216590⟩,
⟨17,13,0x1248e,0x1a862d4316a18b50c5a862⟩,
⟨29,12,0x61d122e,0xcbae50065d728032eb9401975ca⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof44 : Complete row44 := complete (gs:=projections44) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row45 : Row := ⟨13,1,1,0,30⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections45 : List Gate := [
⟨2,1,0x2,0xaaaaaaaaaaaaaaaa⟩,
⟨5,2,0x2,0x210842108421084210⟩,
⟨13,5,0x72a,0x9d84ec27613b09d84ec⟩,
⟨13,8,0x72a,0x29a54d2a69534a9a54d2⟩,
⟨17,4,0x1c492,0x36381b1c0d8e06c703638⟩,
⟨17,13,0x1c492,0x434e21a710d38869c434e⟩,
⟨29,12,0x19cd440a,0x2a0fa0b1507d058a83e82c541f416⟩,
⟨29,17,0xd39e090,0x64b5115325a88a992d4454c96a22a⟩,
⟨37,6,0x3b4824a9a,0x673421e11339a10f0899cd087844⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof45 : Complete row45 := complete (gs:=projections45) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row46 : Row := ⟨13,2,1,0,30⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections46 : List Gate := [
⟨2,1,0x2,0xaaaaaaaaaaaaaaaa⟩,
⟨5,3,0x2,0x210842108421084210⟩,
⟨13,5,0x72a,0x29a54d2a69534a9a54d2⟩,
⟨13,8,0x72a,0x9d84ec27613b09d84ec⟩,
⟨17,4,0x1c492,0x434e21a710d38869c434e⟩,
⟨17,13,0x1c492,0x36381b1c0d8e06c703638⟩,
⟨29,12,0xd39e090,0x64b5115325a88a992d4454c96a22a⟩,
⟨29,17,0x19cd440a,0x2a0fa0b1507d058a83e82c541f416⟩,
⟨37,6,0x16e161450a,0x320ce729819067394c0c8339ca6⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof46 : Complete row46 := complete (gs:=projections46) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row47 : Row := ⟨17,0,1,0,14⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections47 : List Gate := [
⟨2,1,0x2,0xaaaaaaaa⟩,
⟨5,2,0x2,0x84210842⟩,
⟨5,3,0x2,0x84210842⟩,
⟨13,5,0x72a,0x19d0ce867433a⟩,
⟨13,8,0x72a,0x19d0ce867433a⟩,
⟨17,4,0x1c492,0x7124b8925c492⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof47 : Complete row47 := complete (gs:=projections47) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row48 : Row := ⟨17,0,1,1,14⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections48 : List Gate := [
⟨5,2,0x2,0x84210842⟩,
⟨5,3,0x2,0x84210842⟩,
⟨13,5,0xa1e,0x3651b28d946ca⟩,
⟨13,8,0xa1e,0x3651b28d946ca⟩,
⟨17,4,0x3952,0xe54872a43952⟩,
⟨29,12,0x2e39e80,0x526ea482937524⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof48 : Complete row48 := complete (gs:=projections48) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row49 : Row := ⟨19,0,1,0,11⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections49 : List Gate := [
⟨2,1,0x2,0x2aaaaaa⟩,
⟨5,2,0x2,0x4210842⟩,
⟨5,3,0x2,0x4210842⟩,
⟨13,5,0x72a,0x1ca8e5472a⟩,
⟨13,8,0x72a,0x1ca8e5472a⟩,
⟨29,12,0x89039ce,0x1ed64204f6b2102⟩,
⟨29,17,0x89039ce,0x1ed64204f6b2102⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof49 : Complete row49 := complete (gs:=projections49) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row50 : Row := ⟨19,0,1,1,11⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections50 : List Gate := [
⟨5,2,0x2,0x4210842⟩,
⟨5,3,0x2,0x4210842⟩,
⟨13,5,0x12ca,0x4b2a5952ca⟩,
⟨13,8,0x12ca,0x4b2a5952ca⟩,
⟨17,4,0x12a70,0x6e0c37061b830⟩,
⟨17,13,0x12a70,0x6e0c37061b830⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof50 : Complete row50 := complete (gs:=projections50) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row51 : Row := ⟨23,0,1,0,7⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections51 : List Gate := [
⟨2,1,0x2,0x2aaaa⟩,
⟨5,2,0x2,0x10842⟩,
⟨5,3,0x2,0x10842⟩,
⟨13,5,0x72a,0xce867433a⟩,
⟨13,8,0x72a,0xce867433a⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof51 : Complete row51 := complete (gs:=projections51) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row52 : Row := ⟨23,0,1,1,7⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections52 : List Gate := [
⟨5,2,0x2,0x10842⟩,
⟨5,3,0x2,0x10842⟩,
⟨13,5,0xa1e,0x1b28d946ca⟩,
⟨13,8,0xa1e,0x1b28d946ca⟩,
⟨17,4,0x12a70,0x2c839641c⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof52 : Complete row52 := complete (gs:=projections52) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row53 : Row := ⟨29,0,1,0,5⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections53 : List Gate := [
⟨2,1,0x2,0x2aaa⟩,
⟨5,2,0x2,0x10842⟩,
⟨5,3,0x2,0x10842⟩,
⟨13,5,0x72a,0x67433a⟩,
⟨13,8,0x72a,0x67433a⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof53 : Complete row53 := complete (gs:=projections53) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row54 : Row := ⟨29,0,1,1,5⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections54 : List Gate := [
⟨5,2,0x2,0x10842⟩,
⟨5,3,0x2,0x10842⟩,
⟨13,5,0xa1e,0xd946ca⟩,
⟨13,8,0xa1e,0xd946ca⟩,
⟨41,9,0x4418dd6605,0x58142ac59a2c0a1562cd⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof54 : Complete row54 := complete (gs:=projections54) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row55 : Row := ⟨31,0,1,0,5⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections55 : List Gate := [
⟨2,1,0x2,0x2aaa⟩,
⟨5,2,0x2,0x10842⟩,
⟨5,3,0x2,0x10842⟩,
⟨17,4,0x1c492,0x272453922⟩,
⟨17,13,0x1c492,0x272453922⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof55 : Complete row55 := complete (gs:=projections55) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row56 : Row := ⟨31,0,1,1,5⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections56 : List Gate := [
⟨5,2,0x2,0x10842⟩,
⟨5,3,0x2,0x10842⟩,
⟨13,5,0x12ca,0x25952ca⟩,
⟨17,4,0x12a70,0x2c139609c⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof56 : Complete row56 := complete (gs:=projections56) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row57 : Row := ⟨37,0,1,0,4⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections57 : List Gate := [
⟨2,1,0x2,0xaaa⟩,
⟨5,2,0x2,0x842⟩,
⟨5,3,0x2,0x842⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof57 : Complete row57 := complete (gs:=projections57) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row58 : Row := ⟨41,0,1,0,3⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections58 : List Gate := [
⟨2,1,0x2,0x2aa⟩,
⟨5,2,0x2,0x842⟩,
⟨5,3,0x2,0x842⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof58 : Complete row58 := complete (gs:=projections58) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row59 : Row := ⟨43,0,1,0,3⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections59 : List Gate := [
⟨2,1,0x2,0x2aa⟩,
⟨5,2,0x2,0x842⟩,
⟨5,3,0x2,0x842⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof59 : Complete row59 := complete (gs:=projections59) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row60 : Row := ⟨47,0,1,0,3⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections60 : List Gate := [
⟨2,1,0x2,0x2aa⟩,
⟨5,2,0x2,0x842⟩,
⟨5,3,0x2,0x842⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof60 : Complete row60 := complete (gs:=projections60) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row61 : Row := ⟨53,0,1,0,3⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections61 : List Gate := [
⟨2,1,0x2,0x2aa⟩,
⟨5,2,0x2,0x842⟩,
⟨5,3,0x2,0x842⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof61 : Complete row61 := complete (gs:=projections61) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row62 : Row := ⟨59,0,1,0,3⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections62 : List Gate := [
⟨2,1,0x2,0x2aa⟩,
⟨5,2,0x2,0x842⟩,
⟨5,3,0x2,0x842⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof62 : Complete row62 := complete (gs:=projections62) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row63 : Row := ⟨61,0,1,0,3⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections63 : List Gate := [
⟨2,1,0x2,0x2aa⟩,
⟨5,2,0x2,0x842⟩,
⟨5,3,0x2,0x842⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof63 : Complete row63 := complete (gs:=projections63) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row64 : Row := ⟨67,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections64 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof64 : Complete row64 := complete (gs:=projections64) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row65 : Row := ⟨71,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections65 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof65 : Complete row65 := complete (gs:=projections65) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row66 : Row := ⟨73,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections66 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof66 : Complete row66 := complete (gs:=projections66) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row67 : Row := ⟨79,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections67 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof67 : Complete row67 := complete (gs:=projections67) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row68 : Row := ⟨83,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections68 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof68 : Complete row68 := complete (gs:=projections68) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row69 : Row := ⟨89,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections69 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof69 : Complete row69 := complete (gs:=projections69) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row70 : Row := ⟨97,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections70 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof70 : Complete row70 := complete (gs:=projections70) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row71 : Row := ⟨101,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections71 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof71 : Complete row71 := complete (gs:=projections71) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row72 : Row := ⟨103,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections72 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof72 : Complete row72 := complete (gs:=projections72) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row73 : Row := ⟨107,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections73 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof73 : Complete row73 := complete (gs:=projections73) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row74 : Row := ⟨109,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections74 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof74 : Complete row74 := complete (gs:=projections74) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row75 : Row := ⟨113,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections75 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof75 : Complete row75 := complete (gs:=projections75) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row76 : Row := ⟨127,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections76 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof76 : Complete row76 := complete (gs:=projections76) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row77 : Row := ⟨131,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections77 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof77 : Complete row77 := complete (gs:=projections77) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row78 : Row := ⟨137,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections78 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof78 : Complete row78 := complete (gs:=projections78) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row79 : Row := ⟨139,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections79 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof79 : Complete row79 := complete (gs:=projections79) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row80 : Row := ⟨149,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections80 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof80 : Complete row80 := complete (gs:=projections80) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row81 : Row := ⟨151,0,1,0,2⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def projections81 : List Gate := [
⟨2,1,0x2,0xaa⟩,
⟨5,2,0x2,0x42⟩,
⟨5,3,0x2,0x42⟩]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem proof81 : Complete row81 := complete (gs:=projections81) (by decide +kernel)

end Twin
