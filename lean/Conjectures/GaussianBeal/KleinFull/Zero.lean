import Conjectures.GaussianBeal.KleinFull.ZeroCheck

namespace GKlein.Cub.AtZero

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece0at0 : slice 0 0 19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece0at19 : slice 0 19 21 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece0at40 : slice 0 40 25 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece0at65 : slice 0 65 117 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block0 : scan 0 1 = true := single (merge (merge piece0at0 piece0at19) (merge piece0at40 piece0at65))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block1 : scan 1 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece2at0 : slice 2 0 27 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece2at27 : slice 2 27 155 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block2 : scan 2 1 = true := single (merge piece2at0 piece2at27)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block3 : scan 3 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block5 : scan 5 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block6 : scan 6 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block9 : scan 9 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece10at0 : slice 10 0 27 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece10at27 : slice 10 27 155 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block10 : scan 10 1 = true := single (merge piece10at0 piece10at27)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block11 : scan 11 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block13 : scan 13 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block17 : scan 17 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block21 : scan 21 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece25at0 : slice 25 0 28 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece25at28 : slice 25 28 154 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block25 : scan 25 1 = true := single (merge piece25at0 piece25at28)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block26 : scan 26 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block27 : scan 27 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block29 : scan 29 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block33 : scan 33 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block37 : scan 37 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block45 : scan 45 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece50at0 : slice 50 0 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece50at11 : slice 50 11 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece50at23 : slice 50 23 159 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block50 : scan 50 1 = true := single (merge piece50at0 (merge piece50at11 piece50at23))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block51 : scan 51 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block52 : scan 52 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block53 : scan 53 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block55 : scan 55 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block57 : scan 57 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block60 : scan 60 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block61 : scan 61 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block65 : scan 65 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block71 : scan 71 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block77 : scan 77 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block87 : scan 87 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block100 : scan 100 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block102 : scan 102 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block110 : scan 110 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block121 : scan 121 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece125at0 : slice 125 0 14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece125at14 : slice 125 14 14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece125at28 : slice 125 28 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece125at43 : slice 125 43 139 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block125 : scan 125 1 = true := single (merge (merge piece125at0 piece125at14) (merge piece125at28 piece125at43))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece126at0 : slice 126 0 182 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block126 : scan 126 1 = true := single piece126at0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece127at0 : slice 127 0 20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece127at20 : slice 127 20 162 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block127 : scan 127 1 = true := single (merge piece127at0 piece127at20)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block128 : scan 128 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block129 : scan 129 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece130at0 : slice 130 0 182 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block130 : scan 130 1 = true := single piece130at0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block131 : scan 131 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block134 : scan 134 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece135at0 : slice 135 0 20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece135at20 : slice 135 20 162 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block135 : scan 135 1 = true := single (merge piece135at0 piece135at20)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block136 : scan 136 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block137 : scan 137 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block139 : scan 139 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block143 : scan 143 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block147 : scan 147 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece150at0 : slice 150 0 22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece150at22 : slice 150 22 160 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block150 : scan 150 1 = true := single (merge piece150at0 piece150at22)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block151 : scan 151 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block152 : scan 152 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block154 : scan 154 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block157 : scan 157 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block160 : scan 160 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block162 : scan 162 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block170 : scan 170 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece175at0 : slice 175 0 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece175at9 : slice 175 9 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece175at18 : slice 175 18 164 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block175 : scan 175 1 = true := single (merge piece175at0 (merge piece175at9 piece175at18))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block176 : scan 176 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece177at0 : slice 177 0 182 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block177 : scan 177 1 = true := single piece177at0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block178 : scan 178 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block180 : scan 180 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block182 : scan 182 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece185at0 : slice 185 0 182 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block185 : scan 185 1 = true := single piece185at0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block186 : scan 186 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block189 : scan 189 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block195 : scan 195 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block200 : scan 200 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block205 : scan 205 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block217 : scan 217 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block225 : scan 225 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block227 : scan 227 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block234 : scan 234 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block245 : scan 245 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece250at0 : slice 250 0 20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece250at20 : slice 250 20 22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece250at42 : slice 250 42 23 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece250at65 : slice 250 65 29 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece250at94 : slice 250 94 88 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block250 : scan 250 1 = true := single (merge (merge piece250at0 piece250at20) (merge piece250at42 (merge piece250at65 piece250at94)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece251at0 : slice 251 0 63 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece251at63 : slice 251 63 119 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block251 : scan 251 1 = true := single (merge piece251at0 piece251at63)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece252at0 : slice 252 0 31 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece252at31 : slice 252 31 151 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block252 : scan 252 1 = true := single (merge piece252at0 piece252at31)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block253 : scan 253 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block254 : scan 254 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece255at0 : slice 255 0 63 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece255at63 : slice 255 63 119 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block255 : scan 255 1 = true := single (merge piece255at0 piece255at63)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block256 : scan 256 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block258 : scan 258 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece260at0 : slice 260 0 31 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece260at31 : slice 260 31 151 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block260 : scan 260 1 = true := single (merge piece260at0 piece260at31)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block261 : scan 261 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block262 : scan 262 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block264 : scan 264 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block267 : scan 267 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block270 : scan 270 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block272 : scan 272 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece275at0 : slice 275 0 32 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece275at32 : slice 275 32 150 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block275 : scan 275 1 = true := single (merge piece275at0 piece275at32)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block276 : scan 276 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block277 : scan 277 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block279 : scan 279 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block281 : scan 281 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block285 : scan 285 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block287 : scan 287 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block293 : scan 293 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece300at0 : slice 300 0 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece300at11 : slice 300 11 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece300at24 : slice 300 24 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece300at39 : slice 300 39 143 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block300 : scan 300 1 = true := single (merge (merge piece300at0 piece300at11) (merge piece300at24 piece300at39))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block301 : scan 301 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece302at0 : slice 302 0 20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece302at20 : slice 302 20 162 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block302 : scan 302 1 = true := single (merge piece302at0 piece302at20)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block303 : scan 303 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block305 : scan 305 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block306 : scan 306 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece310at0 : slice 310 0 20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece310at20 : slice 310 20 162 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block310 : scan 310 1 = true := single (merge piece310at0 piece310at20)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block311 : scan 311 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block314 : scan 314 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block320 : scan 320 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block325 : scan 325 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block328 : scan 328 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block337 : scan 337 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block350 : scan 350 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block351 : scan 351 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block355 : scan 355 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block361 : scan 361 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block373 : scan 373 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece375at0 : slice 375 0 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece375at16 : slice 375 16 17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece375at33 : slice 375 33 17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece375at50 : slice 375 50 19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece375at69 : slice 375 69 28 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece375at97 : slice 375 97 85 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block375 : scan 375 1 = true := single (merge (merge piece375at0 (merge piece375at16 piece375at33)) (merge piece375at50 (merge piece375at69 piece375at97)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece376at0 : slice 376 0 43 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece376at43 : slice 376 43 139 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block376 : scan 376 1 = true := single (merge piece376at0 piece376at43)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece377at0 : slice 377 0 24 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece377at24 : slice 377 24 158 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block377 : scan 377 1 = true := single (merge piece377at0 piece377at24)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block378 : scan 378 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block379 : scan 379 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece380at0 : slice 380 0 43 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece380at43 : slice 380 43 139 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block380 : scan 380 1 = true := single (merge piece380at0 piece380at43)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block381 : scan 381 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block383 : scan 383 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece385at0 : slice 385 0 24 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece385at24 : slice 385 24 158 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block385 : scan 385 1 = true := single (merge piece385at0 piece385at24)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block386 : scan 386 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block387 : scan 387 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block389 : scan 389 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block391 : scan 391 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block395 : scan 395 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block397 : scan 397 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece400at0 : slice 400 0 22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece400at22 : slice 400 22 26 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece400at48 : slice 400 48 134 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block400 : scan 400 1 = true := single (merge piece400at0 (merge piece400at22 piece400at48))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block401 : scan 401 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block402 : scan 402 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block403 : scan 403 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block405 : scan 405 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block407 : scan 407 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block410 : scan 410 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block411 : scan 411 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block415 : scan 415 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block421 : scan 421 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece425at0 : slice 425 0 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece425at10 : slice 425 10 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece425at19 : slice 425 19 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece425at31 : slice 425 31 151 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block425 : scan 425 1 = true := single (merge (merge piece425at0 piece425at10) (merge piece425at19 piece425at31))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece426at0 : slice 426 0 182 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block426 : scan 426 1 = true := single piece426at0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece427at0 : slice 427 0 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece427at13 : slice 427 13 169 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block427 : scan 427 1 = true := single (merge piece427at0 piece427at13)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block428 : scan 428 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece430at0 : slice 430 0 182 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block430 : scan 430 1 = true := single piece430at0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block431 : scan 431 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece435at0 : slice 435 0 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece435at13 : slice 435 13 169 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block435 : scan 435 1 = true := single (merge piece435at0 piece435at13)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block436 : scan 436 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block438 : scan 438 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block442 : scan 442 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block446 : scan 446 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block450 : scan 450 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block452 : scan 452 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block460 : scan 460 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block471 : scan 471 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block475 : scan 475 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block476 : scan 476 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block480 : scan 480 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block486 : scan 486 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block497 : scan 497 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece500at0 : slice 500 0 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece500at13 : slice 500 13 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece500at26 : slice 500 26 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece500at39 : slice 500 39 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece500at54 : slice 500 54 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece500at70 : slice 500 70 112 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block500 : scan 500 1 = true := single (merge (merge piece500at0 (merge piece500at13 piece500at26)) (merge piece500at39 (merge piece500at54 piece500at70)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece501at0 : slice 501 0 32 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece501at32 : slice 501 32 150 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block501 : scan 501 1 = true := single (merge piece501at0 piece501at32)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece502at0 : slice 502 0 17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece502at17 : slice 502 17 20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece502at37 : slice 502 37 145 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block502 : scan 502 1 = true := single (merge piece502at0 (merge piece502at17 piece502at37))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block503 : scan 503 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block504 : scan 504 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece505at0 : slice 505 0 32 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece505at32 : slice 505 32 150 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block505 : scan 505 1 = true := single (merge piece505at0 piece505at32)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block506 : scan 506 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block507 : scan 507 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block509 : scan 509 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece510at0 : slice 510 0 17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece510at17 : slice 510 17 20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece510at37 : slice 510 37 145 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block510 : scan 510 1 = true := single (merge piece510at0 (merge piece510at17 piece510at37))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block511 : scan 511 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block512 : scan 512 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block513 : scan 513 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block515 : scan 515 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block517 : scan 517 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block520 : scan 520 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block521 : scan 521 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece525at0 : slice 525 0 19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece525at19 : slice 525 19 18 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece525at37 : slice 525 37 145 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block525 : scan 525 1 = true := single (merge piece525at0 (merge piece525at19 piece525at37))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block526 : scan 526 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece527at0 : slice 527 0 182 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block527 : scan 527 1 = true := single piece527at0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block528 : scan 528 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block530 : scan 530 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block532 : scan 532 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece535at0 : slice 535 0 182 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block535 : scan 535 1 = true := single piece535at0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block536 : scan 536 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block539 : scan 539 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block545 : scan 545 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece550at0 : slice 550 0 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece550at7 : slice 550 7 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece550at14 : slice 550 14 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece550at22 : slice 550 22 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece550at34 : slice 550 34 148 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block550 : scan 550 1 = true := single (merge (merge piece550at0 piece550at7) (merge piece550at14 (merge piece550at22 piece550at34)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece551at0 : slice 551 0 23 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece551at23 : slice 551 23 159 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block551 : scan 551 1 = true := single (merge piece551at0 piece551at23)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece552at0 : slice 552 0 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece552at10 : slice 552 10 172 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block552 : scan 552 1 = true := single (merge piece552at0 piece552at10)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block553 : scan 553 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece555at0 : slice 555 0 23 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece555at23 : slice 555 23 159 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block555 : scan 555 1 = true := single (merge piece555at0 piece555at23)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block556 : scan 556 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block559 : scan 559 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece560at0 : slice 560 0 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece560at10 : slice 560 10 172 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block560 : scan 560 1 = true := single (merge piece560at0 piece560at10)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block561 : scan 561 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block563 : scan 563 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block567 : scan 567 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block571 : scan 571 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block575 : scan 575 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block577 : scan 577 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block584 : scan 584 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block595 : scan 595 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem piece600at0 : slice 600 0 182 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block600 : scan 600 1 = true := single piece600at0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block601 : scan 601 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block604 : scan 604 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block610 : scan 610 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem block615 : scan 615 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem verified : scan 0 625 = true :=
  (join (join (join (join (join (join (join block0 (join block1 block2)) (join block3 (join block5 block6))) (join (join block9 (join block10 block11)) (join (join block13 block17) (join block21 block25)))) (join (join (join block26 (join block27 block29)) (join block33 (join block37 block45))) (join (join block50 (join block51 block52)) (join (join block53 block55) (join block57 block60))))) (join (join (join (join block61 (join block65 block71)) (join block77 (join block87 block100))) (join (join block102 (join block110 block121)) (join (join block125 block126) (join block127 block128)))) (join (join (join block129 (join block130 block131)) (join block134 (join block135 block136))) (join (join block137 (join block139 block143)) (join (join block147 block150) (join block151 block152)))))) (join (join (join (join (join block154 (join block157 block160)) (join block162 (join block170 block175))) (join (join block176 (join block177 block178)) (join (join block180 block182) (join block185 block186)))) (join (join (join block189 (join block195 block200)) (join block205 (join block217 block225))) (join (join block227 (join block234 block245)) (join (join block250 block251) (join block252 block253))))) (join (join (join (join block254 (join block255 block256)) (join block258 (join block260 block261))) (join (join block262 (join block264 block267)) (join (join block270 block272) (join block275 block276)))) (join (join (join block277 (join block279 block281)) (join block285 (join block287 block293))) (join (join block300 (join block301 block302)) (join (join block303 block305) (join block306 block310))))))) (join (join (join (join (join (join block311 (join block314 block320)) (join block325 (join block328 block337))) (join (join block350 (join block351 block355)) (join (join block361 block373) (join block375 block376)))) (join (join (join block377 (join block378 block379)) (join block380 (join block381 block383))) (join (join block385 (join block386 block387)) (join (join block389 block391) (join block395 block397))))) (join (join (join (join block400 (join block401 block402)) (join block403 (join block405 block407))) (join (join block410 (join block411 block415)) (join (join block421 block425) (join block426 block427)))) (join (join (join block428 (join block430 block431)) (join block435 (join block436 block438))) (join (join block442 (join block446 block450)) (join (join block452 block460) (join block471 block475)))))) (join (join (join (join (join block476 (join block480 block486)) (join block497 (join block500 block501))) (join (join block502 (join block503 block504)) (join (join block505 block506) (join block507 block509)))) (join (join (join block510 (join block511 block512)) (join block513 (join block515 block517))) (join (join block520 (join block521 block525)) (join (join block526 block527) (join block528 block530))))) (join (join (join (join block532 (join block535 block536)) (join block539 (join block545 block550))) (join (join block551 (join block552 block553)) (join (join block555 block556) (join block559 block560)))) (join (join (join block561 (join block563 block567)) (join block571 (join block575 block577))) (join (join block584 (join block595 block600)) (join (join block601 block604) (join block610 block615))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cover {c x : G} {f : Form} {p q : G} (b : Bound c x)
    (hr : 0 ≤ c.re) (hi : 0 ≤ c.im) (hit : Hit c x f p q) (hz : f.a = 0) :
    covered c x = true := by
  obtain ⟨t,ht,r,s,h⟩ := classify b hit hz
  exact sound b hr hi h (checked verified ht)

end GKlein.Cub.AtZero
