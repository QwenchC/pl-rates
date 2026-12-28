import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z030 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x76cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffff25c8452b380000000000000000000000002d72956a79c800000000000000000000003983bd88002a17ffffffffffffffffffffad8f44d7760659780000000000000000003a6696394ae8223877ffffffffffffffffebd8d083208dbe43c377fffffffffffffff6dec8253933353eb0e4780000000000001584145f520602cba665b0b7ffffffffffec6ed46e671ae35f09cd64475800000000095ba94e808940a1c922cc013fd80000000353ceb154754d9ca34a3252476327fffff394080a47cffbf56af31a263de20a58000ba2db7ce44cfbea3f69430685ac647b7
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x126745326c559db960348dc380dc3cbd6
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffbdb42a4ba800000000000000000000000015f3743fe098000000000000000000000009b14301769027ffffffffffffffffffffea16e1de611fae180000000000000000001316a3bb097d4b30e7fffffffffffffffff697e5763e264193e5e7ffffffffffffffffe6151cf490290e109f2800000000000005f656f690e3c1e794082cd7fffffffffff7fd15d56a7118bf62e9f5a81800000000069ec00b671c1260dd6814a0a937ffffffff2d08bd245df797debc63c9721a67fffff7e01a89e489a0c46ccc5e8352f19a77fffffff7573532fb0675b786a71bc14bc13, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000017fffffffffffffffffffffffffffffffffcf7fffffffffffffffffffffffffffffff3a0480000000000000000000000000000153df3d7ffffffffffffffffffffffffffe7f73a42c800000000000000000000000008d84a98aed800000000000000000000001eeae5730271580000000000000000000029dc267cd01b0e0⟩,8,11,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe030 : confirms patch030 z030 indicator .neg=true := by decide +kernel
lemma cell030 : Plane.Sweep system tests (Passed indicator .neg system tests) patch030 patch030 :=
  cell small checked030 rfl rfl probe030
def z031 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x77cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffff38929a839800000000000000000000000023a9bb5ee55800000000000000000000003b410a92bab207ffffffffffffffffffffafd7766f41c1aed8000000000000000000378ad7797d5d096d17ffffffffffffffffeda088885681e17e4437fffffffffffffff657fe33bcfe7e5eefeaf8000000000000154bb277626c63c52a8b7127ffffffffffecd9dd30720e47726797456c7800000000090e3b0fb8d1c9c245aea35b0b68000000036f6d1cd8c5e827ee4e2738c4c1a7fffff39acb6ccd1335144fb3f04b26c56928000b9672e20573be29ad2880181337c5481
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x12498203bf301c5eb856a67c8eaead74e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffc27b5904d800000000000000000000000012fd34e1948800000000000000000000000a9a3dc7c98967ffffffffffffffffffffea6fb5a830aad728000000000000000000125c839a455f5cb2c7fffffffffffffffff72a12fce05224d33cf7ffffffffffffffffa4e1c4277abe687492c800000000000005f8e004684a7e2845559fd7fffffffffff81770e837e15bd31134fa2e8800000000067f53ecdb929a814d747d2125f7ffffffff42e15d0f70f235b420286b0bc9a7fffff7de8a74c767adafe3d9051a045118b80000003fc778987f6d2ddea4c218159b089, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000017fffffffffffffffffffffffffffffffffda7fffffffffffffffffffffffffffffff389f8000000000000000000000000000015038ae7ffffffffffffffffffffffffffe85796ca88000000000000000000000000087e1878ebe800000000000000000000001ee5d887fcba680000000000000000000029fb0f38d7d0ac5⟩,21,29,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe031 : confirms patch031 z031 indicator .neg=true := by decide +kernel
lemma cell031 : Plane.Sweep system tests (Passed indicator .neg system tests) patch031 patch031 :=
  cell small checked031 rfl rfl probe031
def z032 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x78cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffff4a58c5d9780000000000000000000000001abc42fe1b3800000000000000000000003c977806483b57ffffffffffffffffffffb22f02d08817220800000000000000000034c3ea940ccb99e607ffffffffffffffffef51b582e031e1124b37fffffffffffffff5dd5b029472cd5102961800000000000015104c96f1ca52566aacbcf7ffffffffffed43c460a760db7b37dede68e80000000008c276b5dc1ebe35ea188724d888000000038a25bd99b7cbe2af8c14d9af4427fffff3a1c52589a8ba899bdc6de32bfc3348000b8a1125da87d9063ad1c81b3c22fb3c1
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x122bf6ba616cc173007d00f4e8ad90940
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffc712307c18000000000000000000000000103d0173a18800000000000000000000000b636430279287ffffffffffffffffffffead27244bbd2717800000000000000000011a46d39e8262d10e7fffffffffffffffff7b70f328062258a12c7ffffffffffffffff67a44c75414aeddeca4800000000000005f98b51b9818b2bf14f1767fffffffffff832370310ba63967d6ec44a780000000006603d717f3f0d10d96e67ea4cf7ffffffff5827b610df9d14dabf8f50880707fffff7dd258f1a9a99a1d1f00e99de4fdef7ffffffb8762baefbf0d8cf5bcb0754ad27f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000017fffffffffffffffffffffffffffffffffe47fffffffffffffffffffffffffffffff37858000000000000000000000000000014c83f37ffffffffffffffffffffffffffe8b5f54148000000000000000000000000082701d011d800000000000000000000001ee22c8e91fea8000000000000000000002a19f34209218cd⟩,44,61,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe032 : confirms patch032 z032 indicator .neg=true := by decide +kernel
lemma cell032 : Plane.Sweep system tests (Passed indicator .neg system tests) patch032 patch032 :=
  cell small checked032 rfl rfl probe032
def z033 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x79cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffff5b1d058e28000000000000000000000000129e0605b03800000000000000000000003d903029d6ca87ffffffffffffffffffffb492138227175388000000000000000000321248303079d1e877fffffffffffffffff0ecfffb33b3c3830a17fffffffffffffff56e43101fab62ac42589800000000000014d229d1af485b398382c6c7ffffffffffedac7b9e628883b1798216c9e8000000000878579d6b5b273d9d65c5a2160800000003a3fd8a5f2dbd65bd4a03ee5bc3e7fffff3a8f36de1237d0f43a86122b2b11668000b7db67dd59e9bcece8f9d683773cbbba
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x120ea34980458c9ba046ea032420565a7
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffcb729a2a580000000000000000000000000db1abb6202800000000000000000000000c103c0b468397ffffffffffffffffffffeb3bfe1554ff6b0800000000000000000010f01a84bf38125d77fffffffffffffffff83e6836302775ba2637ffffffffffffffff2dff463926a2bafc65c800000000000005f9094fa0a65b061348f637fffffffffff84cd8ac555ecb3430b7a352380000000006418c6cd8795adbd0650e70ac37ffffffff6d32bbd1dda3ec0b33e8419d63b7fffff7dbeb2036ba1d196313a61ffa00ca87ffffffae35397ed1401a41910db54fa8ca3, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000017fffffffffffffffffffffffffffffffffee7fffffffffffffffffffffffffffffff36a380000000000000000000000000000148cb277ffffffffffffffffffffffffffe914294e5800000000000000000000000007d027d1255800000000000000000000001edc6d18966b08000000000000000000002a38d1d2b2d7faf⟩,51,71,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe033 : confirms patch033 z033 indicator .neg=true := by decide +kernel
lemma cell033 : Plane.Sweep system tests (Passed indicator .neg system tests) patch033 patch033 :=
  cell small checked033 rfl rfl probe033
def z034 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x7acc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffff6ae335d8d80000000000000000000000000b4303176a4800000000000000000000003e33d858d9dde7ffffffffffffffffffffb6fd2b17d750e4580000000000000000002f7647ff7c561d0017fffffffffffffffff27313b913fed8acb597fffffffffffffff50a1f827157300eb22d0800000000000014918da42c0b52abe351f487ffffffffffee13f5e35bf85a6921e7f5682800000000082fd8ec1f95c0916441f05040c800000003bcf96bb3071d481c55b8a000f947fffff3b05489168392d961bd61b47c8f2158000b71631da722ff0c8c6f3f826a7c97848
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x11f1879f1675646bac6dad12c68e09752
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffcfa1d85c780000000000000000000000000b57d1cad80800000000000000000000000ca10cba47f457ffffffffffffffffffffebadd2f8d5edb1f8000000000000000000103dffe3da8e09a4c7fffffffffffffffff8c0d3df8e8f8489be17fffffffffffffffef8267e735c2fe9d306c800000000000005f69daef45ef49499f3dd77fffffffffff868029dc21567ba2b471230c8000000000623310f91593e01fd41505519f7ffffffff818ddf35683f7e3ae06cc406d957fffff7dada5cedc00adf24167b45ffec4167fffffe5afb177e675bf262604a2507aeb9e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000017ffffffffffffffffffffffffffffffffff87fffffffffffffffffffffffffffffff360a8000000000000000000000000000014504727ffffffffffffffffffffffffffe96fa73318000000000000000000000000077d579c4ab800000000000000000000001ed961d1984368000000000000000000002a57aa93433d65d⟩,68,95,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe034 : confirms patch034 z034 indicator .neg=true := by decide +kernel
lemma cell034 : Plane.Sweep system tests (Passed indicator .neg system tests) patch034 patch034 :=
  cell small checked034 rfl rfl probe034
def z035 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x7bcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffff79b08f63a8000000000000000000000000049f6f90888800000000000000000000003e8a92fdc7c2a7ffffffffffffffffffffb96d200a38bae6e80000000000000000002cf023c812031e45b7fffffffffffffffff3e49ec82b85a3051677fffffffffffffff4b05e3a8bc09a2340a828000000000000144eb810068aaf17465b73e7ffffffffffee7a2771fbc6e3deacdc131a180000000007e8f5962feb4595e6e2eaed479800000003d51e3b44c2e00d9e57042bcef187fffff3b7e6c42f1b30d5ad990e069c5019b8000b65173747a69e33dac1be2e31d4518fb
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x11d4a3a4291ac717f13becd46c7a54342
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffd392842638000000000000000000000000092ee6818be800000000000000000000000d1cae4dba2f47ffffffffffffffffffffec20c0a148eb3aa80000000000000000000f929dc174871d7e07fffffffffffffffff93d0558b6efbb12dcb7fffffffffffffffec50f73497428fff1d97800000000000005f463a7b1dddaa0eabef4d7fffffffffff881f75a61874a57c9fd95b7c80000000006054e2354fe881f35492eccf6c7ffffffff965f1ba5598414bf5abe8d9cc6f7fffff7d9f2d106446bd04be1f0a7eb93c8380000002923b8d9a2595183ca6b284ddb657, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000018000000000000000000000000000000000007fffffffffffffffffffffffffffffff3586800000000000000000000000000001414b197ffffffffffffffffffffffffffe9cec4a28800000000000000000000000007252fea326800000000000000000000001ecd26514ba2b8000000000000000000002a767b75f00440b⟩,47,66,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe035 : confirms patch035 z035 indicator .neg=true := by decide +kernel
lemma cell035 : Plane.Sweep system tests (Passed indicator .neg system tests) patch035 patch035 :=
  cell small checked035 rfl rfl probe035
def z036 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x7ccc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffff878b6c2c27fffffffffffffffffffffffffea7c67652e800000000000000000000003e9c0240c72e07ffffffffffffffffffffbbdf17a6497252a80000000000000000002a7ffa40ce6ecb7e37fffffffffffffffff54250943fbdb16abc17fffffffffffffff46071e1117d7088fab6080000000000001409e5b8755d740a27deb337ffffffffffeedf05c43a2bf8a1d86070a8380000000007a3a86351d667cefc9147c00d3800000003ec70c35c8b4f9fff90d6284fcb67fffff3bfa875d44a75719502026a210b6298000b58d2fb0194ff25f7131d6acce2917c4
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x11b7f73d02ba609e957d510002e2b71d4
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffd75381dca8000000000000000000000000073274fa82e800000000000000000000000d7fd37fcb2f37ffffffffffffffffffffec9aac3e546a11980000000000000000000ee96d430d1f1a6667fffffffffffffffff9b4a4587e37da786767fffffffffffffffe9593d2c06ea28845ec8800000000000005f03590fdfff7dfee1e21a7fffffffffff89c92c0562fc1b2b9fc2d6e580000000005e7bd8047199fb2a0f5e9be87f7ffffffffaa666a4a5ee55fc001b04154c2c7fffff7d9338916008472960096ffc6ba28a8000000420de2b41684fbd2fa81188a49ee9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000018000000000000000000000000000000000097fffffffffffffffffffffffffffffff35498000000000000000000000000000013d83677ffffffffffffffffffffffffffea2a8c5c8800000000000000000000000006d1f5ab5df800000000000000000000001ec4c909197968000000000000000000002a954510061dcb7⟩,39,55,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe036 : confirms patch036 z036 indicator .neg=true := by decide +kernel
lemma cell036 : Plane.Sweep system tests (Passed indicator .neg system tests) patch036 patch036 :=
  cell small checked036 rfl rfl probe036
def z037 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x7dcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffff947b124eb7fffffffffffffffffffffffff950d4c107d800000000000000000000003e6f4b4bcceb37ffffffffffffffffffffbe50811ab28e25980000000000000000002825d1c06479306587fffffffffffffffff68cd91b91154ef4ecc7fffffffffffffff419d1ed09f5799313874800000000000013c34fff0c1925b828b1e867ffffffffffef42877b0f54abaaede09d1bc800000000075febf3762008445c9c7e38cca80000000402f5be5cdd1db6d5dbd2b2851ff7fffff3c797fe343007e41eb67331970e9ed8000b4c96977ac80d785fbf01c05687af8fb
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x119b82496c69341c0249ef00ac8dfe3c3
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffdadf0963b80000000000000000000000000560e3122bf800000000000000000000000dcec3341806e7ffffffffffffffffffffed17ad20f27f01c80000000000000000000e44af28c38ffea347fffffffffffffffffa27224aa3b9eaf16047fffffffffffffffe691ab4b999c8f6a147c800000000000005eb29cb716a0cb1bc34ffc7fffffffffff8b6f4f2434916517f7cad60480000000005ca8f0198f09fdf1cc9665a4427ffffffffbe37e8284a1be64f093cd4178b37fffff7d89be5d3219cdee32315532ad338b8000000dd16528db81ad4a4d76a4a52c1257, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000018000000000000000000000000000000000117fffffffffffffffffffffffffffffff353780000000000000000000000000000139bb197ffffffffffffffffffffffffffea862dc698000000000000000000000000067efb4c4aa800000000000000000000001eba511443fec8000000000000000000002ab4064f8bc50d6⟩,12,17,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe037 : confirms patch037 z037 indicator .neg=true := by decide +kernel
lemma cell037 : Plane.Sweep system tests (Passed indicator .neg system tests) patch037 patch037 :=
  cell small checked037 rfl rfl probe037
def z038 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x7ecc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffa0878461e7fffffffffffffffffffffffff48fc34a10d800000000000000000000003e0b1a08b69337ffffffffffffffffffffc0bf10a835b42aa800000000000000000025e19ac089cf7c0fb7fffffffffffffffff7c4e83603345b8791b7fffffffffffffff3dbfaa55012c09d0bd248000000000000137b2d209881a49547447887ffffffffffefa4a44e7359aba6e76cd3332800000000071dbac344aedd0678bb577931280000000418b1d6520305e8b7ed36bb33ae57fffff3cfb3c6e16afabc942af8ebbabd1c38000b406239bdfcccaf16a81d6cdcf6d91cf
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x117f44a4e5266234b8ba0d159ad812486
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffde3ada8c9800000000000000000000000003b7c5cdcdc800000000000000000000000e08bd4bf2da17ffffffffffffffffffffed99d491228f43180000000000000000000da2ad0898a821cb27fffffffffffffffffa95201fff17b28cd6c7fffffffffffffffe4006076fb36560f293f800000000000005e454d1f1d27d6f76a8aa67fffffffffff8d1e659f37c8562ceaec04d680000000005adba3477cb447694568b713997ffffffffd142e12328caeb95e7bc1832d5a7fffff7d82b4979bcf762d3541d38aea830b7ffffffc9419b6541abd321b8c6c92088496, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000187fffffffffffffffffffffffffffffff356680000000000000000000000000000135e8417ffffffffffffffffffffffffffeade7574480000000000000000000000000630b4449ca800000000000000000000001eb3b90b92c2d8000000000000000000002ad2be27a309c5c⟩,64,91,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe038 : confirms patch038 z038 indicator .neg=true := by decide +kernel
lemma cell038 : Plane.Sweep system tests (Passed indicator .neg system tests) patch038 patch038 :=
  cell small checked038 rfl rfl probe038
def z039 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x7fcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffabb95705f7fffffffffffffffffffffffff05a1e9e153800000000000000000000003d75a540cd95d7ffffffffffffffffffffc328baf982190d2800000000000000000023b3323686187392c7fffffffffffffffff8eb2cefb340beaf32d7fffffffffffffff3a66d1d37d39969c52e480000000000001331b051f9b1cf7f2bb24dd7fffffffffff00554fdee8477e649d08cda080000000006dd0f30597798028288e1056968000000042da9a48ea5ff1db1d817be1917a7fffff3d7fa42b208d9b46d391e017fcec6b8000b34360d44276041012451fda9ad2efc6
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x11633e26d76ce6779ba5cb1cd2c0fbbcf
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffe1602849180000000000000000000000000234cedd784800000000000000000000000e3396402ece27ffffffffffffffffffffee1bbdbc6a1637c80000000000000000000d0684e7e0c9cd7067fffffffffffffffffafdeab4b0cddb46c887fffffffffffffffe195874dea4d34543427800000000000005dd6d21db307b14563ebc27fffffffffff8ec0d3cbef756c7d40b25f0580000000005914b9daad3dd86684c75eec177ffffffffe47b43de43106690c3d3b573c737fffff7d7e0f37f9c01befd45671963a87598000000adb4b673f1e5a098553ef92008a46, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000001f7fffffffffffffffffffffffffffffff35ab800000000000000000000000000001321d867ffffffffffffffffffffffffffeb38b6de6800000000000000000000000005dfb6c1973800000000000000000000001ea7100371c238000000000000000000002af16c4f9a31583⟩,7,10,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe039 : confirms patch039 z039 indicator .neg=true := by decide +kernel
lemma cell039 : Plane.Sweep system tests (Passed indicator .neg system tests) patch039 patch039 :=
  cell small checked039 rfl rfl probe039
end PL01.Family.TwoQuery.Slate.Profit.Alpha
