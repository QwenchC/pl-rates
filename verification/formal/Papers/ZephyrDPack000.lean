import Papers.ZephyrDProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Delta
open PL01.Family.TwoQuery.Slate.Delta
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z000 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000008509f49f8000000000000000000000000000000000007fffffffffffffffffffffff9144444444448000000000000000000000000000000000008000000000000000000060aaaaaaaaaaaaab8000000000000000000000000000000000007fffffffffffffffa55555555555555555558000000000000000000000000000000000008000000000006000000000000000000000008000000000000000000000000000000000007fffffff8000000000000000000000000000800000000000000000000000000000000000800100000000000000000000000000000000
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x200000000000000000000000000000020
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001ed999998000000000000000000000000000000000007fffffffffffffffffffffffe54ccccccccc8000000000000000000000000000000000008000000000000000000018aaaaaaaaaaaaaa8000000000000000000000000000000000007fffffffffffffffe6aaaaaaaaaaaaaaaaaa8000000000000000000000000000000000008000000000002000000000000000000000008000000000000000000000000000000000007fffffffc000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000458000000000000000000000000000000000007fffffffffffffffffffffffffffffa00000800000000000000000000000000000000000800000000000000000000000010000000000800000000000000000000000000000000000800000000000000000000200000000000000⟩,1,1,3⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe000 : confirms patch000 z000 indicator .pos=true := by decide +kernel
lemma cell000 : Plane.Sweep system tests (Passed indicator .pos system tests) patch000 patch000 :=
  cell small checked000 rfl rfl probe000
def z001 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000084cf30a280000000000000000000000000063b8c5e227fffffffffffffffffffffff91668e4ec2c97ffffffffffffffffffffffbad1cfa2bafbc80000000000000000000609734abe156cf218000000000000000000305216ef0e3791cb77fffffffffffffffa55fe7a52be0285b03c07ffffffffffffffde01524e856241a480ac18000000000005ffab01a6e4fd5abe66404348000000000017ff8eabfcfcc187253a3134d7fffffff80023ffab00a929733ccf700f2467fffffff00017ffde003055102063c6e6c288000ffff80005fffa555b5ff9144c94d9382
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fffe00027ffcaaaf3ff9933c5409a852
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001ecc5b3b800000000000000000000000000171fe37a97fffffffffffffffffffffffe554c054afd47ffffffffffffffffffffffef51a81dc8f9c8000000000000000000018a5f9664fb57f0a80000000000000000000c548d1b4c494e6a47fffffffffffffffe6ad5d3f6ec4ad068ca87fffffffffffffff6805653b0d4e5efeacba8000000000001ffe8406be94c3e650d8efb48000000000007ffe055aba9e26c52d75ac6d7fffffffc000bffe8402b2a5f9329eb704b17fffffff80007fff6800c5544a56c7867ec07fffffffc0001fffe6aac3553aa240fb9676, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000004580000000000000000000000000000000019f7fffffffffffffffffffffffffffffa0040f7ffffffffffffffffffffffffffffe80056a80000000000000000000000000fffdc0040f80000000000000000000000001fffe80019f80000000000000000000020000ffffa00045⟩,1,1,4⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe001 : confirms patch001 z001 indicator .pos=true := by decide +kernel
lemma cell001 : Plane.Sweep system tests (Passed indicator .pos system tests) patch001 patch001 :=
  cell small checked001 rfl rfl probe001
def z002 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000841f2ae2800000000000000000000000000c719775727fffffffffffffffffffffff91cd4e2434477ffffffffffffffffffffff75ce7582e6f7880000000000000000000605cdebca9d2d6db80000000000000000006090b9e192ff8c5de7fffffffffffffffa57f9a531804681ddaad7ffffffffffffffbc0a91d0b5ed25d36a4628000000000005feac1a6d3f62bded0571a1d800000000002ffc757f9e60ce4a1c37056597fffffff8008ffab02a4973433d9426a18187ffffffe000bffbc0182a20431e29a56c4d58000fffe0005ffe955b5fe45196187035693
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fff80027ff2aaf3fe64d5ed7bf76e5fa
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001ea4af9d8000000000000000000000000002e2bed4727fffffffffffffffffffffffe56c9418dabd7ffffffffffffffffffffffdead3f394feba800000000000000000001897e864a9669bcf800000000000000000018a469697d74c4be27fffffffffffffffe6b573f70129f9d0e7687ffffffffffffffed02b2761cd94309f404e8000000000001ffa106be531264f23ce519e800000000000fff02b574f138a59ad6cf3447fffffffc002ffe840aca5f94a7a3d1bf7837fffffff0003ffed0062a894b63c030c51ef7fffffff0001fff9aac354ea8a7618d0f8de, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000004580000000000000000000000000000000033f7fffffffffffffffffffffffffffffa0103e7ffffffffffffffffffffffffffffd002b5380000000000000000000000000fff70040fe80000000000000000000000003fff40033fe80000000000000000000020003fffa001155⟩,1,1,4⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe002 : confirms patch002 z002 indicator .pos=true := by decide +kernel
lemma cell002 : Plane.Sweep system tests (Passed indicator .pos system tests) patch002 patch002 :=
  cell small checked002 rfl rfl probe002
def z003 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000082fab59f80000000000000000000000000129ca692c17fffffffffffffffffffffff9278290aab4e7ffffffffffffffffffffff3120a208f2eae800000000000000000005ffbccf9cc8d89ca800000000000000000090a880e6632482f027fffffffffffffffa5b4609cf5fbb35f5b147ffffffffffffff9a23a8895f846960a153f8000000000005fd0385c016e5895ec03ac8b8000000000047f40d410b4b35bffbcf4dd7b7fffffff80143e51ce19b5420e9243df1ab57ffffffd00287dfbb9cd437da077c5117a8a8000fffb801e5efdd9ad123e720c32a257c4
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ffee00ca76827571764c2f3d718bb63f
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001e62c51b80000000000000000000000000045105aebf7fffffffffffffffffffffffe59433a6ce037ffffffffffffffffffffffce1cabc99ecb0800000000000000000001880800591516307800000000000000000024eae6e87c96c2ab47fffffffffffffffe6c2ebbdd0947f4587d87ffffffffffffffe3891971075d15b5957b68000000000001ff2a62215a7294959e13a488000000000017fca951ec51c49d6f3626f2a7fffffffc006bf87cbae4fbe08a3bba723c37ffffffe800d7f6fbe957fd3277997fb031e7ffffffdc00a1fb7de7815f259d35e64bed5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000458000000000000000000000000000000004de7fffffffffffffffffffffffffffffa0248a7ffffffffffffffffffffffffffffb80923280000000000000000000000000ffebc148fb80000000000000000000000005ffd7818ace80000000000000000000020008ffe1a0c569⟩,1,1,4⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe003 : confirms patch003 z003 indicator .pos=true := by decide +kernel
lemma cell003 : Plane.Sweep system tests (Passed indicator .pos system tests) patch003 patch003 :=
  cell small checked003 rfl rfl probe003
def z004 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000081632dd48000000000000000000000000018b74c1ff87fffffffffffffffffffffff93668844b1167fffffffffffffffffffffeecf2ba207af69800000000000000000005f743b6fd3bc46608000000000000000000c0861c186d1207afd7fffffffffffffffa5fe2547fb6c8610727b7ffffffffffffff78547a1b8f3a375fbc0ed8000000000005fab1a68fe4bc085c05d6ee3800000000005fe3aff3307c917763f7c8b917fffffff8023fab0a91735cf38f81035c65f7ffffffc005ff780c144098ef9b3b78628cb8000fff8005ffa55b5f914c943e395ea2f32
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ffe0027fcaaf3f993c53454141505bc0
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001e06e8ad8000000000000000000000000005bb99834b7fffffffffffffffffffffffe5cb7d04eda57ffffffffffffffffffffffbda9c3424ec3280000000000000000000185fce36207e668f800000000000000000031235d29d58146a547fffffffffffffffe6d5bf754936e1d835837ffffffffffffffda158ec4b937b6ccb261b8000000000001fe846bd4c764850311ef5a5800000000001ff816ae78a14a96c98ab6c157fffffffc00bfe842b25f9a9df05f82cbb957ffffffe001ffda0315129b1d9fbaf51d68b7ffffffc001ffe6ac353aa40f9679449f3dd, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000004480000000000000000000000000000000067c7fffffffffffffffffffffffffffffa040ee7ffffffffffffffffffffffffffffa015a7180000000000000000000000000ffdc040f8d80000000000000000000000007ffa0067f7d8000000000000000000002000fffa0045514⟩,1,1,4⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe004 : confirms patch004 z004 indicator .pos=true := by decide +kernel
lemma cell004 : Plane.Sweep system tests (Passed indicator .pos system tests) patch004 patch004 :=
  cell small checked004 rfl rfl probe004
def z005 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000007f5a7920800000000000000000000000001ebc2e19257fffffffffffffffffffffff949799c5208f7fffffffffffffffffffffea96eb1ea93d73800000000000000000005ec67de6120493268000000000000000000f0165f8a3b37075cb7fffffffffffffffa65ccaadd9312ffe3f8a7ffffffffffffff56a4e09f9f746545bb8738000000000005f7b70728c76f680fefb7ba78000000000077c8b97383cc4db0d75e8ed6b7fffffff8038330a34dde19fb31f86e31f967ffffffb00bb6612f961c3b38ca853f6856f8000fff380ea4a64654289019d3d6140622c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ffce0619b4a7f88a5e76faf5537d5f73
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001d91856e800000000000000000000000000721455fc97fffffffffffffffffffffffe61240da2b647ffffffffffffffffffffffad5e41aaaaac2800000000000000000001835e664bed4238180000000000000000003d492c168ccee097e7fffffffffffffffe6ede7f6e0623abc314e7ffffffffffffffd0aa13a46856a130a80188000000000001fdaf472473dc3ac7e87da9f8000000000027f08dc79bcf3a392cd87e8177fffffffc012bc60e88efdcb93098454884a7ffffffd803e78c1731e49a72bf034b2fd337ffffff9c04e19f659a17a79e219578b2850, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000448000000000000000000000000000000008197fffffffffffffffffffffffffffffa065647ffffffffffffffffffffffffffff882a46780000000000000000000000000ffc7c9e95c80000000000000000000000009ff4493d3b180000000000000000000020018ff15b08640⟩,1,1,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe005 : confirms patch005 z005 indicator .pos=true := by decide +kernel
lemma cell005 : Plane.Sweep system tests (Passed indicator .pos system tests) patch005 patch005 :=
  cell small checked005 rfl rfl probe005
def z006 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000007ce302d28000000000000000000000000024a60c633b7fffffffffffffffffffffff960a51296b707fffffffffffffffffffffe66bde7f691c3b800000000000000000005df2ff94d132ae8680000000000000000011f464f11c09b33daa7fffffffffffffffa6d02acf0d995927dc797ffffffffffffff351ca97e2c4244a47347f8000000000005f41458faede44b67a6c8a0a800000000008fa0881708d1d1ed0a3a63dae7fffffff8050e52284f79ea8f6f83bab02217ffffffa0143bf80e4af604b22cd1ef38bac8000ffee01e5bf7dabe72c4f2136ee976cab
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ffb80ca5a0f5601ca8272d4b14490cb9
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001d0323fa800000000000000000000000000880da08f87fffffffffffffffffffffffe66842a539db7ffffffffffffffffffffff9d43c1527a721800000000000000000001802e1707f661e9780000000000000000004957beabd029a06917fffffffffffffffe70b5c18545f27394b4a7ffffffffffffffc748a633fd8d04a35fd798000000000001fcab215ae430008c7a01d97800000000002fe5523b09a12538cd5637f877fffffffc01af87e2b39d3820729aaf32d937ffffffd006bedfa4a47bdbd27dc39a361ef7ffffff700a1edf977cdd51ed1e9d07ce786, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000448000000000000000000000000000000009b37fffffffffffffffffffffffffffffa091e57ffffffffffffffffffffffffffff704904e80000000000000000000000000ffaf148bea8000000000000000000000000bfebc31534980000000000000000000020023fe1a315576⟩,1,1,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe006 : confirms patch006 z006 indicator .pos=true := by decide +kernel
lemma cell006 : Plane.Sweep system tests (Passed indicator .pos system tests) patch006 patch006 :=
  cell small checked006 rfl rfl probe006
def z007 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000079ffb82b800000000000000000000000002a6fc6fab37fffffffffffffffffffffff97bd68f8c5ac7fffffffffffffffffffffe2509012cd96dc800000000000000000005cfa42c700ee081880000000000000000014e0329ea18a2d8a9b7fffffffffffffffa758176a5701e630bac17ffffffffffffff13c39252dd2e6854e53298000000000005efca74535bf1b16e97782e180000000000a7687d4657dfd9c55790625057fffffff806e0e3fa4471f63b3c5d07cbc227ffffff90201f4a30b859625e39463842c668000ffe78383bd5dd53b7c2e62ffd8ea528e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ff9e176c85af698f68440eaf9d972549
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001c5c69a18000000000000000000000000009d92f58017fffffffffffffffffffffffe6cd3902f4797ffffffffffffffffffffff8d63b2ae13ec38000000000000000000017c6dd93dd0fe2e68000000000000000000554a8dae2be0e4a4b7fffffffffffffffe72e10b11cd6b4a805067ffffffffffffffbdf340c7ab90e5d0820bf8000000000001fb7831b018b6c8edd7415428000000000037d5a86f8140375df4014a38e7fffffffc024b218da42dfceb02c07bd434a7ffffffc80ab590e853cdb175482d7c2369c7ffffff3c12bf28e1eb01b84088f3b2487fe, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff800000000000000000000000000000000043800000000000000000000000000000000b4c7fffffffffffffffffffffffffffffa0c6687ffffffffffffffffffffffffffff5873e4180000000000000000000000000ff91e60d408000000000000000000000000dfdfdea95be80000000000000000000020030fc7c1c60d6⟩,1,1,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe007 : confirms patch007 z007 indicator .pos=true := by decide +kernel
lemma cell007 : Plane.Sweep system tests (Passed indicator .pos system tests) patch007 patch007 :=
  cell small checked007 rfl rfl probe007
def z008 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x4000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000076b403e080000000000000000000000000301463f0ad7fffffffffffffffffffffff99af64264a027fffffffffffffffffffffde477c59636673800000000000000000005bdce067d592757b80000000000000000017c3a7621150ad87da7fffffffffffffffa7f45a1932237ff267ee7fffffffffffffef2a145d8ecf24fbc25d9c8000000000005eada58053479d1cd2f6626980000000000bf1dfe18690cf0948663f1d357fffffff808fab2a373c3a23dc3d5398423d7ffffff802fef060881c746ae5fa2924798c8000ffe005fe95b5e4595f1ba58fcb531200
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ff8027f2af3e655ea6b3d351f22bf394
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001b9e1769800000000000000000000000000b29258d1b7fffffffffffffffffffffffe740ce03914c7ffffffffffffffffffffff7dc7546311eae800000000000000000001781fe4af0194c3c8000000000000000000611d2250fbeb0ec727fffffffffffffffe755f8a10724de792c887ffffffffffffffb4abd925c884930a12d5c8000000000001fa16b934a2d103a38deb33a800000000003fc0d5bc5a9038ad6e3748f577fffffffc02fe84ac5fb26dd6d96f7bb61597ffffffc00ffb418a2558e0c885ca9f8e2fd7ffffff001ff9ac34eaa758d3b1a3e5d233a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff800000000000000000000000000000000043800000000000000000000000000000000ce37fffffffffffffffffffffffffffffa102e37ffffffffffffffffffffffffffff40ace3480000000000000000000000000ff7040e3768000000000000000000000000ffd00cfbec08000000000000000000002003ffa01151411⟩,1,1,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe008 : confirms patch008 z008 indicator .pos=true := by decide +kernel
lemma cell008 : Plane.Sweep system tests (Passed indicator .pos system tests) patch008 patch008 :=
  cell small checked008 rfl rfl probe008
def z009 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x4800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000007303c8d380000000000000000000000000358f152d697fffffffffffffffffffffff9bde8fd3c4847fffffffffffffffffffffda530fe28ddd33800000000000000000005a9b877cdedd8cb58000000000000000001a9da0bc6b3241c8d67fffffffffffffffa8a4b4714b14f714ba667fffffffffffffed1bd58e34ee299153f46e8000000000005e5452903be6dd9fdd9beb8680000000000d6be73ebe5c6c9d6f6666a7417fffffff80b5b82e3aebe36060d4da95ba617ffffff7044396b4f3f30fe69f5695eb2c038000ffd7899981bcfcd9c8cb334a6b96566d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ff5e3ff783ef504a115e2526424136af
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001ac908ec800000000000000000000000000c6fa695727fffffffffffffffffffffffe7c29f8e1bac7ffffffffffffffffffffff6e77ab8ec87228000000000000000000017346c353ad3d93b80000000000000000006ccb18cfdc1d26da37fffffffffffffffe78304d7f8f0e5f7e40d7ffffffffffffffab745fcb597d24d0a26ae8000000000001f88702b909c01efbe90fa758000000000047a62090b875d232d6fc009cd7fffffffc03c9a0ad8b32f4eb149d494349f7ffffffb816bf743d1cce79fd82c9bfe3c357fffffebc33352d0b06dd1f142a91331ea9c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff800000000000000000000000000000000043800000000000000000000000000000000e777fffffffffffffffffffffffffffffa147477ffffffffffffffffffffffffffff28f5fe880000000000000000000000000ff4a27e43c80000000000000000000000011fbbbf63ddd80000000000000000000020050f665d19486⟩,1,1,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe009 : confirms patch009 z009 indicator .pos=true := by decide +kernel
lemma cell009 : Plane.Sweep system tests (Passed indicator .pos system tests) patch009 patch009 :=
  cell small checked009 rfl rfl probe009
end PL01.Family.TwoQuery.Slate.Profit.Delta
