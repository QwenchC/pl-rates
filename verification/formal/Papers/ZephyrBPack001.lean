import Papers.ZephyrBProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Beta
open PL01.Family.TwoQuery.Slate.Beta
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z010 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3ef80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001564c27c7ffffffffffffffffffffffffff66da0f8ab7ffffffffffffffffffffffff22f3315735680000000000000000000001a7ef2b654cd8d7ffffffffffffffffffff2ab8a634d994bd87fffffffffffffffffee9fca5c4df62b68e28000000000000000253b840ef7fde02e4a9e7fffffffffffffeb02d8c9069c83853d84787fffffffffffe42e3d0551fc35536164008a8000000000451f3f4ecdd9b41606ed4818fe7fffffffd62896c424808e6b56bd527805fa7fffffa41cad27328ea2f5e91f62e09a82008000e59edff5e918b2084cc55d7b302089b5
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1a07cfbd667be9bda85e2a49e2ca3f6fb
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000540cabe7ffffffffffffffffffffffffffd0f7736f47ffffffffffffffffffffffffd1eeea05116800000000000000000000006ec15af4c36b97ffffffffffffffffffffb7915b0c8dddb597ffffffffffffffffffc53a1678af7c6115880000000000000000aed0d88469ea6d9c80b7ffffffffffffff729c66b3c7283782ae4457ffffffffffff9dd71209fdfd078ae2aa72380000000001c68d426d32c2e0217350c26157fffffffdfba4447da0f1e9dacac7c4a861f7fffffcd144986041f30967686531d51b4e17ffffffc3f4ebf420352856d731c31ca88f8, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe3800000000000000000000000000000001ab88000000000000000000000000000000b7ee67fffffffffffffffffffffffffffa5ec109f800000000000000000000000009267451734800000000000000000000000ca7f57b2cdcd8000000000000000000002377607548d407a⟩,61,68,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe010 : confirms patch010 z010 indicator .falls=true := by decide +kernel
lemma cell010 : Plane.Sweep system tests (Passed indicator .falls system tests) patch010 patch010 :=
  cell small checked010 rfl rfl probe010
def z011 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3f780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000014c1dbc27ffffffffffffffffffffffffff76a8d77137ffffffffffffffffffffffff1cb5f14e77e800000000000000000000019f2ce82a7f1f37ffffffffffffffffffff3978d35798e97337fffffffffffffffffee38da0395271092d8800000000000000024c07600e25e90ae9d1f7fffffffffffffebe0ce1f7d157cc23c890c7fffffffffffe3c7775a3c8f5b95303de4a0800000000044af29459e43ee74598fb9f4997fffffffd6f74cc7c89048a79d7014964b0c7fffffa3c9cd42c9a549e21a87f8f40b1fdf8000e542d310aa681901dc700b40c7734c56
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x19f50337f09ec02119a4ce0bedd987812
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000051fa2d17ffffffffffffffffffffffffffd4d46e0667ffffffffffffffffffffffffcff57968082800000000000000000000006cfdfacad8e257ffffffffffffffffffffbb63c25a433bb217ffffffffffffffffffc2f9a10d1ea70b39680000000000000000ad4a058f53b56f6ac8c7ffffffffffffff76a09548d8313ae0854d97ffffffffffff9b04c02b1fb06873304248280000000001c52b9fa85d56e81d84be0bdba7fffffffe0119634ee4552c109e530b1b12b7fffffccd4158864257fbbff5fb590323e0180000001098e48427466e9a8b8de81ea281e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe3800000000000000000000000000000001a0c8000000000000000000000000000000c06757fffffffffffffffffffffffffffa61ec6ec8000000000000000000000000091289cd170800000000000000000000000cb7182352fa380000000000000000000023840feb21fe276⟩,60,67,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe011 : confirms patch011 z011 indicator .falls=true := by decide +kernel
lemma cell011 : Plane.Sweep system tests (Passed indicator .falls system tests) patch011 patch011 :=
  cell small checked011 rfl rfl probe011
def z012 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3ff80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000141a8ba77ffffffffffffffffffffffffff85fbbee687ffffffffffffffffffffffff1723ed928ea80000000000000000000001962f9d0c794f57ffffffffffffffffffff47e91d757fb98c47fffffffffffffffffedd935decf2187558180000000000000002442b10262afad84aafa7fffffffffffffecbbd8e343093b1c1586ca7fffffffffffe36500363206f422b15404318000000000443d80c7acc092c7a9099b09667fffffffd7c4b0295365f6d89b72c68d0de67fffffa37889788f24babe84c57875c9a6348000e4e67419ccd6495149b96dcfe496510d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x19e232d26265c4aae11cf9a99ab0d10ed
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000004fd07727ffffffffffffffffffffffffffd899387a97ffffffffffffffffffffffffce26827a92b800000000000000000000006b25c58b657837ffffffffffffffffffffbf2766ace66ff927ffffffffffffffffffc0d83b7d7bf4e7a4b80000000000000000abb136330cd469e89037ffffffffffffff7a9d53a13514ec7ed3cb97ffffffffffff98483ffc56ca50f75618f9e80000000001c3badf9b314db734671f952de7fffffffe068796d1775ef13b49b20c7dda77fffffcc948f8ec5c8f1218d5638ef515d8380000000ddd8db0b986b8e90309ee8583ed9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe38000000000000000000000000000000019618000000000000000000000000000000c8a607fffffffffffffffffffffffffffa65353f7800000000000000000000000008feec7c20f800000000000000000000000cc65171010378000000000000000000002390ceb1608eab2⟩,76,85,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe012 : confirms patch012 z012 indicator .falls=true := by decide +kernel
lemma cell012 : Plane.Sweep system tests (Passed indicator .falls system tests) patch012 patch012 :=
  cell small checked012 rfl rfl probe012
def z013 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x40780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000136f8c2f7ffffffffffffffffffffffffff94cfbd25c7ffffffffffffffffffffffff1237c24e7dd800000000000000000000018cfddf8ee23a07ffffffffffffffffffff56078f10cef822a7fffffffffffffffffed80b57ca1f615ad2f800000000000000023c2679bea1c44d1d7467fffffffffffffed93e962dcdd5781ff01777fffffffffffe306c8dc9ae5fec7805463f5800000000043ca56f1b673d7aa562e4f49667fffffffd890bc4b2094374f64fbd30e2c7c7fffffa328df1e98a7b2e1b9317a0644c1c88000e489c4ac1661695e53c3bb7ca2636032
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x19cf5ef73bc6a0eb977aa53823ee85258
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000004d9240c7ffffffffffffffffffffffffffdc44b919f7ffffffffffffffffffffffffcc811f857fa80000000000000000000000693a40b3fef0e7ffffffffffffffffffffc2db8a2f8fe052a7ffffffffffffffffffbed59d4dfb6b9687f80000000000000000aa070d49bb6a6b30e357ffffffffffffff7e923d5274247655006217ffffffffffff95a1b7f32962256b36257f680000000001c23affc5b920f619f2040e8e57fffffffe0bee56ff3e362900094a2678dbc7fffffcc55b71c516560a13f1c877d1b11727ffffffb42a85be9483c6d27f71b93efb2a0, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe38000000000000000000000000000000018b88000000000000000000000000000000d0aa67fffffffffffffffffffffffffffa6899e06800000000000000000000000008eba2edf7a800000000000000000000000cd5a99ea5089800000000000000000000239d9c99fcca7a4⟩,25,28,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe013 : confirms patch013 z013 indicator .falls=true := by decide +kernel
lemma cell013 : Plane.Sweep system tests (Passed indicator .falls system tests) patch013 patch013 :=
  cell small checked013 rfl rfl probe013
def z014 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x40f80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000012c18f207ffffffffffffffffffffffffffa32251d8e7ffffffffffffffffffffffff0debed40e1380000000000000000000001839e0eb20e2ac7ffffffffffffffffffff63d26cf8fda6df57fffffffffffffffffed2f2f7f9c94db85648000000000000000233fcb378507a9e939257fffffffffffffee68f118a9aa58a94eb0767fffffffffffe2acc24558b43b1248b2d28b80000000004355bca4ed22464d2b40171a937fffffffd95b6cc288df8be8ca6d72fa7cf87fffffa2dacb81f39b0ca447aecf52ca7db28000e42cc65f9e90a3d1bc317911c9a122c8
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x19bc880f7a14319cb151946c999537faa
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000004b462d67ffffffffffffffffffffffffffdfd47d2057ffffffffffffffffffffffffcb014fcb7588000000000000000000000067423df28a39c7ffffffffffffffffffffc67d090614cf2437ffffffffffffffffffbced83a3f6e5ee2e780000000000000000a8544619914b09b7bc37ffffffffffffff827ad1880b62716c4d7447ffffffffffff93097a39951e4a1d478bf8880000000001c0b8d8da29f8c7e1b5e291a4b7fffffffe1157e3db303ca40f8fcbc8afe0a7fffffcc178bbf63095983659a21b47edc1180000000241dce76c4a70178d0dac0c526c7, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe48000000000000000000000000000000018118000000000000000000000000000000d88597fffffffffffffffffffffffffffa6c2af4b800000000000000000000000008d7d09f899800000000000000000000000ce43be1fd43f80000000000000000000023aa796c7f592f8⟩,41,46,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe014 : confirms patch014 z014 indicator .falls=true := by decide +kernel
lemma cell014 : Plane.Sweep system tests (Passed indicator .falls system tests) patch014 patch014 :=
  cell small checked014 rfl rfl probe014
def z015 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x41780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000012113de27ffffffffffffffffffffffffffb0f17edc47ffffffffffffffffffffffff0a3ad376783800000000000000000000017a1651dfa0b7a7ffffffffffffffffffff7148345b18d03187fffffffffffffffffece479bae1e7d796ca800000000000000022bb0c1acb52ffa429bd7fffffffffffffef3ae2a41a4b7e276be7ff7fffffffffffe256dd22905c757f422f1370800000000042dfc285d4b4d917dd1358c94d7fffffffda24bd572de2b6d1b7609ebdd77f7fffffa28e4be70a8458c169ae7fb710ffe58000e3cf7ac9c59ebb0e70c27b127eec0673
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x19a9ae8297ead4b0b4f764041ec2d6175
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000048e8e657ffffffffffffffffffffffffffe349ff6407ffffffffffffffffffffffffc9aa54191cc8000000000000000000000065377e3cf8b507ffffffffffffffffffffca0ef74adc6af0f7ffffffffffffffffffbb2518a33f87fba5780000000000000000a68de42d6432a4af7a17ffffffffffffff865cc9b75808d206936b17ffffffffffff908aa20e7a6e7cf372fe05580000000001bf221112f08b63d2d5e1ce42c7fffffffe16b48a4fbd9b34cd8437c3beabf7fffffcbda0cd9be360621ebe7ceb9bcdf3e7ffffff7c33cf2e63fde4bdb3ec3f58b9ec1, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe480000000000000000000000000000000176b8000000000000000000000000000000e01f27fffffffffffffffffffffffffffa6fcd5c1800000000000000000000000008c4bf00a0c800000000000000000000000cf35f1e37d2180000000000000000000023b7650c779c0e3⟩,81,91,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe015 : confirms patch015 z015 indicator .falls=true := by decide +kernel
lemma cell015 : Plane.Sweep system tests (Passed indicator .falls system tests) patch015 patch015 :=
  cell small checked015 rfl rfl probe015
def z016 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x41f80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000115f39667ffffffffffffffffffffffffffbe3bc1eeb7ffffffffffffffffffffffff071ec6bfa8a80000000000000000000001706c980f1f9417ffffffffffffffffffff7e6798c972f43d07fffffffffffffffffeca0694dd9dc0b9fa680000000000000002234596195e7c75c4b3e7ffffffffffffff009b1c2c66367224f56897fffffffffffe20509e652471a9157865fb88000000000426878fb37a244c62c627432cf7fffffffdaecaa02426e1dab4ad7e72846917fffffa2435d8a08dc7004fac1562dae3e0f8000e371e37d2c092dcbba0e554bd7045fa6
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1996d2b68d485f1e5717bad96aefb52cc
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000046805b07ffffffffffffffffffffffffffe6a3434e17ffffffffffffffffffffffffc8786d337b78000000000000000000000063201a88cd1787ffffffffffffffffffffcd8ea1a657b7b177ffffffffffffffffffb9787c795b2e0a13180000000000000000a4bba93a4190cfa582e7ffffffffffffff8a3434212d246b8bf629d7ffffffffffff8e1e5ba9d8b2a36acff117680000000001bd82023f7b1f2c3ca23ad0b507fffffffe1c0d56826bdca82c3a78fbe7d8b7fffffcb9d39df3da37f0093cac145520ce47ffffff02b3b0e5b15d0c046ad3d45123a97, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe48000000000000000000000000000000016c78000000000000000000000000000000e78637fffffffffffffffffffffffffffa738fbaf800000000000000000000000008b1abb58fe800000000000000000000000d0249515672f80000000000000000000023c45f4e512bef3⟩,8,9,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe016 : confirms patch016 z016 indicator .falls=true := by decide +kernel
lemma cell016 : Plane.Sweep system tests (Passed indicator .falls system tests) patch016 patch016 :=
  cell small checked016 rfl rfl probe016
def z017 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x42780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000010ac1a207ffffffffffffffffffffffffffcb000e5567ffffffffffffffffffffffff04920ae045a8000000000000000000000166a6971fc04087ffffffffffffffffffff8b2f823c8e3316e7fffffffffffffffffec62d2bee47d104c02800000000000000021abe0f972a2e9d448667ffffffffffffff0d5534963e092961d44227fffffffffffe1b738c81f9244da86e27832800000000041eff02d31b317f10c9b8654c87fffffffdbb32eedcfe613aecd1fcc156c497fffffa1f9fd9f3d77b7794916f8f489a4cd8000e3140209aa827d9a85cefa246527884e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1983f50fcfce7d4737af589c8973afd0c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000044133cc7ffffffffffffffffffffffffffe9deae56f7ffffffffffffffffffffffffc7667312f9f8000000000000000000000061038e837f9217ffffffffffffffffffffd0f94c7152775447ffffffffffffffffffb7e2009c254b5d90480000000000000000a2e7d76ab3d9d235ded7ffffffffffffff8dfc740311f0bb69b284c7ffffffffffff8bba924bc8e329199d8ca4c80000000001bbe8488e5a12e070777cac16f7fffffffe216fb316d2766acf0a005e5700a7fffffcb6112b432b690489d70493ec0f2c07ffffffd552834a14363af01e581113534ae, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe58000000000000000000000000000000016248000000000000000000000000000000eed087fffffffffffffffffffffffffffa7788af28000000000000000000000000089d84bae34800000000000000000000000d0fd4291136880000000000000000000023d167b768c397d⟩,55,62,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe017 : confirms patch017 z017 indicator .falls=true := by decide +kernel
lemma cell017 : Plane.Sweep system tests (Passed indicator .falls system tests) patch017 patch017 :=
  cell small checked017 rfl rfl probe017
def z018 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x42f80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000ff870027ffffffffffffffffffffffffffd73dc67b37ffffffffffffffffffffffff028eda7942d800000000000000000000015cc9cb64b54487ffffffffffffffffffff979f0b0f13fdc017fffffffffffffffffec2b8a150c3630149880000000000000002121cf9dcfa3f5c901097ffffffffffffff19dbd1ca563117b16b4277fffffffffffe16d59ca4bdeca071064517b80000000004176380450940eaac85107b7bc7fffffffdc784873f8e248e9ba4f721df6847fffffa1b229537b76576727c44136f8e1368000e2b5d7fc4a46221d6b6a7911615da902
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x197115f1532e4213b7f6d4fb7c136585f
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000419b9947ffffffffffffffffffffffffffecfe2bc9d7ffffffffffffffffffffffffc67a32e7fc9800000000000000000000005ed81b8d12bc47ffffffffffffffffffffd45309e0164c9c87ffffffffffffffffffb66a269841e0c6b3380000000000000000a101e1aa03b52b1cea67ffffffffffffff91bd65ef14c8e2e8a51637ffffffffffff8970af82b5a3450e5371f6a80000000001ba3972b5e8149ac91aff5253e7fffffffe26c35e3cdcabc3748a914b7371b7fffffcb25963e30e190ccab71c8e97c1e477ffffffb553dc717c083db049a5d41790e9a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe58000000000000000000000000000000015838000000000000000000000000000000f5d897fffffffffffffffffffffffffffa7b8de8d8000000000000000000000000088a390f28a800000000000000000000000d1e0e8867d2580000000000000000000023de7e78820cfe1⟩,31,35,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe018 : confirms patch018 z018 indicator .falls=true := by decide +kernel
lemma cell018 : Plane.Sweep system tests (Passed indicator .falls system tests) patch018 patch018 :=
  cell small checked018 rfl rfl probe018
def z019 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x43780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000f44c2877ffffffffffffffffffffffffffe2f4b59337ffffffffffffffffffffffff010f6bac4b58000000000000000000000152db77613dc327ffffffffffffffffffffa3b57df694769cb7fffffffffffffffffebfa62f0b52f5d9aa28000000000000000209650d4d6f2f80d28337ffffffffffffff262e62a03baa25a9a1a897fffffffffffe1275cbf3b3f48920010be6a800000000040fb6028c9a80126c7521cad617fffffffdd3bf31e394ef3bb8a2b396467ee7fffffa16bddcc79b7284ee9da61e9efea748000e25766df3dccae3d0cc661a72bea1c1d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x195e35bc89bbaa61815842995fab53207
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000003f1fddc7fffffffffffffffffffffffffff000423407ffffffffffffffffffffffffc5aea031b9c800000000000000000000005ca50c8eb9e1a7ffffffffffffffffffffd7992c0611ebd2c7ffffffffffffffffffb50b6793dfe4cdd0e800000000000000009f13d08f46645808d5e7ffffffffffffff957278bb1e2ba363919627ffffffffffff8736ea0047d67309be0018c80000000001b884c36e52a6b94f0692f7c797fffffffe2c155be6f00c3d671c235b1273c7fffffcaeac4269accb4961c5cd55012f6327ffffffda1cbb3296452a09192c8dd50bdee, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe58000000000000000000000000000000014e48000000000000000000000000000000fcb387fffffffffffffffffffffffffffa7fb548080000000000000000000000000876bd6e6be800000000000000000000000d2bda7ac7eac80000000000000000000023eba33a6fcd331⟩,84,95,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe019 : confirms patch019 z019 indicator .falls=true := by decide +kernel
lemma cell019 : Plane.Sweep system tests (Passed indicator .falls system tests) patch019 patch019 :=
  cell small checked019 rfl rfl probe019
end PL01.Family.TwoQuery.Slate.Profit.Beta
