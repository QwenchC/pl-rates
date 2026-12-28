import Papers.ZephyrGProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Gamma
open PL01.Family.TwoQuery.Slate.Gamma
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z070 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2a400000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffff60677ffffffffffffffffffffffffffffa5ca0db800000000000000000000000000ac1d8ffc6800000000000000000000000064bb30a4d9c7fffffffffffffffffffffcab940d03ecf29800000000000000000003739820aecbedac980000000000000000092678d047d1a3b579c7ffffffffffffffe1801a712e9c495c4db448000000000000055489166554d8a5ecc9d7f800000000009c5f416cb8f9466aa319ac7697fffffffec618d03817bd7b9b85a355addf37fffffdbbb5bc41a576c8c38b137231b257f8000f316afc40a5e5b02f43396d165604041
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ceda8d9c26a9631a822c2fd17caee63a
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffcbae7ffffffffffffffffffffffffffffeb4de2a8000000000000000000000000002cdfb4da18000000000000000000000000104e022121e7ffffffffffffffffffffff24c34ca0814288000000000000000000011b02309586ccdf880000000000000000023b33dc321f243b6dc7fffffffffffffff64db2bb9dfc4aaa8932380000000000000588b86285d7616e800eb6c800000000003959b2c5786ec8453f77111237ffffffff45595c8c8632b56dae0a8c89ba97fffffeceda59cebe674e521ebc05a95da8980000006d181d6dfe73a3890100fb00be515, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001b47ffffffffffffffffffffffffffffffe9d217ffffffffffffffffffffffffffff4fa9fe280000000000000000000000000314a1172758000000000000000000000004c2d2714a43780000000000000000000021a791becf5f69d⟩,75,79,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe070 : confirms patch070 z070 indicator .falls=true := by decide +kernel
lemma cell070 : Plane.Sweep system tests (Passed indicator .falls system tests) patch070 patch070 :=
  cell small checked070 rfl rfl probe070
def z071 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2a800000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffff76927ffffffffffffffffffffffffffffa55ab10800000000000000000000000000a83acad7680000000000000000000000006b60ee67c397fffffffffffffffffffffcaf3ca8b48329080000000000000000000359033ba33653b6c80000000000000000093e44def7feeab02e17ffffffffffffffe1b7490745994ee815134800000000000004bc9353945b2fb01af271e800000000009c736349947e27bd1793badab7fffffffec7ee0cc71f0065bf51da2fe02557fffffdb943c31493c84b553c940c308b5308000f2f2578b21c3abdc93b3e47b2a7ad5ca
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ce5707ad959c820b40d5a93fc210c39d
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffd0ec7ffffffffffffffffffffffffffffeb282598000000000000000000000000002bfc2b4258000000000000000000000000120acb2b98f7ffffffffffffffffffffff2559379a32c09800000000000000000001142fbf671cdb22f800000000000000000242e600e06b43738d87fffffffffffffff65b00803c4d96159285c800000000000005585d5757de8de138efbf280000000000397042ac39f1cad3d611ad7487ffffffff46063492accaead6195fa385c5e7fffffecd65b943413c1518564ee6a668c157ffffffb18e1361de30a0f8d54616f5c2317, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001b17ffffffffffffffffffffffffffffffea5a67ffffffffffffffffffffffffffff4f52b598000000000000000000000000031273a5b1a8000000000000000000000004c8d456ec40880000000000000000000021ac5794754fe17⟩,56,59,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe071 : confirms patch071 z071 indicator .falls=true := by decide +kernel
lemma cell071 : Plane.Sweep system tests (Passed indicator .falls system tests) patch071 patch071 :=
  cell small checked071 rfl rfl probe071
def z072 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2ac00000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffff8c607ffffffffffffffffffffffffffffa4fbd1b800000000000000000000000000a45397a90800000000000000000000000071dfb9b9e457fffffffffffffffffffffcb32068ef30f3e8000000000000000000033e8c88f0fd23e0180000000000000000095557440113e5237707ffffffffffffffe1ef04384e113ee023e6780000000000000425b2db0558d6dcd50c935800000000009c8527790eeba1cf7ea58fb177fffffffec9c3822e23799c9fea3df1a80847fffffdb6d5749aa6fc5202c94ffea845e2d8000f2cdd84ffb5974287aa94900342e712a
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1cdd319343be1d0fc59ffd283336f8cb1
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffd6157ffffffffffffffffffffffffffffeb04d718000000000000000000000000002b19e3833800000000000000000000000013c05d96eec7ffffffffffffffffffffff25f04719af6ea8000000000000000000010d715952f73919a80000000000000000024a91599137027bd247fffffffffffffff667f3993500804de68ef800000000000005283e324566aaff3900f6a8000000000039888e2c19c6f2a3e51a5f06f7ffffffff46b563255a8bdeb28742e2c9df27fffffecbf274a0bb9e411c8a42101982fb48000000620938cff70613f9eca6fa54c5a29, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001af7ffffffffffffffffffffffffffffffeae317ffffffffffffffffffffffffffff4efeb7e8000000000000000000000000030fef0bf868000000000000000000000004ce5de3e1cde80000000000000000000021b12332fdd1ae3⟩,55,58,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe072 : confirms patch072 z072 indicator .falls=true := by decide +kernel
lemma cell072 : Plane.Sweep system tests (Passed indicator .falls system tests) patch072 patch072 :=
  cell small checked072 rfl rfl probe072
def z073 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2b000000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffa1cc7ffffffffffffffffffffffffffffa4ad285800000000000000000000000000a068aa4d48000000000000000000000000783769d4b947fffffffffffffffffffffcb73dee713d0178000000000000000000032435dc405ad983680000000000000000096bb0d92eb622f1c627ffffffffffffffe22747acd517aab10693c8000000000000038fea60e245655a40f2ac8800000000009c949255c0d9ed671100d760c7fffffffecb99295aa23694d2060a3c7b97d7fffffdb46ad13e7a5d09d4e5143ed774a308000f2a9324d45b9b869a05ca9ecbbb53b36
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1cd4ec36cb1ebdbf7a2c0ce02b561225f
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffdb2b7ffffffffffffffffffffffffffffeae683b8000000000000000000000000002a33f183b8000000000000000000000000156bd3989707ffffffffffffffffffffff26a1cc987e42180000000000000000000106abc27c00fefba800000000000000000251edfc032a4870c607fffffffffffffff6757f4011cbe8461248e800000000000004f863ab0d963662eb7161880000000000399e2918a2ff1ee25666e86d37ffffffff47633dc7cff189062cfa5c85da17fffffeca808ce62474a97c3731b891fa1167fffffff39c2634afb7520f147b42a696dd5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001ad7ffffffffffffffffffffffffffffffeb6a47ffffffffffffffffffffffffffff4eabf5c8000000000000000000000000030dacd03788000000000000000000000004d43c83aecee80000000000000000000021b5f4895baea3b⟩,91,96,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe073 : confirms patch073 z073 indicator .falls=true := by decide +kernel
lemma cell073 : Plane.Sweep system tests (Passed indicator .falls system tests) patch073 patch073 :=
  cell small checked073 rfl rfl probe073
def z074 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2b400000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffb6d67ffffffffffffffffffffffffffffa46e6b78000000000000000000000000009c7ab383380000000000000000000000007e67dce8d897fffffffffffffffffffffcbb93d8a862aee8000000000000000000030a00fe3a0c2d7f48000000000000000009815284efacb2fe07b7ffffffffffffffe2600f12a895e7f903644800000000000002fb3c83acdc52c1532c82c800000000009ca1a844e82fe7f579c3267177fffffffecd6efb47381c29ce1ff73932bd37fffffdb203d95c91493f7ddeaef285afc0c8000f28465bdb5b74f6b2aa505ee728433fb
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ccca0792e9fd53b004c3aee4be50ae55
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffe02c7ffffffffffffffffffffffffffffeacb8bc800000000000000000000000000294d8376d8000000000000000000000000170ee1202f17ffffffffffffffffffffff275e244238401800000000000000000000ffefd4ed657e80f8000000000000000002592770269d70968087fffffffffffffff68310673d53f9bc27b53800000000000004c8c8977f73401ea6219cf8000000000039b3bbb432b2dab3a9bd937017ffffffff4811f5acc9e024600ebda81ef617fffffec910023bd34f513a441e9309850517ffffffec45fec201ad334419a0ffa0e7c59, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001ab7ffffffffffffffffffffffffffffffebf127ffffffffffffffffffffffffffff4e5ba938000000000000000000000000030b510a8188000000000000000000000004d9f4d0662d280000000000000000000021bacb9d7d58d8c⟩,18,19,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe074 : confirms patch074 z074 indicator .falls=true := by decide +kernel
lemma cell074 : Plane.Sweep system tests (Passed indicator .falls system tests) patch074 patch074 :=
  cell small checked074 rfl rfl probe074
def z075 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2b800000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffcb7a7ffffffffffffffffffffffffffffa43f500800000000000000000000000000988a60d9180000000000000000000000008470f7fe6b47fffffffffffffffffffffcc020c5f0f4a59800000000000000000002efefac7dcd0346d8000000000000000009963d3a08c1462089e7ffffffffffffffe299561d22369e3539f9680000000000000267abcc599d319ab1f6d88800000000009cac6db611b7a6b1943d881107fffffffecf44f0fbc154cdbabf990c1baa97fffffdafa08d437193a78cf4b002d54f7808000f25f72dc057d3630d9aac0cb75a109a1
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1cc44e6e22a9bd9cefa15e296bf61ee5a
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffe5187ffffffffffffffffffffffffffffeab444b800000000000000000000000000286600863800000000000000000000000018a908922c17ffffffffffffffffffffff2828d85bb518c800000000000000000000f939ea089726c7680000000000000000026032f44d8b60caf8f7fffffffffffffff690ca9f96540019268b9800000000000004996f5b03b2c550e3e7a5e8000000000039c89c6c05e0328db65cf7ed97ffffffff48c0fb36729e9ac067c62827a167fffffec7a0d55e765fa5fb6e92de8cd7d617ffffffea1d8b5eb555f84db2b10bb8d7863, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001a97ffffffffffffffffffffffffffffffec7747ffffffffffffffffffffffffffff4e0d80180000000000000000000000000308f2d5e2d8000000000000000000000004dfa5c2d0ce380000000000000000000021bfa8649f5ff2a⟩,89,94,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe075 : confirms patch075 z075 indicator .falls=true := by decide +kernel
lemma cell075 : Plane.Sweep system tests (Passed indicator .falls system tests) patch075 patch075 :=
  cell small checked075 rfl rfl probe075
def z076 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2bc00000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffdfb77ffffffffffffffffffffffffffffa41f89180000000000000000000000000094985c98e80000000000000000000000008a52a6d4e307fffffffffffffffffffffcc4e353d2e045c800000000000000000002d603999ac1f2ade8000000000000000009aa71f747657df83747ffffffffffffffe2d318857081e107ed5b4800000000000001d53aae6c3dfd9d088de52800000000009cb4e722c321f1c61d682236a7fffffffed11b038d77bc1bda1a0ec8461767fffffdad40ed33be20002c6dbb856de82a08000f23a59e2f3af8bcd74dabf12e8ae87ac
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1cbbf62950915f5cf5d08325c1943a350
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffe9ef7ffffffffffffffffffffffffffffeaa09e6800000000000000000000000000277d90b9e80000000000000000000000001a3a40b6d4e7ffffffffffffffffffffff290197b57c849800000000000000000000f28a71e09235f0580000000000000000026710bc523458f06247fffffffffffffff69eaccb1e28a830a6c628000000000000046a58a8b0b8191b80abc078000000000039dcccaae9908a0f63d04e0087ffffffff49704ccb41e46326cdb27042f1a7fffffec63306d8894567d38ecf6545964557ffffffed5c3f9ee01c46e7aa5dc6d5276f1, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001a77ffffffffffffffffffffffffffffffecfcc7ffffffffffffffffffffffffffff4dc178180000000000000000000000000306922c6c68000000000000000000000004e54f3ed09a380000000000000000000021c48ad9004e095⟩,88,93,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe076 : confirms patch076 z076 indicator .falls=true := by decide +kernel
lemma cell076 : Plane.Sweep system tests (Passed indicator .falls system tests) patch076 patch076 :=
  cell small checked076 rfl rfl probe076
def z077 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2c200000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffd4bf837fffffffffffffffffffffffffd205f8ac4280000000000000000000000023aae56211b28000000000000000000000125b64c012f2867fffffffffffffffffffccc68acf5bae979b800000000000000000157b577365e430cde38000000000000000271db8b2624bbd73aa707fffffffffffffc655344c09d67289f7272280000000000000fbb16964e3469e6b1ed84080000000004e5eac4f71cb99492bb924147f7fffffffb4f711a19825fac975333d0b866c7fffffb5370c032b9055eb790170ae742e508000f2026d820bb8aa9f036e088bea8f5182
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1caf6640a82abf963acbf3eaeb3aa1566
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff1082f17ffffffffffffffffffffffffff54504248f8000000000000000000000000987c8ce5bb1800000000000000000000003905da7f78a067ffffffffffffffffffff2a62772fa6e2ffd80000000000000000007447294097dffe92c800000000000000009c4068f870678fb37b17fffffffffffffed67b8c368f9455a6dae61800000000000042437ee3cc8b0429c26496080000000001cfcb6860e079be90db9b46f217fffffffd29ddfa1222e3adcdf5ed875b4ea7fffffd8821c60b4026bdb3da90bee8420887ffffffc5dca090b5da8628ff9c61104da95, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe78000000000000000000000000000000034737fffffffffffffffffffffffffffffedc3997fffffffffffffffffffffffffffa6a99a4480000000000000000000000000c0c25bbc778000000000000000000000009dba24f8a20080000000000000000000021cbe921c03b190⟩,52,55,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe077 : confirms patch077 z077 indicator .falls=true := by decide +kernel
lemma cell077 : Plane.Sweep system tests (Passed indicator .falls system tests) patch077 patch077 :=
  cell small checked077 rfl rfl probe077
def z078 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2ca00000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000023418147fffffffffffffffffffffffffd212492da980000000000000000000000021b150b34dd8800000000000000000000013b6315d6983bc7fffffffffffffffffffcd71e8c2e2a2eb8180000000000000000013e43120e3b53b4b1c800000000000000027ae83f0a5099bab16787fffffffffffffc7419e92febdc846b0868c7fffffffffffffdda90e97ecf76f12ab9af080000000004e605d7a5973f22ddc4ca0ff957fffffffb5e2314e4f7a0c3dd6b4c866e65c7fffffb4a1e5454309e96e03775936597e708000f1b759d37ff4505d6719c4cf2d0e38f6
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1c9e914c45fdfbf7ac364b6d6fa554d43
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffa2e5017ffffffffffffffffffffffffff53c17d3a58000000000000000000000000912756925ac800000000000000000000003edd43bd643c97ffffffffffffffffffff2c68c08c2f0ab2180000000000000000006dabbed6ce151ad6b800000000000000009f67d84f87b5c808bb27fffffffffffffeda158737926e27292491580000000000003c7aac446621bb6c1bee47280000000001d0e77be9215d5176aecb606217fffffffd2f5c8035adf7c12d090e6ffefb27fffffd827b03f5919a9d9c7bc85ee40f1507ffffff7ab4109c89cb3398fc6916b6aa826, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe68000000000000000000000000000000033de7fffffffffffffffffffffffffffffeeca1c7fffffffffffffffffffffffffffa663b19c80000000000000000000000000bf951d053e8000000000000000000000009f2393a6dcec80000000000000000000021d5cfdbf78b347⟩,17,18,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe078 : confirms patch078 z078 indicator .falls=true := by decide +kernel
lemma cell078 : Plane.Sweep system tests (Passed indicator .falls system tests) patch078 patch078 :=
  cell small checked078 rfl rfl probe078
def z079 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2d200000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000477a1027fffffffffffffffffffffffffd23a6baa9b8000000000000000000000001fb8ddaef3c1800000000000000000000014fd42d53a60c57fffffffffffffffffffce291f154a7fa5a680000000000000000012529595dd54b439b0800000000000000028344051196158296f7d7fffffffffffffc8314c5d69bd4d7e35643c7ffffffffffffec4470b9bac90e4d3cc922780000000004e5d9fcb150a9039a739b689b07fffffffb6cd4f6399e5a3f7eb848747a56c7fffffb40e94c753f2dde24102385e8073e18000f16bb1e956883689b5e07c55c81ca486
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1c8da4d05e59b53705571d5271958c06c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000002f5fd77ffffffffffffffffffffffffff5399a21a1800000000000000000000000089d0fc78e0a80000000000000000000000446dd7eb740627ffffffffffffffffffff2e9d40e941439ee80000000000000000006722d868a7bfd923d80000000000000000a265d3a5011f2c785a07fffffffffffffeddbc11366bf9c32d4fd2f800000000000036c2d1bdc2cf6015b58a9fa80000000001d1f44bc8e9c059fc08a0a95137fffffffd34e1f29e0872d6bffd24b51e4647fffffd7cdf4754fc21bc61489a5fe6081367ffffffb697ff8365765a1581a784590c507, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe68000000000000000000000000000000033467fffffffffffffffffffffffffffffefce237fffffffffffffffffffffffffffa622265680000000000000000000000000be5ee2aed3800000000000000000000000a0849296656380000000000000000000021dfccd65887455⟩,83,88,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe079 : confirms patch079 z079 indicator .falls=true := by decide +kernel
lemma cell079 : Plane.Sweep system tests (Passed indicator .falls system tests) patch079 patch079 :=
  cell small checked079 rfl rfl probe079
end PL01.Family.TwoQuery.Slate.Profit.Gamma
