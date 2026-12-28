import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z090 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xbbcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000074b5ea497fffffffffffffffffffffffffa0d0e5620a800000000000000000000000347c0e30a3c17fffffffffffffffffffffff292a0f8530cb7fffffffffffffffffffd19ff4ec54c2af838000000000000000004e3e692a51d04e09c37fffffffffffffffa683a8f730dd6ea68bfb800000000000004f9c2f933b582b26ad42a27fffffffffffd0929b4190e9774e95726e517ffffffffff4f3badf3063a0e876204bcaf1800000005a5b0c645499e453dc7832482e587fffff658c02c820591ac563049c33bfe9e180008a2ce04da594533f79fb29412c559364
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xc30ab4d9ffa98c552f1496fbb994f61a
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000261c54287fffffffffffffffffffffffffdb59695b4a8000000000000000000000001a80529867d17ffffffffffffffffffffff5fac6d008d0667ffffffffffffffffffff7789fdc6ff85f58800000000000000000181ff6b02e878f0cbd7fffffffffffffffddb4fa0ec47e819abb538000000000000028372ef36a52a4386d46297fffffffffffd810bebecf709450b77f41b2800000000013207a915c3dfc4a9b26564cea8000000027cfaadc4a7d7c0013032583c1897fffff88645888b9a949c33ec82ac32be9328000000348d5c1368ee3a7c7c96dafd30af4, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000467fffffffffffffffffffffffffffffffa0938000000000000000000000000000007afb787fffffffffffffffffffffffffff9e7c074c7fffffffffffffffffffffffffad4f8937428000000000000000000000018fe967be6589800000000000000000000318fb8fc73021de⟩,34,63,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe090 : confirms patch090 z090 indicator .neg=true := by decide +kernel
lemma cell090 : Plane.Sweep system tests (Passed indicator .neg system tests) patch090 patch090 :=
  cell small checked090 rfl rfl probe090
def z091 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xbccc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000006f4a05b27fffffffffffffffffffffffffa628b466b68000000000000000000000003082a6a13f0f80000000000000000000000121f29db8bbd87fffffffffffffffffffd1a164bb8f989f8a8000000000000000004ccb62bc78d1d272937fffffffffffffffa8a24b3a085f8b3657db800000000000004d89a6826dcc35ebbb62437fffffffffffd21b748c316ca593870733f77ffffffffff4391a7303fe18448cd8d1d549800000005a38ce1b77ad2786e24df288247a7fffff664096fff0030c14617d1286f58dbb80008992c6a03eb5be6764776fa865653071
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xc1f7bc69cde6f97a294dfc195be671fa
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000024b36e387fffffffffffffffffffffffffdd047be8778000000000000000000000001902cef8fe3c7ffffffffffffffffffffff6fb7ef721628e7ffffffffffffffffffff7191588313a375480000000000000000017ec433797e8ae22ce7fffffffffffffffde4680bcb5392b66097380000000000000277f3f4ec2c987b2d508897fffffffffffd8d2b69279f51c229d90fcd580000000001270b8f3ab641ad820cb1a000d8000000028223909170bc381cef45a2976597fffff88b449295d54cf39b5d87b61c84762800000043136960c9cad1f2c33283ded7434, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000457fffffffffffffffffffffffffffffffa22980000000000000000000000000000078e8857fffffffffffffffffffffffffffa0f9b49d7fffffffffffffffffffffffffabf4404e878000000000000000000000018de66a3cf8a480000000000000000000031a8a82b810e953⟩,36,67,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe091 : confirms patch091 z091 indicator .neg=true := by decide +kernel
lemma cell091 : Plane.Sweep system tests (Passed indicator .neg system tests) patch091 patch091 :=
  cell small checked091 rfl rfl probe091
def z092 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xbdcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000006a0e9f977fffffffffffffffffffffffffab4097ead28000000000000000000000002cc2a35252cf800000000000000000000002f41e5f8302a57fffffffffffffffffffd1b3e427c5a171d58000000000000000004b58acf337a22bc00a7fffffffffffffffaab6c91a8265d64e54b1800000000000004b83b6d0ef529d2ba1b79e7fffffffffffd39a10c2474f7da5135493c57ffffffffff38488dcd966e0f14a6aefe09a800000005a146911d44d67fdbd6fb7eb58f27fffff66f4e49165c3c98fb634e329c11eb2800088f96164184453463a92010ef3087f23
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xc0e6ed294cb03568ce01ab029777f0b3
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000234f7fa97fffffffffffffffffffffffffdea21f3181800000000000000000000000179537c2e2177ffffffffffffffffffffff7ee22c3eaf3587ffffffffffffffffffff6c35777c37cb90980000000000000000017b38bdb94c498a5467fffffffffffffffded9667f83bd8c4435838000000000000026c81969b808dcb0663aa77fffffffffffd99203153a2596af89cacee6800000000011c5d7536273c63331e6d4e7fa80000000286fb66a0a57d9f3f3e818fcf4277fffff8904dc31276c4247c6a66d9074c2207ffffff80d1540fa2fc0463027411d2abfec, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000447fffffffffffffffffffffffffffffffa3bb80000000000000000000000000000076e3527fffffffffffffffffffffffffffa35d7a2e7fffffffffffffffffffffffffaaa8f6cab68000000000000000000000018c079dd11c7480000000000000000000031c1774fc8d3ba0⟩,38,71,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe092 : confirms patch092 z092 indicator .neg=true := by decide +kernel
lemma cell092 : Plane.Sweep system tests (Passed indicator .neg system tests) patch092 patch092 :=
  cell small checked092 rfl rfl probe092
def z093 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xbecc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000650362477fffffffffffffffffffffffffb01ad4056f8000000000000000000000002939519f8765800000000000000000000004a1ddad6d35fb7fffffffffffffffffffd1d6219b915e246980000000000000000049e6caf7fe8aab5db87fffffffffffffffacc1269e5770ef8cc01180000000000000498a23aeb7dc2436bb68bc7fffffffffffd50eae4a9cf7d453eac9087a7ffffffffff2d5dda59163965a34cd6619578000000059edef36fb6a70b36994d86fe0857fffff67a8e74103dae277543e7b1adf7cd680008860b0506b2a07b1a4e42f4069cda09f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xbfd841d3c8b659086a1797d8c350508b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000021f8caa87fffffffffffffffffffffffffe02c176c6f800000000000000000000000163a8cdbeac57ffffffffffffffffffffff8d34b73ee53ec7ffffffffffffffffffff673ab1a5fb656fb800000000000000000177bd6c4b352a06e7d7fffffffffffffffdf6669a30b0a4f53baec8000000000000026180903b439aabcdfac5d7fffffffffffda4d2473b7e40cf65140fc028000000000111a0cd576f68743a3b59363068000000028c09d7e31a5b8744bde020479017fffff89560d5f87f299a41eb4198db22d7c80000005f49a1eb2f6507e63ba27ccc525f8, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000437fffffffffffffffffffffffffffffffa54480000000000000000000000000000074d8b77fffffffffffffffffffffffffffa5d78c027fffffffffffffffffffffffffa95bbaebca80000000000000000000000189dc190ec2ee80000000000000000000031da263bc1df2fa⟩,49,92,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe093 : confirms patch093 z093 indicator .neg=true := by decide +kernel
lemma cell093 : Plane.Sweep system tests (Passed indicator .neg system tests) patch093 patch093 :=
  cell small checked093 rfl rfl probe093
def z094 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xbfcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000006027cf887fffffffffffffffffffffffffb4b9a7d06c80000000000000000000000025e417b7d0218000000000000000000000062d4661e357057fffffffffffffffffffd206debcb86bc7b1800000000000000000487635b51e49931bcd7fffffffffffffffaec16b3d2b66f5b0054280000000000000479cb06e5b4b41ba862e927fffffffffffd6798a5c3a8c6ee2e3148a8d7ffffffffff22cf14d4825329808ec84a2e58000000059c572028c9f427b2147a17b3a377fffff685c9af6b33cd32713e95e0b134c3b800087c8b318469a69091b761dcfd620b684
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xbecbb52ef99432723f940e9284d9f0ca
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000020a773be7fffffffffffffffffffffffffe1a98456a180000000000000000000000014ee74bcca467ffffffffffffffffffffff9ab974ffb88577ffffffffffffffffffff62d0224986195f6800000000000000000173f675395f8e389247fffffffffffffffdff4e79fd9f0706a3ec68000000000000025687cd473b208e633e1817fffffffffffdb05bfd402d7d55cbb23c3ef80000000001073466024c7da5259a409299780000000290c31129b9c8dfcb2707443122b7fffff89a7d82599b9e10cfc98534551b6ae8000000546b14c230436cc66792883fc919d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000427fffffffffffffffffffffffffffffffa6c980000000000000000000000000000072dc747fffffffffffffffffffffffffffa83610887fffffffffffffffffffffffffa81ed4f9af80000000000000000000000187d964f5e4db80000000000000000000031f2b4eb60511da⟩,35,66,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe094 : confirms patch094 z094 indicator .neg=true := by decide +kernel
lemma cell094 : Plane.Sweep system tests (Passed indicator .neg system tests) patch094 patch094 :=
  cell small checked094 rfl rfl probe094
def z095 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xc0cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000005b7b45fe7fffffffffffffffffffffffffb91f4ba30880000000000000000000000022c0745c90d38000000000000000000000079854d0411c387fffffffffffffffffffd244ef82161d971a80000000000000000047075c6bf34afd4ce57fffffffffffffffb0b7a19ae592626b038b8000000000000045bb2098e1f2ea1663da3f7fffffffffffd7dae0ff454c1a62467d62aa7ffffffffff1899d4697dcad926e7a2e9bcc80000000599b027714c755912d581d06981c7fffff690ffbbcd6914f7cf3252aa28c686c80008731696ab30255da069f8cc4978ab382
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xbdc1420b1ffa469ba9a3a05c1b3379cf
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001f5dea327fffffffffffffffffffffffffe318e8b15580000000000000000000000013b1613822367ffffffffffffffffffffffa778e8e98e2b97ffffffffffffffffffff5ee12af341ed9408000000000000000001700070f3391d4e4b67fffffffffffffffe082dc5ed0802b8c965c8000000000000024bb28a847e2c9b3e073837fffffffffffdbbb6ec1035084f50a28e35680000000000fcff4acc34c760151e318144d800000002954bbc0ecb89bc57aa22c935fca7fffff89fa384387be0b4120162c988aef6e8000000066abd2850011e2eb9a6a549a9a77, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000417fffffffffffffffffffffffffffffffa84880000000000000000000000000000070e9727fffffffffffffffffffffffffffaa860bca7fffffffffffffffffffffffffa6ed23fac680000000000000000000000185e18b166b63800000000000000000000320b2342265f496⟩,47,89,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe095 : confirms patch095 z095 indicator .neg=true := by decide +kernel
lemma cell095 : Plane.Sweep system tests (Passed indicator .neg system tests) patch095 patch095 :=
  cell small checked095 rfl rfl probe095
def z096 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xc1cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000056fd06137fffffffffffffffffffffffffbd4def8a258000000000000000000000001fcbfe8ea078800000000000000000000008e4ecb8f969727fffffffffffffffffffd28f3952290ab226800000000000000000459aa543e2d3c75e787fffffffffffffffb2a3d7460a85f555a65d8000000000000043e538000b44232975256a7fffffffffffd932ed0e3e1ead4dfb32cd127ffffffffff0ebbbf1df8e10a7ee817ba20c80000000596eb124de61977ff97859bf5aaf7fffff69c305bf62e0835f4de3e05cc75dbd8000869ad2f2d40d8fa70f437ad8b0be0b35
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xbcb8e34320f026dfc4dc2380411beeed
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001e1f56037fffffffffffffffffffffffffe4783f846c8000000000000000000000001283f4e455447ffffffffffffffffffffffb37ec4ca192137ffffffffffffffffffff5b506a7f98dff8580000000000000000016c051aa0d98fc65717fffffffffffffffe10d4ba89dce8f0565eb8000000000000024128bb3452259d17d027b7fffffffffffdc6dbb205f8f6c2db6e781a680000000000f2d8afa91bb45a8b4fac62ac980000000299dd85c480c99ab0c2d43f1543f7fffff8a4d29432acc0dd2f396859baba9df8000000828a7ed6fcfd96745d53dcc187948, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000407fffffffffffffffffffffffffffffffa9c08000000000000000000000000000006ef7217fffffffffffffffffffffffffffacdbb9aa7fffffffffffffffffffffffffa5bff6779b80000000000000000000000183c41e2f8f17800000000000000000000322371433c3f205⟩,41,78,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe096 : confirms patch096 z096 indicator .neg=true := by decide +kernel
lemma cell096 : Plane.Sweep system tests (Passed indicator .neg system tests) patch096 patch096 :=
  cell small checked096 rfl rfl probe096
def z097 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xc2cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000052ac36657fffffffffffffffffffffffffc147b9f8a48000000000000000000000001d04652bb05280000000000000000000000a14da3a2fd7617fffffffffffffffffffd2e4b22a26755a6380000000000000000044306dd26ec5a659cc7fffffffffffffffb4861c79e6941cf608fb80000000000000421abacf1220daf55ee0177fffffffffffda81e83797ae00d8ec3bc9607ffffffffff05328988f8f5b8592c7239c148000000059408e2cb3d00c73d8d070032f3d7fffff6a75b54afdd2f30c2704ddfeb3437b80008604ef5809c7c59b16cf7dc25bae3061
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xbbb293bc9e4c60cd2ba106519b98aaad
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001ce910a37fffffffffffffffffffffffffe5ca28a5e08000000000000000000000001164730cc82c7ffffffffffffffffffffffbed1a52ef61987ffffffffffffffffffff582c6af216794fa800000000000000000167e4b30df2d606d647fffffffffffffffe196d771003116e6557380000000000000236c4a89df6dfbf0a660347fffffffffffdd1d2f0ad36527c9c3276b8e80000000000e8e45d7a4bdbf9b6874b3c1bd8000000029e44adbc3fe9cc9445968ef045b7fffff8aa0a70bd12d7b37bf56cc468042618000000d386dee32442eb5bc8c79eedd3c9e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003e7fffffffffffffffffffffffffffffffab338000000000000000000000000000006d0d177fffffffffffffffffffffffffffaf24bfa47fffffffffffffffffffffffffa49d57643d80000000000000000000000181ad6f26bcd2800000000000000000000323b9ed2c69ab49⟩,45,86,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe097 : confirms patch097 z097 indicator .neg=true := by decide +kernel
lemma cell097 : Plane.Sweep system tests (Passed indicator .neg system tests) patch097 patch097 :=
  cell small checked097 rfl rfl probe097
def z098 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xc3cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000004e87e7d07fffffffffffffffffffffffffc50ec6aa6c8000000000000000000000001a676e7e625580000000000000000000000b29d2bc33dd867fffffffffffffffffffd3445fcd70f325ff80000000000000000042c90b9ca3a43185a07fffffffffffffffb65e83e459657ad4f1f080000000000000405b6d9a09282c13bc06597fffffffffffdbc80aff9cc76541fdd87ede7fffffffffefbfbf687d02b5dcf82ec7b4c4800000005910a942938715e9f49d99e9d3107fffff6b2806cc2167c6d29183dce92630958000856fbe3e10de9caa455c9f84b5a35828
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xbaae4e680c8314cf6f5be3722a1838d6
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001bb87a857fffffffffffffffffffffffffe7111d835580000000000000000000000010515608bee37ffffffffffffffffffffffc97470fee0d2f7ffffffffffffffffffff5587518a45119fb8000000000000000001637beff2f77cf52747fffffffffffffffe22256d75d91e6f50c4b8000000000000022c5ec5498e5011b9f59b97fffffffffffddca374c333fcc14a3fe186380000000000df4c4cb1698c6c1f19ae623f6800000002a246c71aece787faa06b19390da7fffff8af4ae0f8529b8427997bca2317ccb7ffffffdec96b78831297572a98bea6bffb6, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003d7fffffffffffffffffffffffffffffffaca28000000000000000000000000000006b34647fffffffffffffffffffffffffffb14cb3287fffffffffffffffffffffffffa38ae284c48000000000000000000000017fd05a94a0ee8000000000000000000003253aba18d41f28⟩,49,94,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe098 : confirms patch098 z098 indicator .neg=true := by decide +kernel
lemma cell098 : Plane.Sweep system tests (Passed indicator .neg system tests) patch098 patch098 :=
  cell small checked098 rfl rfl probe098
def z099 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xc4cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000004a8f190a7fffffffffffffffffffffffffc8a525b55f80000000000000000000000017f2f7c321bd80000000000000000000000c2575d96303057fffffffffffffffffffd3ad56fd4b0d942e8000000000000000004164cc92235aa7f3247fffffffffffffffb82d226f150fbfea816c800000000000003ea7156be439059733d9c17fffffffffffdd058cc2a032faca342caa3e7fffffffffef315d6f3d7f4752dde24ea1248000000058df11b05643247986dd1ac8ad537fffff6bd9f6ce450577ad063f1924f05963800084db3f45220a1d83879e1c3b90ba6257
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xb9ac0e40c5ea107bf48303c1f8d377d9
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001a9393317fffffffffffffffffffffffffe848d600768000000000000000000000000f4c52a114ab7ffffffffffffffffffffffd3788e8a4d9507ffffffffffffffffffff532937e2e5750a080000000000000000015f1f3d747ad90c0087fffffffffffffffe2a99364cc0def8beb99800000000000002224aa0121064f184555de7fffffffffffde73f88ea5681d62e379942480000000000d5b743c160b9aa381f441e9f7800000002a66011401a9a838ae6dda4f34027fffff8b4939718ad167e715e87505eb41b07fffffff20af061552d4576f78330995b934, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003c7fffffffffffffffffffffffffffffffae0a800000000000000000000000000000695a0b7fffffffffffffffffffffffffffb37ef1607fffffffffffffffffffffffffa27ba2daa08000000000000000000000017dc2e625e6cc800000000000000000000326b97f82e2c0c2⟩,41,79,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe099 : confirms patch099 z099 indicator .neg=true := by decide +kernel
lemma cell099 : Plane.Sweep system tests (Passed indicator .neg system tests) patch099 patch099 :=
  cell small checked099 rfl rfl probe099
end PL01.Family.TwoQuery.Slate.Profit.Alpha
