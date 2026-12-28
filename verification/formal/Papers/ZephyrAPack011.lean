import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z110 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xcfcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000028cf4b637fffffffffffffffffffffffffe5a8520081800000000000000000000000055334aec964800000000000000000000011f278035eb0867fffffffffffffffffffd9c080f7bf7cab02800000000000000000332381148cb2cbac657fffffffffffffffc9a61f05791333d00a24800000000000002e7aeb303c01f18e1787f97fffffffffffe8aa119152e0585d0c4b52ab7fffffffffea3b2ec762a5b5669b5646e41f80000000565d11ea4b3b04c797ade10173467fffff7362b7ea094b6e445063072fa31c8b80007ea73faf39ec4deffeec9209b546ad3a
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xaf133244da156ccc1bad3b49d6cc949b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000103d1acd7ffffffffffffffffffffffffff2ba6f1c0f80000000000000000000000006e8e6b1258e800000000000000000000001f6ad136c67077ffffffffffffffffffff4be0b1d73d1e90780000000000000000012b77392059b7b93027fffffffffffffffe80f029c5465e29ac85c800000000000001be1ef77998032722a4f0d7fffffffffffe50f1cd32a8aabb498c927398000000000076bdb856c2cd3fd9de0af34f2800000002cb849e69c6aab4e646b72f654db7fffff8f091cee90ba1560406bd9a86bea7c800000002402014130345978bd40d393e79f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000317fffffffffffffffffffffffffffffffbc1580000000000000000000000000000056a7bd7fffffffffffffffffffffffffffc95c55857fffffffffffffffffffffffff9903b15387800000000000000000000001672f5b6e5c65800000000000000000000336a4cfa397e61c⟩,47,95,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe110 : confirms patch110 z110 indicator .neg=true := by decide +kernel
lemma cell110 : Plane.Sweep system tests (Passed indicator .neg system tests) patch110 patch110 :=
  cell small checked110 rfl rfl probe110
def z111 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xd0cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000268651997fffffffffffffffffffffffffe78436cd43800000000000000000000000043bc2c1bb1e8000000000000000000000122231ce6a39767fffffffffffffffffffda62e623a0430c7480000000000000000031f40d92b3e1ff5d897fffffffffffffffcb07ee82e2af386d0346800000000000002d38f97eea240df654b7697fffffffffffe98f4fd8838120dbec38b8247fffffffffe9dfa3a2c7c2a453f79e732bd380000000561b3940ace457ffd6c3bd29327b7fffff740f3062f9a032fcfb59c352854e0a80007e1af8ae59e702518d2f53f165ae2eb8
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xae27b8922760f16ebe723cc7db692727
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000f7df1147ffffffffffffffffffffffffff3721eecf8800000000000000000000000065c53c9b77c8000000000000000000000023d38c186bf937ffffffffffffffffffff4c7c3c0552b7106800000000000000000126ab2f5f8bed386f97fffffffffffffffe881d1a9465835061a13800000000000001b5f69fcef8b98bd431c007fffffffffffe599eef61639c0b507d575b4800000000006ef4e47ffcf25d9e300f664f2800000002ce45210b38af8de5281c6b110ca7fffff8f62b92449ff7ce654fcb2f42be81080000003418c238c641b715efde3b9da8504, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000307fffffffffffffffffffffffffffffffbd3d80000000000000000000000000000055178b7fffffffffffffffffffffffffffcb2ab4737fffffffffffffffffffffffff985618d18480000000000000000000000165183ca4d1c48000000000000000000003380af85f2ba9d1⟩,33,67,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe111 : confirms patch111 z111 indicator .neg=true := by decide +kernel
lemma cell111 : Plane.Sweep system tests (Passed indicator .neg system tests) patch111 patch111 :=
  cell small checked111 rfl rfl probe111
def z112 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xd1cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000002459a79c7fffffffffffffffffffffffffe9455ae54880000000000000000000000003382f4e2a53800000000000000000000012476573cc61ab7fffffffffffffffffffdb06c8e6f83b007480000000000000000030c9b36fbbafe073e27fffffffffffffffcc6183a99737eecef5da800000000000002bff39e9aba8541f7938e77fffffffffffea6e58f9159547ff9015429a7fffffffffe987a0ff53917a80ba7357834d8000000055d8534897998e400592ace4d9bf7fffff74bb241b84022094aa1c15031935cf80007d8f5de3bf81463c643f9f35ecca0dfd
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xad3e06c2d61af44ca5c5686f969eb0dc
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000ec544317ffffffffffffffffffffffffff42212083480000000000000000000000005d715782f1e8000000000000000000000027e0fc7bfeed37ffffffffffffffffffff4d4e3ac29c4459f800000000000000000121cc3c1dfff9791bc7fffffffffffffffe8f454030c43987a96e8800000000000001ade16910a7ddd41b8a47f7fffffffffffe622598404c75f95a18879cc80000000000676b94bc96f881dfec2323fdb800000002d0c7cde30ffa608751997bbd0dd7fffff8fbcaa8d5b394d74ca0c95997a42d47ffffffaddbbfa4eeaf860042e674063630f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000002f7fffffffffffffffffffffffffffffffbe5f80000000000000000000000000000053936e7fffffffffffffffffffffffffffcce58e127fffffffffffffffffffffffff97b0d3da3c8000000000000000000000016321cca3aaa78000000000000000000003396f12ed3d1b46⟩,26,53,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe112 : confirms patch112 z112 indicator .neg=true := by decide +kernel
lemma cell112 : Plane.Sweep system tests (Passed indicator .neg system tests) patch112 patch112 :=
  cell small checked112 rfl rfl probe112
def z113 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xd2cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000022482e707fffffffffffffffffffffffffeaed0b465680000000000000000000000002475b401ba680000000000000000000001262d3fcf3c6577fffffffffffffffffffdbabcdf787e5418a8000000000000000002fa47d26b0adb593c67fffffffffffffffcdb30251877af9099ed7800000000000002acd7b7ddb7737d0cf03677fffffffffffeb475572dd444ebb20958f247fffffffffe9330e59bcd4c91ea8dd1061ac8000000055946a76a1611edc6144069907687fffff756691038c5af1bf05958056ad8b4a80007d046ec9a089040f405b4c4d633e02eb
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xac56186e25ff2cc3eb3f047d229d1254
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000e14da127ffffffffffffffffffffffffff4c954309f80000000000000000000000005591293bcec800000000000000000000002ba5a74d9fef27ffffffffffffffffffff4e35e77801f706780000000000000000011d061f8ce8867bdb47fffffffffffffffe9637cb51793a9fc9e6c800000000000001a6045deaf8e01634f6a6e7fffffffffffe6a896f00d2bdb72886c67cf800000000005fe67f91fe34aafe77126005e800000002d3567fed29fe5811c1199a6d9a77fffff9016edfa6b85b4f40f8fec9f3fafc27ffffffec5a9a9f5dc320f4fbb718451a2df, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000002e7fffffffffffffffffffffffffffffffbf7d800000000000000000000000000000520e407fffffffffffffffffffffffffffcea519ed7fffffffffffffffffffffffff9711a2d7d78000000000000000000000016108c25263a880000000000000000000033ad11ee1ab6e0a⟩,21,43,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe113 : confirms patch113 z113 indicator .neg=true := by decide +kernel
lemma cell113 : Plane.Sweep system tests (Passed indicator .neg system tests) patch113 patch113 :=
  cell small checked113 rfl rfl probe113
def z114 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xd3cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000002050cd3c7fffffffffffffffffffffffffec7c879ec280000000000000000000000001683589029d8000000000000000000000127533831c614b7fffffffffffffffffffdc51a0a2c299d7908000000000000000002e847272eddcc5d3f67fffffffffffffffcefc8e9243ecef04377c8000000000000029a38e20ac9bb3074d1d5c7fffffffffffec1a6cd30c7996d47b0642727fffffffffe8e1d3ced2f38661364e6393a580000000554f88f6c77d61d0297192729f777fffff7611751f96d79dd0cd7dd0a4bbde4a80007c7a2ad82d0c4aefd0b308d724fdc344
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xab6fe936722b4d0458cf36b44d5add42
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000d6bc0587ffffffffffffffffffffffffff568b4a83880000000000000000000000004e1daea9936800000000000000000000002f210522bdc4b7ffffffffffffffffffff4f3b14612b859898000000000000000001184ae5a74b1f2b64a7fffffffffffffffe9d06302b5b88dcdb5678000000000000019e514a066f9a512fc5a1d7fffffffffffe72ca8493e0c209b5e83d17f800000000005879561418f9bfcf687a29c72800000002d5d80a957194f0e37e2e673916f7fffff907180054182e528c3ffcf0955313080000006c92232da5f8395eba3bbf0346497, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000002d7fffffffffffffffffffffffffffffffc097800000000000000000000000000000508c687fffffffffffffffffffffffffffd060f0577fffffffffffffffffffffffff96796967018000000000000000000000015ee46cf70e7980000000000000000000033c311dd84dba35⟩,35,72,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe114 : confirms patch114 z114 indicator .neg=true := by decide +kernel
lemma cell114 : Plane.Sweep system tests (Passed indicator .neg system tests) patch114 patch114 :=
  cell small checked114 rfl rfl probe114
def z115 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xd4cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001e7271bc7fffffffffffffffffffffffffedf50299d48000000000000000000000000099ba8ef7558000000000000000000000127f2fb8af2dc57fffffffffffffffffffdcf7f26dcb2cb3398000000000000000002d69988356ff6b02337fffffffffffffffd03e4cb073da95f1744880000000000000288142906fb3798429650e7fffffffffffece7c5b86d78fd29126c88667fffffffffe893da17bbe3280b70ecf0b5f1800000005509b8ae490f21769ba6f2aabfed7fffff76bbce883893541e0847590cc57abf80007bf09185a3b1986a136611dd109f4b9a
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xaa8b74c928e143676642d66f102bb6ae
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000cc8254f7ffffffffffffffffffffffffff6017f217e800000000000000000000000047109a8af3580000000000000000000000324908ea2f8547ffffffffffffffffffff5076d6439188bde800000000000000000113750b5d08279f7f87fffffffffffffffea3dc5a134b65be30fa480000000000000196a69cec914ca17f99f5d7fffffffffffe7ae4960d3286be613955ef080000000000515b9fcdb61b82672362a5f1e800000002d80821f2350d39a58ea619f8be17fffff90cc5dc46c855a539024248ce138487ffffffc3b1fc150b197b468786d9a92ced6, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000002d7fffffffffffffffffffffffffffffffc1ab8000000000000000000000000000004f1a5c7fffffffffffffffffffffffffffd202f2917fffffffffffffffffffffffff95e8f490228000000000000000000000015cf4c07ff93d80000000000000000000033d8f0e434282ee⟩,46,95,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe115 : confirms patch115 z115 indicator .neg=true := by decide +kernel
lemma cell115 : Plane.Sweep system tests (Passed indicator .neg system tests) patch115 patch115 :=
  cell small checked115 rfl rfl probe115
def z116 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xd5cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001cac10937fffffffffffffffffffffffffef57a230c57fffffffffffffffffffffffffdaf39f4ea5800000000000000000000012816a6d0aa8a47fffffffffffffffffffdd9e7aba2bad8c608000000000000000002c53f22aa5dd40dcfe7fffffffffffffffd178610ca8de8e6fe43d8000000000000027666a656d495ea1d31a697fffffffffffedaf85d7a2bf87d22ab9c94c7fffffffffe8490a8643075b05026e2baca88000000054c3033d768b55b3bd867d69aca07fffff77659b698bec872a3476d62ad174aa80007b67a2466582a3efc7491a477aaec92d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xa9a8b6dec23779d59e10ac22b4f9069d
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000c2bdf017ffffffffffffffffffffffffff692bc24c78000000000000000000000000406740c3126800000000000000000000003532be4ed4e4e7ffffffffffffffffffff51c47f69ae4887580000000000000000010eb5810a353bd2e477fffffffffffffffeaa83c382b4267d2b2df8000000000000018f2d01e8375e744ea74f27fffffffffffe82dddad6e5a9c68fb51c9a6800000000004a47c80f6edd1a306da3ff65f800000002da3c1f035ec13747cd2f5be77117fffff912783e8395da06c78ff0da021db807ffffffb10f7cc67cf457acb87a5d2b6ede1, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000002c7fffffffffffffffffffffffffffffffc2ba8000000000000000000000000000004da8987fffffffffffffffffffffffffffd3a6c0767fffffffffffffffffffffffff955eccbed38000000000000000000000015aeaf993b1be80000000000000000000033eeaf1fb269bb3⟩,27,56,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe116 : confirms patch116 z116 indicator .neg=true := by decide +kernel
lemma cell116 : Plane.Sweep system tests (Passed indicator .neg system tests) patch116 patch116 :=
  cell small checked116 rfl rfl probe116
def z117 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xd6cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001afca5967ffffffffffffffffffffffffff0a57fff567fffffffffffffffffffffffff2af664c1c28000000000000000000000127c7c0ad6ee167fffffffffffffffffffde44f66f168dd1428000000000000000002b43800cef8ba5fa9a7fffffffffffffffd2aaf0137aa2c34f61ed800000000000002652d8125d071c599802697fffffffffffee71d1ff6a2cbe066ace3c437fffffffffe8014f013918743bb14d9a225380000000547b720176370511d316b6c2a4b07fffff780eda02a86de0f1530f3378e92b7580007adf5c8d092d4b2be968f44ac9d712da
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xa8c7ab3ab5c637ae3f0ba87bcfd12c1c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000b9651c17ffffffffffffffffffffffffff71cf7fb0d80000000000000000000000003a1c4f155698000000000000000000000037dee2348556e7ffffffffffffffffffff5327e65a0e2e91980000000000000000010a047e482df7224fb7fffffffffffffffeb10683d7320e02dfd2780000000000000187dc34453d1fc9f57df1e7fffffffffffe8ab6506682a3d6efdf3c6058000000000043494f1c377f9c776475f1c69800000002dc6565deaa96ee3f6d75838a8797fffff9182ef81624c807078f744461f68797ffffffe70d55438bcb4219cdbff8b57facf, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000002b7fffffffffffffffffffffffffffffffc3c68000000000000000000000000000004c39b87fffffffffffffffffffffffffffd547815a7fffffffffffffffffffffffff94db47678380000000000000000000000158d4e4553e1d80000000000000000000034044c879adb6a8⟩,12,25,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe117 : confirms patch117 z117 indicator .neg=true := by decide +kernel
lemma cell117 : Plane.Sweep system tests (Passed indicator .neg system tests) patch117 patch117 :=
  cell small checked117 rfl rfl probe117
def z118 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xd7cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000196333f87ffffffffffffffffffffffffff1dfa99b507ffffffffffffffffffffffffe88e461491d80000000000000000000001270f41109c9b87fffffffffffffffffffdeeb27a700b7a2e88000000000000000002a3840ca854310cf707fffffffffffffffd3d61e2ed7f2f722ed808000000000000025465ee48136d5bb18a5847fffffffffffef2ece1ce197baf27f0685c07fffffffffe7bc9200e519f727b3881a8b478000000054330e15fddc6fe6cd7c4de1285d7fffff78b788a51e355fb51ac954b4759f4d80007a57bfca6dbe282a86b6d102329e914c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xa7e84dab6f60ad6ed81bfcfb483e7149
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000b07417d7ffffffffffffffffffffffffff7a08163448000000000000000000000000342b098e6e2800000000000000000000003a5124d04476a7ffffffffffffffffffff549ec71c7e5665580000000000000000010562e1d031089f0227fffffffffffffffeb764ca20f97801e3bce80000000000000180b36ec181a1c06022bb27fffffffffffe926ef9ff6ce37e5692f5479800000000003c5f22c87d15535856de91d1c800000002de84d111ff1fe0a1afbed434c297fffff91de9d640db00ddf75dfb8fb311163800000069921d9d360c1940e22a359975ce9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000002a7fffffffffffffffffffffffffffffffc4cd8000000000000000000000000000004acd847fffffffffffffffffffffffffffd6e55d647fffffffffffffffffffffffff945e7ecd4880000000000000000000000156b1f1cd89058000000000000000000003419c936d3a3b7f⟩,43,90,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe118 : confirms patch118 z118 indicator .neg=true := by decide +kernel
lemma cell118 : Plane.Sweep system tests (Passed indicator .neg system tests) patch118 patch118 :=
  cell small checked118 rfl rfl probe118
def z119 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xd8cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000017dec67a7ffffffffffffffffffffffffff30720ee177ffffffffffffffffffffffffdf3ea6bc5ae8000000000000000000000125f5986c047f67fffffffffffffffffffdf90d561656d9aec8000000000000000002932312852cb3ecce97fffffffffffffffd4fa0fb87b194992aec2800000000000002440d3036d9daef6ba3aad7fffffffffffefe69d3fcb174ea4cbe9d0a97fffffffffe77abe8b866363cacdf1a49e498000000053e9e05701ecbac6026e5900eca77fffff795fa5b474c4411690994082a91c97800079d0cb6dccd844c7c135badd2073c20f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xa70a9a0a42e799c66bc689be7497d106
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000a7e095e7ffffffffffffffffffffffffff81ddef36c80000000000000000000000002e8f568b9e1800000000000000000000003c88542e27a947ffffffffffffffffffff562f7b5167de6d4800000000000000000100c5df7f1eb12b71e7fffffffffffffffebdabcf05109d16fc83d80000000000000179a885a06e62b4c5799af7fffffffffffe9a065efb40f3418780fbf6980000000000359a5e115d8c75acd504d7c24800000002e0858d3e9cd3ff2bbc87995ea837fffff923a8a973b6586419dfde0b403665a8000000c6c1c908ad567d80c4320dbf3e183, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000297fffffffffffffffffffffffffffffffc5cf8000000000000000000000000000004967dd7fffffffffffffffffffffffffffd879a8b57fffffffffffffffffffffffff93e8549afb80000000000000000000000154962a051188800000000000000000000342f253752b7017⟩,39,82,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe119 : confirms patch119 z119 indicator .neg=true := by decide +kernel
lemma cell119 : Plane.Sweep system tests (Passed indicator .neg system tests) patch119 patch119 :=
  cell small checked119 rfl rfl probe119
end PL01.Family.TwoQuery.Slate.Profit.Alpha
