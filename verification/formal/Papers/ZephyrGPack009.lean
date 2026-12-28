import Papers.ZephyrGProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Gamma
open PL01.Family.TwoQuery.Slate.Gamma
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z090 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x32a00000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000015dcbb587fffffffffffffffffffffffffd99c0d559a8000000000000000000000000b7aa9caf53380000000000000000000001e24d5bd5a22d17fffffffffffffffffffd854396800d5a52780000000000000000002d63d1f79ecb2a10a80000000000000002b4c567387cdc9e9d99b7fffffffffffffd30e868f49fad5df83aaac7ffffffffffff3edff958ee501acf19e9a6980000000004d305ee0e7a3e9ac61d2aeaea47fffffffc0d915ed37fab32702b8163f9b3a7fffffae3302bb7899001ab9b7fd2a546fdd8000ee074ffdd747ccdbc7c665f977ce4a00
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1bce152c716bdc357b378343e8529173f
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000049479167ffffffffffffffffffffffffff6870a328480000000000000000000000003c51a4e7694800000000000000000000006f334271539ef7ffffffffffffffffffff51676b77316c3f1800000000000000000024eea45f56ca8beda80000000000000000b81ed4c54fa8ce22b1b7ffffffffffffff09a7918c14f0ad5d219137fffffffffffffcbabfb14cf583a447d65ca80000000001d7d8e27a0fec5a9dddb777fa07fffffffd7238a8b63af72bba47da55f5bbe7fffffd420bc27837fe4696b23390756a28c7fffffff1ab682c5ca1c5ad824f326bb17b3, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe2800000000000000000000000000000002c177ffffffffffffffffffffffffffffffa2a257fffffffffffffffffffffffffffa453014980000000000000000000000000b0f5c97d4f800000000000000000000000af06f9edf09e800000000000000000000225337e72a5fa2a⟩,53,57,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe090 : confirms patch090 z090 indicator .falls=true := by decide +kernel
lemma cell090 : Plane.Sweep system tests (Passed indicator .falls system tests) patch090 patch090 :=
  cell small checked090 rfl rfl probe090
def z091 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x33200000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000016c591ea7fffffffffffffffffffffffffdaa7f63ad480000000000000000000000009da15dd75a680000000000000000000001e8f73e39bb1367fffffffffffffffffffd96570e7b99eaf43800000000000000000019d21490f745195d280000000000000002b5be542e74bca4dd81c7fffffffffffffd412838a5076572b9ce86e7ffffffffffff30fd207ec5e3784d8f032a880000000004cfe58d2d0e01956e5d1b149157fffffffc1c05cdef324e263da19f2b993da7fffffadb59c4747f6801add428533efb2cd8000edb54426cccdb8295ce2da6d2cc75ff0
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1bbc3c8572aa78b1350b31b199ef2f5bc
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000004d432a77ffffffffffffffffffffffffff6be4173de800000000000000000000000035e7dccf44880000000000000000000000717e0e0a31a217ffffffffffffffffffff5544e81773e68aa80000000000000000001f8b7be9c353fe3fc80000000000000000b92690984aea5d78abe7ffffffffffffff0de1f87345f03fbfd066e7fffffffffffff7eb725c576b4aa0229f33d80000000001d7e8b4a253e65968d0536393b7fffffffd77d52d0f7515dd8dd42f3436c217fffffd3cf5d1070e0b9eb34ef0c5b47df617fffffff254b90c9e3dc5242cac42cf7be13, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe2800000000000000000000000000000002b667ffffffffffffffffffffffffffffffb075d7fffffffffffffffffffffffffffa43f23ef80000000000000000000000000afba2a1fa3800000000000000000000000b0471e36550e800000000000000000000225e32518a6da8b⟩,13,14,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe091 : confirms patch091 z091 indicator .falls=true := by decide +kernel
lemma cell091 : Plane.Sweep system tests (Passed indicator .falls system tests) patch091 patch091 :=
  cell small checked091 rfl rfl probe091
def z092 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x33a00000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001793a8937fffffffffffffffffffffffffdbbe2801c180000000000000000000000008453ea8eadb80000000000000000000001eea0693ed8ab27fffffffffffffffffffda7a1f6b2eda7c61800000000000000000006c9d6af6e8c1b5c580000000000000002b63025323eaa37f9e8d7fffffffffffffd516c46ae19dac80c057007ffffffffffff236b92a0b38711be661f54b80000000004cc8e43771f5ba2e5d0e8cc6a67fffffffc2a708939b6a92168fffb7eb6e1a7fffffad3a03c774fe1f5cb587a0aa1c2b348000ed62bbd0623184880cd43639da32d57e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1baa53ea37d757f493e388361a3983ba1
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000050dcdda7ffffffffffffffffffffffffff6f84c601180000000000000000000000002fa4672a52e80000000000000000000000738a5847640437ffffffffffffffffffff5935a01adf6a1cf80000000000000000001a46f0f8b0a10c50a80000000000000000ba0a06e2e53ba3af1697ffffffffffffff1221b16cee88816c564cd7fffffffffffff3306ddf344533f6eaa0bf580000000001d7e6d72222f58b843ab31873c7fffffffd7d72ded65caec7b76c9be0105327fffffd37eb1928db9569f033b1ffe2714ce8000000088054280c5a42e1015734f32f45c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe1800000000000000000000000000000002ab37ffffffffffffffffffffffffffffffbe1377fffffffffffffffffffffffffffa42ed0d180000000000000000000000000ae7ce19ce2800000000000000000000000b18346bd543d800000000000000000000226940a6b7f4e8f⟩,51,55,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe092 : confirms patch092 z092 indicator .falls=true := by decide +kernel
lemma cell092 : Plane.Sweep system tests (Passed indicator .falls system tests) patch092 patch092 :=
  cell small checked092 rfl rfl probe092
def z093 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x34200000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001847b4b57fffffffffffffffffffffffffdcdd65dc9680000000000000000000000006bc8e78d03180000000000000000000001f35054c5accac7fffffffffffffffffffdb91b6a1d52348bc7fffffffffffffffffff44cb013efe22521080000000000000002b61ea27d240b82b51247fffffffffffffd61b173bb42d2091232f057ffffffffffff162b5d1eaa7a0c5b54d093d80000000004c901563892c4ffc665405df197fffffffc38d0ede073ad8e69089e1e002a27fffffacc037fb4e361c80835680f9566f4a8000ed0fb8c7ed2a50d5b0fe2b7415662548
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1b985be83309a41a9ee4a0759d9ae4983
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000005416d1a7ffffffffffffffffffffffffff734e2a0e780000000000000000000000002989146332a800000000000000000000007559afae0c3517ffffffffffffffffffff5d37688cfb5b811800000000000000000015218c3faac3dac4380000000000000000baca1b262e17ec237787ffffffffffffff1665e2163c7e1f3cb6f9b7ffffffffffffee89bcea9b83116be923e6480000000001d7d3ae62cacf5c60cf4090dff7fffffffd831199d74538f47421b2f4332407fffffd32eb9b929ea73b83e6b8d01dd0136800000035c1289689942a1456c1a1dd464f9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe18000000000000000000000000000000029ff7ffffffffffffffffffffffffffffffcb7b07fffffffffffffffffffffffffffa421fc6980000000000000000000000000ad3de63146800000000000000000000000b2bb5927f01a800000000000000000000227462b89df70b7⟩,25,27,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe093 : confirms patch093 z093 indicator .falls=true := by decide +kernel
lemma cell093 : Plane.Sweep system tests (Passed indicator .falls system tests) patch093 patch093 :=
  cell small checked093 rfl rfl probe093
def z094 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x34a00000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000018e27a087fffffffffffffffffffffffffde047bd5cc8000000000000000000000000540622bd0fa80000000000000000000001f70eb6e703f2d7fffffffffffffffffffdcabac8073efde0f7ffffffffffffffffffe25bf2670042e23fb80000000000000002b58d9e782066d22b88b7fffffffffffffd71f4b748ca3511993cc777ffffffffffff093c7df4e7c623d4b03b4e180000000004c5400ad3df0f646640b4636467fffffffc47265ce0e53981f0fab5b9588277fffffac48378e04d22ec8869bd938662a3b8000ecbc3cd978a4ee0067b7a28be711833e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1b86550b99118de2853c854f98571fbc2
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000056f15a67ffffffffffffffffffffffffff773ed7bbb80000000000000000000000002396e906ab78000000000000000000000076eaffbd137127ffffffffffffffffffff614b655f97ba1538000000000000000000101bc7f933235f0af80000000000000000bb63bb9785d0241f0b37ffffffffffffff1ab18fe70e80a44dcb6667ffffffffffffe9f9535d5666fe3b165cbeb80000000001d7a964a98644d63691cdbbca57fffffffd88adac82979e216b5678c1b0f537fffffd2df7590a02604b83cc273b03a94e080000000919203a8e4f2f2a9aec1e7e70fea, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe180000000000000000000000000000000294a7ffffffffffffffffffffffffffffffd8a5a7fffffffffffffffffffffffffffa4184c7480000000000000000000000000ac03b6a666800000000000000000000000b3f4abf3d419800000000000000000000227f98530166318⟩,86,93,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe094 : confirms patch094 z094 indicator .falls=true := by decide +kernel
lemma cell094 : Plane.Sweep system tests (Passed indicator .falls system tests) patch094 patch094 :=
  cell small checked094 rfl rfl probe094
def z095 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x35200000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001964c8f67fffffffffffffffffffffffffdf323f724780000000000000000000000003d10998a16f80000000000000000000001f9e37baeea2b27fffffffffffffffffffddc77b61ced07b127ffffffffffffffffffd0f8ab63c3bec7bbe80000000000000002b480f3d8c3a2e2f191b7fffffffffffffd82331fdb414fba5313a4d7fffffffffffefc9ee42e95d54b65ca315ed80000000004c14ba6856377fc40b40754d2e7fffffffc55703b08845d3dcfb35d817a8677fffffabd2011726b68d5677f0771d0cbf0c8000ec6849cfb0e38e4258ce6503be30d9a7
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1b743fdf5bb558c0e9b03de7b8ff5076e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000059752fa7ffffffffffffffffffffffffff7b498736680000000000000000000000001dd122b619b800000000000000000000007848163e0fa217ffffffffffffffffffff6565c6dc18a32d480000000000000000000b36001beb7d1d6d780000000000000000bbe3c114b3971b60daa7ffffffffffffff1ef85a9c31332eb17faf37ffffffffffffe57965b175350b27a191bfe80000000001d77b1538884e8e74f3c7d4bee7fffffffd8e51a6c7a94aaa54dffc21d3ff47fffffd290e4f14a87bc4c43b1b3cb01a8a98000000dc6a8639b09d8e0450138475fe723, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe18000000000000000000000000000000028957ffffffffffffffffffffffffffffffe5a747fffffffffffffffffffffffffffa412a25280000000000000000000000000aabaa72957800000000000000000000000b51ec8ad430b800000000000000000000228ae1641844db2⟩,12,13,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe095 : confirms patch095 z095 indicator .falls=true := by decide +kernel
lemma cell095 : Plane.Sweep system tests (Passed indicator .falls system tests) patch095 patch095 :=
  cell small checked095 rfl rfl probe095
def z096 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x35a00000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000019cf7cfe7fffffffffffffffffffffffffe065903ffc800000000000000000000000026ec7f9638880000000000000000000001fbd6bd18ee61f7fffffffffffffffffffdee4a222ba0ff3807ffffffffffffffffffc023a71230c6e459a80000000000000002b2fc83cd77e37bedfd57fffffffffffffd9269d32bcb4fdc110b5ca7fffffffffffef052705969272d3e2f106de80000000004bd256e288a4c8641d46e2f9c57fffffffc63adf0f3fc54cd5a30dcae770f47fffffab5d931b186cbbf63fc391b6762b8a8000ec13e173d01772259e63de2e3ebf6770
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1b621ced2435d1cd3a03a9d01a0a60f13
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000005b97fbf7ffffffffffffffffffffffffff7f7c1d3c0800000000000000000000000018360bb8d13800000000000000000000007961aaf5983997ffffffffffffffffffff699840ad6a3f1898000000000000000000067141d9aa60c9e8e80000000000000000bc324ad69cd1cb96a9f7ffffffffffffff2350f082311dc7c2564af7ffffffffffffe116772df928aedf6f9bec480000000001d722688522ab84b990903269a7fffffffd93e6edb3bf3e7e2aa1b13e1f59a7fffffd243083aab9a75f01a8e93ae2170677ffffffe7246a3fdb8f7455fe9469ea7681c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe18000000000000000000000000000000027de7fffffffffffffffffffffffffffffff255e7fffffffffffffffffffffffffffa40efbac80000000000000000000000000a98b521c33800000000000000000000000b65bc8558c3380000000000000000000022963d6e2bcc3c4⟩,83,90,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe096 : confirms patch096 z096 indicator .falls=true := by decide +kernel
lemma cell096 : Plane.Sweep system tests (Passed indicator .falls system tests) patch096 patch096 :=
  cell small checked096 rfl rfl probe096
def z097 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x36200000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001a237b287fffffffffffffffffffffffffe19d58518f8000000000000000000000000119d45cc3b880000000000000000000001fcf0bb51592967fffffffffffffffffffe002a439c07445cd7ffffffffffffffffffafdd720e30735d16280000000000000002b10434398d558d3fc5b7fffffffffffffda2960e499e8d10dfbeb4b7fffffffffffee456f4f9ff57add96e9303d80000000004b8cea5febb99e3d9c4adc50317fffffffc71deeb0db1a0dd140373971c5667fffffaaeaec0b8ef40a8f86800da9106fbd8000ebbf058d8b7479fdf90c7b3bc22e0cb0
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1b4fecbd4e195b82e87b35e9bf667d13c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000005d6821f7ffffffffffffffffffffffffff83c278c2c800000000000000000000000012c985d739c800000000000000000000007a487ea91621b7ffffffffffffffffffff6dcf62b24f8ae0f800000000000000000001cd5b39929f33b7e80000000000000000bc662204f98fbc836017ffffffffffffff27a5bb496c970f0d4d53c7ffffffffffffdcc5995f0c0e606fbc2a71280000000001d6c1eb79f698b403dafbede587fffffffd99811a45d1c0e486ae7564d6c217fffffd1f5def52929336f79ffa7670793107ffffffa00c3c5a88d5029ab30f2bb9ef7d1, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe18000000000000000000000000000000027287fffffffffffffffffffffffffffffffed647fffffffffffffffffffffffffffa40f04ca80000000000000000000000000a851d972bd800000000000000000000000b78d80b2854b80000000000000000000022a1ac9207a1f34⟩,35,38,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe097 : confirms patch097 z097 indicator .falls=true := by decide +kernel
lemma cell097 : Plane.Sweep system tests (Passed indicator .falls system tests) patch097 patch097 :=
  cell small checked097 rfl rfl probe097
def z098 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x36a00000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001a61b0817fffffffffffffffffffffffffe2d88ca7997fffffffffffffffffffffffffd25a1bfff780000000000000000000001fd39d53ea92c77fffffffffffffffffffe12109ca81dcba837ffffffffffffffffffa0265bd97e2fe7fb480000000000000002ae9bee015eba8db8dae7fffffffffffffdb2b525b11e3bdee2b20787fffffffffffed8ac3700cb80a426fc6d01080000000004b44891782282cfe0815c6773d7fffffffc8002998ba0b30ced8886003ba107fffffaa7a0a4809586254861efe8f4a70288000eb69b7e300be6cc9f5cf0ac4f5e361fb
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1b3dafd6e23cade167932ce037bc352f2
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000005ee92457ffffffffffffffffffffffffff8818b993c80000000000000000000000000d8c033437f800000000000000000000007afed5c8f18bf7ffffffffffffffffffff720948e99a170a07fffffffffffffffffffd4a14376ac093c5480000000000000000bc80bfd4afdca7fb36e7ffffffffffffff2bf5ddab0a03f1dc215eb7ffffffffffffd8862ba1775839ca0ae2d6780000000001d65abfa1304c1dbbc2fe2315f7fffffffd9f20bf86a5490321bb669f74ef97fffffd1a969404c0a5cb12c09b1f68a422d800000017aa5cbc0e47ce88a05ce30f1d98d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe180000000000000000000000000000000267180000000000000000000000000000000b2987fffffffffffffffffffffffffffa412c49280000000000000000000000000a70d65e757800000000000000000000000b8b2edea3ce680000000000000000000022ad2e78d76aed2⟩,80,87,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe098 : confirms patch098 z098 indicator .falls=true := by decide +kernel
lemma cell098 : Plane.Sweep system tests (Passed indicator .falls system tests) patch098 patch098 :=
  cell small checked098 rfl rfl probe098
def z099 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x37200000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001a8b10a97fffffffffffffffffffffffffe4162d88307ffffffffffffffffffffffffe98795512ad80000000000000000000001fcba8156296407fffffffffffffffffffe23f5fb4f436379c7ffffffffffffffffff90fe79362d8a3cf0280000000000000002abc79b66d28a59e77227fffffffffffffdc2c48558edf3a6aa1d99e7fffffffffffecd51ee3f5ce3b85f1e8603280000000004af9472fe470d61a7ccdc68c147fffffffc8e18706c99a89e991e23e0d00597fffffaa0aec1e49faaabd13d46832c17bb58000eb13fa38a44fb05fada19ef50799823d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1b2b66bf922860a4f07827dac2e2f32e8
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000006016af47ffffffffffffffffffffffffff8c8415e3b8000000000000000000000000087db8f817e800000000000000000000007b7d1bb113b807ffffffffffffffffffff764e0c722f204347fffffffffffffffffff8e8d83a00d64e0ba80000000000000000bc758f870f953195a567ffffffffffffff304c9f85c95e9c12457b77ffffffffffffd45fa0206f39b59ede67c5380000000001d5d858616b57ee7efe651803b7fffffffda4b90d93592d78b8582d0dd20667fffffd15da6ee1b20f7652ff4764a5823777ffffffcaa93a74bbef5a581d054f66151e0, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe18000000000000000000000000000000025ba8000000000000000000000000000000173867fffffffffffffffffffffffffffa4190ce080000000000000000000000000a5d3f37a7f800000000000000000000000b9defc61256180000000000000000000022b8c301911311e⟩,45,49,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe099 : confirms patch099 z099 indicator .falls=true := by decide +kernel
lemma cell099 : Plane.Sweep system tests (Passed indicator .falls system tests) patch099 patch099 :=
  cell small checked099 rfl rfl probe099
end PL01.Family.TwoQuery.Slate.Profit.Gamma
