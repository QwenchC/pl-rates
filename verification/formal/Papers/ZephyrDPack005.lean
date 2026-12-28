import Papers.ZephyrDProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Delta
open PL01.Family.TwoQuery.Slate.Delta
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z050 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x19000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffa6c2c98680000000000000000000000000331a5dfe3c800000000000000000000000383aa31169917fffffffffffffffffffffb92a617a3d3e377fffffffffffffffffffebbe99ae01b14a7f8000000000000000004cb4fb259b6c62773f7ffffffffffffffff0a3cf9a101d817c47a17fffffffffffffb72b8eae1c7a345ace36b280000000000034cda04e7d7d2bbea24d9bc680000000003ee53441f4c143934b1a5fcaef7fffffff94224b2fd1fef3256280461f47627fffffd0b6e03f235485347bfbade2add6378000fb408648df28b78472d4c5436ac2aad5
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ed5ae5520108b758cb26ab2b8dd4aca5
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffeb80545a800000000000000000000000000cf30932688000000000000000000000000ce9c4c835957fffffffffffffffffffffedd8a3719c109a7ffffffffffffffffffffbe52f8abbc2e8e2800000000000000000148c7dba3263c141a67ffffffffffffffffa32e5af3cf8843daef37fffffffffffffeace3e03ac759b0a29efd780000000000013d08e42d948880df1eba60c800000000015af258c1cb67beede1eb313ab7fffffffc6d558ac75313a765398a80188e87fffffe7ea246952c59cd24c70fb1cedf87b7fffffff0f50d4d08988d03d299918fdaa5c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff800000000000000000000000000000000011800000000000000000000000000000003a707fffffffffffffffffffffffffffffc1cce17fffffffffffffffffffffffffffbe63902480000000000000000000000000e913bd8ca980000000000000000000000060537862a050800000000000000000000209957d71c72100⟩,53,54,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe050 : confirms patch050 z050 indicator .pos=true := by decide +kernel
lemma cell050 : Plane.Sweep system tests (Passed indicator .pos system tests) patch050 patch050 :=
  cell small checked050 rfl rfl probe050
def z051 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x19800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffa63051ac800000000000000000000000002ee7c1d4a18000000000000000000000003a55b50b425c7fffffffffffffffffffffbb6759adf48f987fffffffffffffffffffe94b19ad264f8bfa8000000000000000004c09148508a86c75217ffffffffffffffff2ba74414972a9d8365b7fffffffffffffb6d5abd35f1f8d9197b08980000000000033609e281fd7e79a7e8698e080000000003fb5914e05f542710b4877336f7fffffff94e034c52d28b689a24f17c01fc47fffffcfdfe256e9bf53e70873d6b7bb538d8000fb10d18a8334dccaf7608ee578fcff8d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1eca31f1587cf0be2005fed18c12bb805
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffeb50d844800000000000000000000000000bfcaeede68000000000000000000000000d73d609cb157fffffffffffffffffffffee5b5747e52ba07ffffffffffffffffffffb43c0d21152ee19800000000000000000146a6848b1fedae7b17ffffffffffffffffac2054ff96a4a01d3a47fffffffffffffeaabdd34682873bc06124a800000000000136709b9ea08d72181f6ef17800000000015fe969301be14b9fbf38194ca7fffffffc71714a1b651c8553fead6d0ab797fffffe77810b3d608163f5ea85f9c1d77877ffffffe89014680f408e633f282cd43493f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000f800000000000000000000000000000003ad47fffffffffffffffffffffffffffffc2f2917fffffffffffffffffffffffffffbd6d32b580000000000000000000000000e836244c35800000000000000000000000621b8df2504e800000000000000000000209f6b4aca32748⟩,51,52,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe051 : confirms patch051 z051 indicator .pos=true := by decide +kernel
lemma cell051 : Plane.Sweep system tests (Passed indicator .pos system tests) patch051 patch051 :=
  cell small checked051 rfl rfl probe051
def z052 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1a000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffa5ebb0a6800000000000000000000000002ab01d0b2e8000000000000000000000003c427b479a237fffffffffffffffffffffbdb87948dba0727fffffffffffffffffffe6ec1a72a9c843cc8000000000000000004b49e36e9be25b250b7ffffffffffffffff4cc21b5d2bcf0ea8de07fffffffffffffb68c423279fde5d392e68680000000000031f20dcef74afcd8ee43ac858000000000408037204dfb483589b9fc53dd7fffffff95a086e06408a035789f779a6d237fffffcf0a62ad3c5b2515275c9a4a7339f58000fae0468cf78c7e27e3c8a7450a8c4d50
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ebe8651acf2dca443ed1a56e9a99aefa
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffeb3302dc800000000000000000000000000b0483d69c8000000000000000000000000df36321dba77fffffffffffffffffffffeee32cdc8e76377ffffffffffffffffffffaa6efbc4ecc3225800000000000000000144371d42871ef58f47ffffffffffffffffb50295da5726b3ed6187fffffffffffffea8cb853e35fa32fc9deee80000000000012fceb6a82e48435fe3b90028000000000164c78ef157c50b64af7830f387fffffffc759c333607a11895cf2830bfd2d7fffffe706816916da047979b6e305ad76d47fffffff7cd65a9bdb45e6ab02d4272fa9d3, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000e800000000000000000000000000000003b2f7fffffffffffffffffffffffffffffc41a2f7fffffffffffffffffffffffffffbc7b752280000000000000000000000000e753d1d2f680000000000000000000000063e0f4ab905b80000000000000000000020a59b2b3ea0e25⟩,49,50,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe052 : confirms patch052 z052 indicator .pos=true := by decide +kernel
lemma cell052 : Plane.Sweep system tests (Passed indicator .pos system tests) patch052 patch052 :=
  cell small checked052 rfl rfl probe052
def z053 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1a800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffa5f2ce4f8000000000000000000000000026770967c48000000000000000000000003e00d24c5d907fffffffffffffffffffffc01bf08326f1d07fffffffffffffffffffe4a2493b33a6727a8000000000000000004a780ea859858f8e8a7ffffffffffffffff6d85332ffa4646bfdcc7fffffffffffffb64f326fa73348820348c780000000000030822d540b8e16a65d31e0a9800000000041451ffc57fb87553b683f99367fffffff96633052f082986ed38546eb4f537fffffce366601fb377e25827a4b1f8191c28000faaee6d0dd88eccc1075fd78dfa4dc70
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1eb2ac0a5a3a87287f282d2a1d8a6b5f4
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffeb266512800000000000000000000000000a0b58260d8000000000000000000000000e685fc831777fffffffffffffffffffffef6fb9b534fe267ffffffffffffffffffffa0ee62fd2b214ec8000000000000000001417c28d5fbcd519347ffffffffffffffffbdd31190afd75c2dfa17fffffffffffffea70c5af752db2363d595580000000000012924461926380bd85b26f2280000000001698cd9028487cdfad012d490d7fffffffc79d6098d5e1bab740fa145996a37fffffe6957861975553d7e0bccf09e51b3f800000022977b210a33d5ff1596508d294d7, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000c800000000000000000000000000000003b817fffffffffffffffffffffffffffffc5438e7fffffffffffffffffffffffffffbb8e5fa180000000000000000000000000e66c98786d80000000000000000000000065a382f9132f80000000000000000000020abe757cab8043⟩,47,48,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe053 : confirms patch053 z053 indicator .pos=true := by decide +kernel
lemma cell053 : Plane.Sweep system tests (Passed indicator .pos system tests) patch053 patch053 :=
  cell small checked053 rfl rfl probe053
def z054 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1b000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffa643504180000000000000000000000000224005fbd38000000000000000000000003f90bdaaf2307fffffffffffffffffffffc28feef67474da7fffffffffffffffffffe26e42f176cdcabb80000000000000000049944220e71d87142b7ffffffffffffffff8de8895e84e23d7be787fffffffffffffb61e5a205812f1fc789ced8000000000002f113a23e8f0ea149939437480000000004204471caf5eeb067d4f4d08557fffffff97281fde8a40dee1048a05f830327fffffcd63f0f29919f203e0c7523bec7b968000fa7cb3db852f84cdf4c835c41d9bd257
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ea6a3b0f6c0bc851ddad2ed2b4a7cb62
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffeb2af93f800000000000000000000000000911c520738000000000000000000000000ed2732fe77b7ffffffffffffffffffffff000e9f6d86e257ffffffffffffffffffff97bf1488ef32db180000000000000000013e71aea88380932b97ffffffffffffffffc690917f7b9403e9aba7fffffffffffffea58657c639978e7d210838000000000001226e982cfa9e81984fdbb89800000000016e33d809702455cee7c190b377fffffffc7e1d4cc778c5a1fe79eb886ee5a7fffffe624f76e9d366e632e8187648894167fffffff04c08a2e77a66cf7c31832a66420, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000b800000000000000000000000000000003bcb7fffffffffffffffffffffffffffffc66e587fffffffffffffffffffffffffffbaa5eb7480000000000000000000000000e587e6d05d8000000000000000000000006766442d1dd780000000000000000000020b24fac37bcbba⟩,91,93,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe054 : confirms patch054 z054 indicator .pos=true := by decide +kernel
lemma cell054 : Plane.Sweep system tests (Passed indicator .pos system tests) patch054 patch054 :=
  cell small checked054 rfl rfl probe054
def z055 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1b800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffa6da9f2a800000000000000000000000001e0e74291b80000000000000000000000040f266c9d56a7fffffffffffffffffffffc512a51e49b30d7fffffffffffffffffffe050942f697f86bc800000000000000000489f2e6cf78d9e9c8b7ffffffffffffffffade467fbcb94bc973d57fffffffffffffb5f993e7688360594c409d8000000000002d9f70f79c99dad428e48589800000000042bda8b02faaf3d2d15ad86b1a7fffffff97ef443807bb9a6465348d163d307fffffcc9307f9fedc0d767de71f83db5e768000fa49af36cab597563ec720ec971e0e0b
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e9a6ddc60bea5a558c424f774b1baa85
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffeb3fcc75800000000000000000000000000818c3fd218000000000000000000000000f31e6f235a57ffffffffffffffffffffff096029bd445dd7ffffffffffffffffffff8ee181a4ce1c55480000000000000000013b20120743c5da72d7ffffffffffffffffcf383092b3c0e656ee27fffffffffffffea43324a6e9810d767640780000000000011bb2267ba33095cfdaf12078000000000172c1380edf9f1e7c4c886ddfa7fffffffc8272c091f5803cef31966f6fdf67fffffe5b5005458d61a9199ffb99f4d95027ffffffcf3f100a74b13c834e44089ac0dd9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff800000000000000000000000000000000009800000000000000000000000000000003c0b7fffffffffffffffffffffffffffffc79a887fffffffffffffffffffffffffffb9c22a5880000000000000000000000000e49f0bf9d980000000000000000000000069266bd96d5f80000000000000000000020b8d4083e63cb6⟩,44,45,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe055 : confirms patch055 z055 indicator .pos=true := by decide +kernel
lemma cell055 : Plane.Sweep system tests (Passed indicator .pos system tests) patch055 patch055 :=
  cell small checked055 rfl rfl probe055
def z056 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1c000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffa7b5ec368000000000000000000000000019e594e6f280000000000000000000000042261b8ed1217fffffffffffffffffffffc7a245cbd2c9387fffffffffffffffffffde49b94cc95dfba080000000000000000047998844f6857533eb7ffffffffffffffffcd7167486b0adb3f26f7fffffffffffffb5e0b792159b727da220178000000000002c2d0dc63fb67f90336ac37b8000000000437141d7196b2d1177bbbfeb117fffffff98b88c0a36d701cd64f1205eb3807fffffcbc3af70748306a54c6153892185078000fa15da70f3ea91014463afdc02716ccd
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e8e0b24ac6c4dfac22fc86a2ac4c7b70
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffeb64470180000000000000000000000000072112e6f28000000000000000000000000f86c75a98c87ffffffffffffffffffffff12e99781751297ffffffffffffffffffff8657a33c3083ca480000000000000000013789ff15bdf8ea08b7ffffffffffffffffd7c813f13750aa453ef7fffffffffffffea312162507163fe76d0ae800000000000114eff34e52173106acbe0ae80000000001773502d11eb6bbf16babd8d697fffffffc86d623392f9a6535db20424d0dd7fffffe54594d0cbbd9f4966ecf4d1c5277f7ffffffc20308f27a6a4d8d72b4a71927700, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff800000000000000000000000000000000008800000000000000000000000000000003c437fffffffffffffffffffffffffffffc8c7f57fffffffffffffffffffffffffffb8e3224380000000000000000000000000e3b1ef5c9d8000000000000000000000006ae3dadc3ffa80000000000000000000020bf7446ae2664f⟩,85,87,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe056 : confirms patch056 z056 indicator .pos=true := by decide +kernel
lemma cell056 : Plane.Sweep system tests (Passed indicator .pos system tests) patch056 patch056 :=
  cell small checked056 rfl rfl probe056
def z057 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1c800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffa8d2369e8000000000000000000000000015c8864980800000000000000000000000432c4cec93ed7fffffffffffffffffffffca3d078bb606097fffffffffffffffffffdc5a1e7a735a76b3800000000000000000468408035bb89b704d7ffffffffffffffffec886f65d7c041ecc937fffffffffffffb5d39a35a21e24934107748000000000002aba4bb71538c82e830e9fa28000000000441f109fee6b5befa84b008c977fffffff9983e5f8ac6aa7a3f228ae9219b17fffffcaf5eb8b8fffae6d7e876c3b3bdb428000f9e1371c8d8e0d94b6850c148a05c72f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e817c2312416cc3b61cf3096230041b6
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffeb97c58180000000000000000000000000062b6879fc8000000000000000000000000fd128f67dd77ffffffffffffffffffffff1ca4501ace7147ffffffffffffffffffff7e2332c2e1f9435800000000000000000133b233b922a2ab6b27ffffffffffffffffe03e75d736295eccb1f7fffffffffffffea22270fc903f0591fda5d80000000000010e28fe16d69791b8c753bee800000000017b8f4b357164360763bce14887fffffffc8b4734bea880ba4f258e4ef54cc7fffffe4d6b697949ce49962218ad2366f6e7ffffffcb88735322f90ce6b54c2d82fc244, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff800000000000000000000000000000000007800000000000000000000000000000003c737fffffffffffffffffffffffffffffc9f6757fffffffffffffffffffffffffffb808d8a680000000000000000000000000e2c072ea6b8000000000000000000000006c9e6e810f5980000000000000000000020c63042cc6ee1a⟩,41,42,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe057 : confirms patch057 z057 indicator .pos=true := by decide +kernel
lemma cell057 : Plane.Sweep system tests (Passed indicator .pos system tests) patch057 patch057 :=
  cell small checked057 rfl rfl probe057
end PL01.Family.TwoQuery.Slate.Profit.Delta
