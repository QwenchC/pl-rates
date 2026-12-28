import Papers.ZephyrGProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Gamma
open PL01.Family.TwoQuery.Slate.Gamma
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z010 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1db00000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffac8000000000000000000000000000000031108000000000000000000000000000044e83147ffffffffffffffffffffffffff423b9c9cd7fffffffffffffffffffffffd82038ae302080000000000000000000010ed6f13dc7197780000000000000000000345f666835d1a7047fffffffffffffffed789e36b7cdf4b695a78000000000000027499576380056dc71b99980000000000116928a054bef53bb1e063b987ffffffff9b6ec28ede5917f4290e55689057ffffff244e9e44732afdc9709a8f71f95e98000f96100adc5ea976170496c4037db30e8
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e62fa86e7aa82c7c19aea9b8847004c9
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffec800000000000000000000000000000000fc08000000000000000000000000000010586577ffffffffffffffffffffffffffcd18040a17ffffffffffffffffffffffff6c05c73c21480000000000000000000004a666c72e4c1d37ffffffffffffffffffff3e7af79e0973f637ffffffffffffffffa82af14a55cd2f52294800000000000000fe0293856349da1769b09800000000000615fca63f5462b76262d43827ffffffffc9608ea2d5c429cc56a4aa4e2fb7ffffff8f469abb53a0fab630e2b61f7737480000003b694815368e95e3476d0a6f6be49, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffccc87ffffffffffffffffffffffffffffed85616800000000000000000000000000e071df8898000000000000000000000001c2b740a3bc680000000000000000000020d69d19eabd965⟩,75,77,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe010 : confirms patch010 z010 indicator .falls=true := by decide +kernel
lemma cell010 : Plane.Sweep system tests (Passed indicator .falls system tests) patch010 patch010 :=
  cell small checked010 rfl rfl probe010
def z011 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1dd00000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffad800000000000000000000000000000002d2780000000000000000000000000000450893e7ffffffffffffffffffffffffff44ed52b397fffffffffffffffffffffffd7b63c22508c80000000000000000000010d964a0e64a8a3800000000000000000003bc2e6a65b05b77c7fffffffffffffffed79eea20143822200358000000000000026ecf3c3dd0d6fdb3c8948800000000001172ef7158f65296be986091f7ffffffff9ba30cb8c2f908ab1982cd871987ffffff2385b00ed763d14f829fe7a9f99798000f9533f4fad14790a742bd9c7d7cf48e5
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e5fb675f9212d06ce0a46417994e1454
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffec800000000000000000000000000000000ed3800000000000000000000000000001062e837ffffffffffffffffffffffffffcdbbad15d7ffffffffffffffffffffffff6a3e7f8a5c580000000000000000000004a1bfd4736f2b17ffffffffffffffffffff5ef7870b63b547f7ffffffffffffffffa826c9b21a1db4336d1800000000000000fc4b5f87a2f6ed9c6bad9800000000000619f1422c5b122ef9cbb355a7ffffffffc972d6896999befa4c019d692267ffffff8ed96e1e8592616a5c861c19228257ffffffca794976275651d175c7a70a1afc8, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcd147ffffffffffffffffffffffffffffed789cf800000000000000000000000000e03a5c8178000000000000000000000001c477ece628a80000000000000000000020d860b18ac30a3⟩,75,77,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe011 : confirms patch011 z011 indicator .falls=true := by decide +kernel
lemma cell011 : Plane.Sweep system tests (Passed indicator .falls system tests) patch011 patch011 :=
  cell small checked011 rfl rfl probe011
def z012 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1df00000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffad8000000000000000000000000000000029448000000000000000000000000000045264877ffffffffffffffffffffffffff47a03f3b37fffffffffffffffffffffffd74dc3e56f1280000000000000000000010c52590b6ac97b80000000000000000000431d96c8bbda37727fffffffffffffffed7b6b47e75d068a9b9c80000000000000269059124319b77b96cdb580000000000117c9f1acc13a28f68b52896a7ffffffff9bd774145edbec0f93b11adfd867ffffff22bd2a8accb0f0aca86b8e119fa1e8000f9457165f6234cfa98634218bede7887
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e5c6fc3a9cbd04895c5e1801598f271e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffec800000000000000000000000000000000de980000000000000000000000000000106d5497ffffffffffffffffffffffffffce5e339107ffffffffffffffffffffffff6877dd221c5800000000000000000000049d2e87b8de38a7ffffffffffffffffffff7f5999a9e87dd557ffffffffffffffffa820e62bc9a7ac11671800000000000000fa98866301c56dd48587380000000000061e01b9c6e2ea2c76136b6e47ffffffffc9854e8e71288644031e001e8f97ffffff8e6c664d1fb6abcebb14667839bd480000001109de5157faf95c699b7fe4d7a0a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcd607ffffffffffffffffffffffffffffed6bf2a800000000000000000000000000dff78594f8000000000000000000000001c62337ad70680000000000000000000020da25fbce7efad⟩,37,38,4⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe012 : confirms patch012 z012 indicator .falls=true := by decide +kernel
lemma cell012 : Plane.Sweep system tests (Passed indicator .falls system tests) patch012 patch012 :=
  cell small checked012 rfl rfl probe012
def z013 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1e100000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffae80000000000000000000000000000000256780000000000000000000000000000454152f7ffffffffffffffffffffffffff4a54477b17fffffffffffffffffffffffd6e6d09ea57680000000000000000000010b0b2a59f7d924800000000000000000004a6f5ff50e099ca97fffffffffffffffed7d13f344ba86f11c67800000000000002633c63e0a90135827fdb3800000000001186379e89e0bb88ee1f369467ffffffff9c0bf85c3e0a58b3a02244f26367ffffff21f50df2710bfc77562ec010f5a878000f93796f72e01cd78e4ddac7bc89b5411
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e5926726eec0fcc97e94b84e2fc2e446
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffec800000000000000000000000000000000d008000000000000000000000000000010772447ffffffffffffffffffffffffffcf0119e067ffffffffffffffffffffffff66b6c0e952e80000000000000000000004988ff0180d60f7ffffffffffffffffffff9f9caf0fcd0fd907ffffffffffffffffa81bb30f7415bcc00f2800000000000000f8e5a46f0594b0863777f8000000000006220c6e8b8d9773d555bc6337ffffffffc997d3e65b8298ca5a69bc6108b7ffffff8dff8349ada34f5e908176d2d685e80000005c25d913ee49486fbbef4fffb8b82, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcdac7ffffffffffffffffffffffffffffed5f5ba800000000000000000000000000dfb43c8d58000000000000000000000001c7cd56ae51a80000000000000000000020dbecfe7b80811⟩,73,75,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe013 : confirms patch013 z013 indicator .falls=true := by decide +kernel
lemma cell013 : Plane.Sweep system tests (Passed indicator .falls system tests) patch013 patch013 :=
  cell small checked013 rfl rfl probe013
def z014 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1e300000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffae80000000000000000000000000000000218f800000000000000000000000000004559b727ffffffffffffffffffffffffff4d0950e107fffffffffffffffffffffffd68162e6106a800000000000000000000109c0ca242700238000000000000000000051b82ba61cdda3277fffffffffffffffed7ee86e6bdd79ee0ec88000000000000025d73c22c8cb680a8d890a80000000000118fb8fea52e3acdad24ea3bb7ffffffff9c40994af272dd87ce82634090b7ffffff212d5a7f578c70e81dd463c85cfd58000f929b009e5383d458d6218c1913f2566
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e55da84be927fd6c7f979cdf1ffac419
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffec800000000000000000000000000000000c1780000000000000000000000000000107fc457ffffffffffffffffffffffffffcfa5ecf0e7ffffffffffffffffffffffff6500b0475068000000000000000000000493bec9ffdceb37ffffffffffffffffffffbfb7ca976e9efa67ffffffffffffffffa819d11dbd1378ba0af800000000000000f72e29e932c6c651086aa800000000000625ec962b6140126e6511dfb7ffffffffc9aa3fdd9a0f94ee00a165b0a777ffffff8d92c55b818511522266e6420c7117ffffffe9eefa54874465baf7ed51df3c918, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcdf87ffffffffffffffffffffffffffffed52d06800000000000000000000000000df7c47cac8000000000000000000000001c98c8738ef680000000000000000000020ddb5ab73c7978⟩,73,75,4⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe014 : confirms patch014 z014 indicator .falls=true := by decide +kernel
lemma cell014 : Plane.Sweep system tests (Passed indicator .falls system tests) patch014 patch014 :=
  cell small checked014 rfl rfl probe014
def z015 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1e500000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffaf800000000000000000000000000000001dbd80000000000000000000000000000456f7927ffffffffffffffffffffffffff4fbf4102b7fffffffffffffffffffffffd61d7b44e58e80000000000000000000010873449898a1638000000000000000000058f7e3abea75faa67fffffffffffffffed80e8832927ae84004280000000000000257abb9b0572fd512ef8a2800000000001199233d67906be630de98cdc7ffffffff9c75569b148eb1b527531208a2a7ffffff2066106a8874169bd25accdc090bb8000f91bbca4afe3b9d97a9919f6c398b848
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e528bfd0f9a5830681bcee1c14c982f7
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffec800000000000000000000000000000000b308000000000000000000000000000010885917ffffffffffffffffffffffffffd04985c257ffffffffffffffffffffffff634ada37a67800000000000000000000048f0555e2de6387ffffffffffffffffffffdfbab359ccd8b0e7ffffffffffffffffa8160d6ecdd88a2555f800000000000000f57b2e815f097fe22158d800000000000629eac7718689b568ab6913a7ffffffffc9bcde879ce2b89d477b8f78a937ffffff8d262c6bd946be08a1e01b19ef98c8000000395e1b0b4477c1b51a2ade81b7359, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffce457ffffffffffffffffffffffffffffed465fe800000000000000000000000000df38645d88000000000000000000000001cb34eae479f80000000000000000000020df800fab6bba1⟩,36,37,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe015 : confirms patch015 z015 indicator .falls=true := by decide +kernel
lemma cell015 : Plane.Sweep system tests (Passed indicator .falls system tests) patch015 patch015 :=
  cell small checked015 rfl rfl probe015
def z016 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1e700000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffaf8000000000000000000000000000000019f28000000000000000000000000000045829d17ffffffffffffffffffffffffff5275fd9e57fffffffffffffffffffffffd5bb1a358a0c80000000000000000000010722a5e9fb7bb080000000000000000000602e722bcdcc6b1b7fffffffffffffffed8313fac4daf0cfae7780000000000000251e458037e0de99fe43958000000000011a2765d511b8848bfde18ea37ffffffff9caa300744059a3107c01b9290d7ffffff1f9f2fec813cbbeb6ccec9321260e8000f90dbcce25ad8e77260119a3ceb4ffae
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e4f3addd9a528c9d498d81634bd25efd
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffec800000000000000000000000000000000a4a80000000000000000000000000000108fbb57ffffffffffffffffffffffffffd0eefeac37ffffffffffffffffffffffff61a05854374800000000000000000000048a18fecc37c117ffffffffffffffffffffff92a5488fff3cc7ffffffffffffffffa815ab6812f326f0cc3800000000000000f3c39b7fdc5ac505c0b7480000000000062dbd45062c5b4c5f3b258e67ffffffffc9cf62056729566372f5fde536a7ffffff8cb9b8aa7d0bffb4642ca484513c37ffffffc64e0a808546186ff9fb0126ccc23, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffce917ffffffffffffffffffffffffffffed39fac800000000000000000000000000df0024e0c8000000000000000000000001ccf32373ead80000000000000000000020e14c23bbf7d6c⟩,36,37,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe016 : confirms patch016 z016 indicator .falls=true := by decide +kernel
lemma cell016 : Plane.Sweep system tests (Passed indicator .falls system tests) patch016 patch016 :=
  cell small checked016 rfl rfl probe016
def z017 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1e900000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffb080000000000000000000000000000000162c8000000000000000000000000000045932717ffffffffffffffffffffffffff552d6c9bd7fffffffffffffffffffffffd55a4023a9bf800000000000000000000105cefa4e96824c80000000000000000000675bc1a08d7b61cb7fffffffffffffffed856a9e05195915ca0f8000000000000024c1daaac4923b76acfc618000000000011abb261181f51e0f8fdf73d77ffffffff9cdf254a28510317b036ae63c707ffffff1ed8b93d34a7354332451446834558000f8ffb08ce1c28821457b8bd3e9f45da4
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e4be7299516908905e4a3d9210c5429f
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffed8000000000000000000000000000000009658000000000000000000000000000010971887ffffffffffffffffffffffffffd193318f67ffffffffffffffffffffffff5ff5d1b19368000000000000000000000485456971672028000000000000000000001f5404ad73685b37ffffffffffffffffa813536410d438a7777800000000000000f2109533664f103e3d155800000000000631aefe69473f7466e9cf5c97ffffffffc9e219c63aed9f033d7cce2269f7ffffff8c4d6a2f476b129b3e532ceb5e5a080000001a48137e317f2c92263ec833d090e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcedd7ffffffffffffffffffffffffffffed2db0c800000000000000000000000000debba4b428000000000000000000000001ce99c14854280000000000000000000020e319e7189d355⟩,71,73,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe017 : confirms patch017 z017 indicator .falls=true := by decide +kernel
lemma cell017 : Plane.Sweep system tests (Passed indicator .falls system tests) patch017 patch017 :=
  cell small checked017 rfl rfl probe017
def z018 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1eb00000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffb080000000000000000000000000000000126d8000000000000000000000000000045a11b87ffffffffffffffffffffffffff57e5740de7fffffffffffffffffffffffd4faed6c4ef0800000000000000000000104784dffd3710e800000000000000000006e7fbcda774bf82f7fffffffffffffffed87ec352fe631cbe5178000000000000024657bf1faa1cb1da78a0d8000000000011b4d74ba8e20aefdf1c9bcac7ffffffff9d14361e715e4ae1ce487cd4e2d7ffffff1e12ac940acba2debb400ef1d15918000f8f197e782ca4a8ba99946776c4aa891
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e4890e2bb0ff6507610c5cd7e3db45d6
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffec80000000000000000000000000000000088280000000000000000000000000000109d4057ffffffffffffffffffffffffffd23937ce17ffffffffffffffffffffffff5e56e95d8d880000000000000000000004803e98797d8f38000000000000000000003ee75a4465e69db7ffffffffffffffffa8146e27c587e193e7d800000000000000f058f848538d35035db3780000000000063573d1826767227b90dd9397ffffffffc9f4b47c2a6c1fd98d8bd5303fa7ffffff8be140fba766dff928bbc187c6f607ffffffa65f65f9dfdc3ebe4a4d9ba84f8a4, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcf297ffffffffffffffffffffffffffffed2171c800000000000000000000000000de831b6338000000000000000000000001d057000e8b080000000000000000000020e4e95f82b4dd4⟩,71,73,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe018 : confirms patch018 z018 indicator .falls=true := by decide +kernel
lemma cell018 : Plane.Sweep system tests (Passed indicator .falls system tests) patch018 patch018 :=
  cell small checked018 rfl rfl probe018
def z019 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x1ed00000000000000000000000000000, 0x200000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffffffffb1800000000000000000000000000000000eb58000000000000000000000000000045ac7ec7ffffffffffffffffffffffffff5a9dfa32b7fffffffffffffffffffffffd49d225dfa9b8000000000000000000001031ead39ca207c80000000000000000000759a4eff7490a52d7fffffffffffffffed8a98880d276158e9be8000000000000024092a2c114c35ba88358c8000000000011bde520255acdc5714cd27b97ffffffff9d49623ed8303d90cca7ad143f47ffffff1d4d0a27e12afa4bad0291637a97f8000f8e372e4aadea61a9807a2250baf54fe
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1e45380bc56c4449fe15b81544aa6527b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffffffed8000000000000000000000000000000007a08000000000000000000000000000010a369b7ffffffffffffffffffffffffffd2ddec9bb7ffffffffffffffffffffffff5cb7b994adb800000000000000000000047b519df13a8cf8000000000000000000005e65df3e408a2f17ffffffffffffffffa8137df230182ffe601800000000000000eea5f5810e782874f2734800000000000639591fc5e42d788b55765247ffffffffca078519b77b776b7d9affe9bff7ffffff8b753d542962634fac054b7de31907ffffffff1f35e191f016937c1b7e8c2cf2f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000000f7fffffffffffffffffffffffffffffffcf767ffffffffffffffffffffffffffffed154e5800000000000000000000000000de3dfbef78000000000000000000000001d1fbcd068d780000000000000000000020e6ba7fa762a22⟩,35,36,4⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe019 : confirms patch019 z019 indicator .falls=true := by decide +kernel
lemma cell019 : Plane.Sweep system tests (Passed indicator .falls system tests) patch019 patch019 :=
  cell small checked019 rfl rfl probe019
end PL01.Family.TwoQuery.Slate.Profit.Gamma
