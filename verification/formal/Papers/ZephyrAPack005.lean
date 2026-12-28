import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z050 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x8acc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffff8e74694b7ffffffffffffffffffffffffdc00feb1ed5800000000000000000000002fb4119d154c17ffffffffffffffffffffdaf2137ef03d0e7800000000000000000010f73d205cb6309cf8000000000000000001b4d350afd5c6ca49d7fffffffffffffff300b988866dde9822add80000000000000fdec91ebafd07e5e033c5d7fffffffffff3ca5419baaf62501ae33e6ad8000000000473884c7ad1c57a1d4615f6489800000004e6933a5464089d3bd01f03812a87fffff43c6ab0d0af227d9ae0847d1b283008000ab097ae9e3314879afd705feaa37cb8a
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x103cf39b9ea38d25c2470b603f6f03e1e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffff8d09535b7fffffffffffffffffffffffff9184b7413d800000000000000000000000d0701fc2f87f7fffffffffffffffffffff3bca3d6650e5798000000000000000000076b4afc02e9c41637fffffffffffffffffe6a95dbe2cae0b2d7a7fffffffffffffffd0dd891671a4ee0106238000000000000055f9072c25549eadd425997fffffffffffa04d455e6f9722314e55a2de8000000000470b3aa857a06334a293af810b800000000a14aac1e35e72fab8100dccc7317fffff7ddd6dcf9d7b642ffa8b69d469f6388000004198a6805971df8d585183eae2806b, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000517fffffffffffffffffffffffffffffff416880000000000000000000000000000108b3e77ffffffffffffffffffffffffffeed3ec76a800000000000000000000000002c38fa5276800000000000000000000001e02d9100b8b08000000000000000000002c3fa2fd2ea7ec0⟩,2,3,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe050 : confirms patch050 z050 indicator .neg=true := by decide +kernel
lemma cell050 : Plane.Sweep system tests (Passed indicator .neg system tests) patch050 patch050 :=
  cell small checked050 rfl rfl probe050
def z051 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x8bcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffffcac064417ffffffffffffffffffffffffdbc2dc4a581800000000000000000000002e269d5eaedd07ffffffffffffffffffffdcc75b22a9d3b6880000000000000000000fb20b3759eace1a28000000000000000002376d725e2fc34699b7fffffffffffffff30e7a58b9d529177893480000000000000f90f4f14afaeb1bbdbba3f7fffffffffff418eb527dbf0ba68c385088a80000000004434f4d0ad16280f55c57ad67a800000004f3a52f237a9b8a6e65b1e5c8c717fffff44645015699c059f2e3754c53bb7118000aa4d90449a08a6e4b939c0b6971b1f7c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x102371c17467fb3c8c875ee4bef1b30f6
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffa1cba7c57fffffffffffffffffffffffff8c9f9bbe1d800000000000000000000000cb950337813f7fffffffffffffffffffff43d683f08ab659800000000000000000006ff32792e208c47c7fffffffffffffffffea43ccd19be10f08b57fffffffffffffffd038e6b26d0c0d1a8d768000000000000054dc3ddf1cfa0a830eaea37fffffffffffa1f85c2691f3778b02a79ecb8000000000458fc7c60aad4d27c13b17a9f7800000000ae7919a71d77875e92a14fbb4b77fffff7df26ac9b31249190f602d511afcc07fffffbf806fa696882414d2ba40c118650b, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000537fffffffffffffffffffffffffffffff435780000000000000000000000000000104ffc17ffffffffffffffffffffffffffef15a2b83800000000000000000000000002906e37304800000000000000000000001e082ced0cc718000000000000000000002c5da888b2c46f4⟩,2,3,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe051 : confirms patch051 z051 indicator .neg=true := by decide +kernel
lemma cell051 : Plane.Sweep system tests (Passed indicator .neg system tests) patch051 patch051 :=
  cell small checked051 rfl rfl probe051
def z052 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x8ccc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000000ac7a6e7ffffffffffffffffffffffffdbaf875abf1800000000000000000000002c976d71c63c87ffffffffffffffffffffde8d12093d4308d80000000000000000000e7d12d4be84154608000000000000000002b01f48445698a9ad07fffffffffffffff31faa67189a3af30a65180000000000000f437db923772e5bbfc27407fffffffffff465fe462cde558a46ebb382c80000000004144da158bbab0d05391452da680000000500284d7624d8d4a171ef1fcb0e37fffff45038e653fc4f9109fbc72db1e7d5a8000a992441279e040c42d2a2359e94f2995
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x100a23de45812d645e72cb6a41957767b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffb49b9da87fffffffffffffffffffffffff881d9c869a800000000000000000000000c745cd52a62b7fffffffffffffffffffff4b1b8443edc59f8000000000000000000069bfcf39fed621907fffffffffffffffffedaf4a02def3ed80ef7fffffffffffffffcf72c137cc506dca7d8e800000000000005408b7d11309e4198605b87fffffffffffa36955093c391f8793d33cae8000000000441196d03ae9931423017b5410800000000be8c237b57c0871a314fd9c81287fffff7e095429e97f40edc0a37abe1e365c800000024c0d8c88c0101276851726c878c8, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000567fffffffffffffffffffffffffffffff44e5800000000000000000000000000001015ff77ffffffffffffffffffffffffffef68f6cb980000000000000000000000000249cf92a4f800000000000000000000001dea51391eda88000000000000000000002c7b99882d7d395⟩,51,77,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe052 : confirms patch052 z052 indicator .neg=true := by decide +kernel
lemma cell052 : Plane.Sweep system tests (Passed indicator .neg system tests) patch052 patch052 :=
  cell small checked052 rfl rfl probe052
def z053 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x8dcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000030aed38e7ffffffffffffffffffffffffdbc2649e93a800000000000000000000002b083f034e9117ffffffffffffffffffffe0432fb9f387b3a80000000000000000000d57c7aeba9bcf2c980000000000000000031f686da0e7729bf3d7fffffffffffffff334061abe58c9fc794e080000000000000ef67745302958eb7c53da57fffffffffff4b18ef7c0c1f648ce9edb48880000000003e67d3c352f53106acf2ee384b8000000050c203231d2540b84d293f6250887fffff45a4545bbca0208e1e5ea79adfc2e88000a8d797e3f024cbfb74046650db581669
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xff109a2c454b21ac058c45aa48eabe67
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffc5d2d5387fffffffffffffffffffffffff84a3c7c5ca800000000000000000000000c283050390d87fffffffffffffffffffff526e4b5a6891bb8000000000000000000063b0bbe5d07bd3ef7ffffffffffffffffff0e97ccb03e136a27e7fffffffffffffffced88cc91d201c6c53b4800000000000005314a5ffd5d1872e48e8877fffffffffffa4e9c5d691224afa874336dd8000000000429c104a01060dc9eee8b33173800000000cd33a8bdcfd6eb70fb23935857f7fffff7e2210b72f9f15fef55ea665b2babf7ffffffe696f0fcd78bfe910f7ef2157745a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000587fffffffffffffffffffffffffffffff46aa800000000000000000000000000000fdc20c7ffffffffffffffffffffffffffefb4babff8000000000000000000000000020bac90ea5800000000000000000000001dd864fda648d8000000000000000000002c997afdb9609b2⟩,31,47,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe053 : confirms patch053 z053 indicator .neg=true := by decide +kernel
lemma cell053 : Plane.Sweep system tests (Passed indicator .neg system tests) patch053 patch053 :=
  cell small checked053 rfl rfl probe053
def z054 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x8ecc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000005b380b0c7ffffffffffffffffffffffffdbf72f5b9d380000000000000000000000297a9e74125ec7ffffffffffffffffffffe1e9bc28c1072fa80000000000000000000c419d7a96d576361800000000000000000385c41afdda255445a7fffffffffffffff34b4d48abed781f92a0780000000000000ea9f3d92078185258972387fffffffffff4fb9fc9580fb2903108d1fe880000000003b9d8193d8c78315d2e2bf9af280000000517906821387abf11251e5eb47c67fffff464690ca8a1c806088512494ee17b98000a81d8d3802dfd6f7c2e42eacf4c23189
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xfd822bdf4bb898c1f8ce3a6a85645ac9
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffd57c3b1e7fffffffffffffffffffffffff81eab81b66800000000000000000000000bd9f659aeb9d7fffffffffffffffffffff599181bb188267800000000000000000005de13e316e0ee9827ffffffffffffffffff3f5d46c7ccaffded57fffffffffffffffce52cffe068aaad0f48380000000000000521e61528375b49d76baca7fffffffffffa665040616acb002b7a272eb8000000000412bcee4ef6288ab0ff36ad7c3800000000dba805688b62b9b486a7d2bb1d97fffff7e3c9fc5e9b20cc41baec7b03163d07fffffff4a5c279d3cc3d09ddcd3244f7878, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000005a7fffffffffffffffffffffffffffffff487b800000000000000000000000000000fa2b277fffffffffffffffffffffffffff00009a35800000000000000000000000001ce2a6d5d0800000000000000000000001dc51f34c354f8000000000000000000002cb749962fe036a⟩,44,67,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe054 : confirms patch054 z054 indicator .neg=true := by decide +kernel
lemma cell054 : Plane.Sweep system tests (Passed indicator .neg system tests) patch054 patch054 :=
  cell small checked054 rfl rfl probe054
def z055 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x8fcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000080b3249f7ffffffffffffffffffffffffdc49f53398f8000000000000000000000027efeaf9adf527ffffffffffffffffffffe380cde09732f2980000000000000000000b3a0878299ce1c418000000000000000003e3a928621c5dfd2577fffffffffffffff365431519a838bf5ecd880000000000000e5e04419ec7a7be98845197fffffffffff5443374b207c0f82303021c2800000000038e583e4960074aa771db10e4c800000005227c6810e47f1c29fdaca21c0c97fffff46ea32f38b4b717e0e360741ab08438000a764257cc2116b999ceaca095ea2616d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xfbf6edd49f57dff6b8df01748640b75e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffe3b1b7c17fffffffffffffffffffffffff7fe372783f800000000000000000000000b89f3a7729df7fffffffffffffffffffff6086b6b7ab2d6780000000000000000000584e78bfbcca7fee7ffffffffffffffffff6d60e01e48b8a1cba7fffffffffffffffcde175d6453bb940b7f6800000000000005124eadbfe0fcb8a73b0917fffffffffffa7dc00bb043fb999d0a39f6b80000000003fc0f03bdb35891476fc2fcee0800000000e9daabaa0fd52b82207202518a67fffff7e58f88ab797e2eb6dc05f1d18af94800000012e2743820191587ee569fc90bd5a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000005c7fffffffffffffffffffffffffffffff4a57800000000000000000000000000000f69b537fffffffffffffffffffffffffff04a89dc280000000000000000000000000191aa2d9ef800000000000000000000001db12c0dc075f8000000000000000000002cd504d12d326f0⟩,17,26,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe055 : confirms patch055 z055 indicator .neg=true := by decide +kernel
lemma cell055 : Plane.Sweep system tests (Passed indicator .neg system tests) patch055 patch055 :=
  cell small checked055 rfl rfl probe055
def z056 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x90cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000a1858dbe7ffffffffffffffffffffffffdcb711f24168000000000000000000000026695a116f1f77ffffffffffffffffffffe5088851198ee3980000000000000000000a407ded69dcc306d8000000000000000004398a139e7853412b37fffffffffffffff381add4e7839c89e10b280000000000000e12b7e7d001158a6210bde7fffffffffff58b4d040c76f88a16eff626a8000000000363f7bcba818b60f374f5147d68000000052ce798efe92d0f34d4610aae12f7fffff478f2a869e9bf6b580eee7338c7bf88000a6ab620fb6c9f80b6558062a693d5676
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xfa6edacc3716833d57da4aaf6f084794
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffff08ab1657fffffffffffffffffffffffff7e842573d4800000000000000000000000b381d00489857fffffffffffffffffffff6752bef305bb788000000000000000000052f467fa361f50f67ffffffffffffffffff98b4e891c53ab825b7fffffffffffffffcd861491bd64cc22c1e78000000000000050254d6f24e30d910e16447fffffffffffa950e7057828656ab731725e80000000003e5bf3c4ec557bd6e0151ba58c800000000f7a7060111dc9d5359db444063b7fffff7e77124ef447e56d8d35bdf6fb0b9d7ffffffaedae733784c24c65d5df2c230668, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000005d7fffffffffffffffffffffffffffffff4c42800000000000000000000000000000f312ea7fffffffffffffffffffffffffff0935f897800000000000000000000000001570aea6b2800000000000000000000001d9e2e8fb85618000000000000000000002cf2ac347357ac5⟩,28,43,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe056 : confirms patch056 z056 indicator .neg=true := by decide +kernel
lemma cell056 : Plane.Sweep system tests (Passed indicator .neg system tests) patch056 patch056 :=
  cell small checked056 rfl rfl probe056
def z057 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x91cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000be0f2a0a7ffffffffffffffffffffffffdd3b2b60a5b8000000000000000000000024e7fac524df67ffffffffffffffffffffe6811a3de8f4093800000000000000000009547493558fede01800000000000000000487d50a3b970fbfb797fffffffffffffff3a056ef466ec425793e280000000000000dc81ce41c595928b96f2bf7fffffffffff5d0efcb615d345d13901f07e800000000033ab0b2b1695e563cb89a0dd9780000000536d54ff4530db2148e87902f1db7fffff4835679f64690f9db34409fa24f45f8000a5f3443e5008925b613c6967c52e480d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xf8e9ed70873311fc92a1b053acdb7772
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffffc20fe017fffffffffffffffffffffffff7dabfbe73e800000000000000000000000ae625240f0a97fffffffffffffffffffff6de57fa570d335800000000000000000004dd7f2c9032d7c997ffffffffffffffffffc190add2f870ca6967fffffffffffffffcd3874bab6a322d1d472800000000000004f28da3df4309adc1974747fffffffffffaabddaa40ca8a6828cdac79f80000000003cfb56aa947cd5700903d67697800000001056fb72c3c5eb75432b7bd8a1ee7fffff7e96e49f961c1624ad3fd34a4da8448000000462f276abad9a4646354426f44998, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000005f7fffffffffffffffffffffffffffffff4e2f800000000000000000000000000000ef91cc7fffffffffffffffffffffffffff0dccb1e58000000000000000000000000011c0078edc800000000000000000000001d87ecb46c9558000000000000000000002d103f3b885ad0f⟩,35,54,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe057 : confirms patch057 z057 indicator .neg=true := by decide +kernel
lemma cell057 : Plane.Sweep system tests (Passed indicator .neg system tests) patch057 patch057 :=
  cell small checked057 rfl rfl probe057
def z058 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x92cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000d6aa68d87ffffffffffffffffffffffffddd32d2556b80000000000000000000000236cb8c2442ea7ffffffffffffffffffffe7eabc4dba23ca98000000000000000000087564f55261704248000000000000000004cef3f69860beacbf97fffffffffffffff3c10abfb281c66a3b41c80000000000000d7e401042f7bb59b2764e17fffffffffff6151f6200b9fe832ff1c245c80000000003127d4c2736ed9f2fa8c128dcf8000000054048d0c311b944236f95c494fa07fffff48dcdac30a4eb558b7c986d2efdb5a8000a53bcd464d6224854785e75c908dc435
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xf76820582a03ffef8f3ad0961a276c35
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000685eb3d7fffffffffffffffffffffffff7d665c7272800000000000000000000000a928d705aeeb7fffffffffffffffffffff74544c0fb147348000000000000000000048ee82c03cb80bac7ffffffffffffffffffe7e2f56937f86339a7fffffffffffffffcd021645ac730e6c15ed800000000000004e22efa1a1341337356ed47fffffffffffac2b3fcd4c088863f49e305280000000003ba149351d6bd79292090ca9d080000000112a4ee89149ec7fee747dfba1897fffff7eb866f15ac4bf811a05ea47b8f8297ffffffa2d68f41056a0df210a31221eee59, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000607fffffffffffffffffffffffffffffff502f800000000000000000000000000000ec191b7fffffffffffffffffffffffffff123787f2800000000000000000000000000e3e1fee29800000000000000000000001d74b4420373c8000000000000000000002d2dbd77736d882⟩,51,79,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe058 : confirms patch058 z058 indicator .neg=true := by decide +kernel
lemma cell058 : Plane.Sweep system tests (Passed indicator .neg system tests) patch058 patch058 :=
  cell small checked058 rfl rfl probe058
def z059 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x93cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000ebac626e7ffffffffffffffffffffffffde7c44b7b5f8000000000000000000000021f85f4412ab27ffffffffffffffffffffe945afb77238c6e800000000000000000007a2c9c41e839779680000000000000000050f4c8fd0eeb2847377fffffffffffffff3e3987852febf2e5d95a80000000000000d352d18baa1213dbfe390b7fffffffffff657df9c82fb089a98be9513780000000002eb57c3eed09f8ff587ea7694580000000549454d9b0989bf95960821e1d547fffff498574de1baf4ed1128029a7896c248000a484fe5627767d48d43b0025f1c0d1d0
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xf5e96e0777adf39d371a2efe72801389
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000fd29a017fffffffffffffffffffffffff7d92ad5a85800000000000000000000000a3f0e83b45277fffffffffffffffffffff7a8e8d57995d1a80000000000000000000443d2b62218d985980000000000000000000be77b29df91465f57fffffffffffffffccda1d57fcb16e3d9a2a800000000000004d1da0fa63fe5ff3b1af8a7fffffffffffad92c684247c1423d8b7e13780000000003a4c103d373a435b7890e3ddbb8000000011fb3239d748ef22a7b2105c20157fffff7edb90e7183b1c2022cde04353b3627ffffff6980416b16707fd40f5700773f2c5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000617fffffffffffffffffffffffffffffff5233800000000000000000000000000000e8a84e7fffffffffffffffffffffffffff169e305e800000000000000000000000000ac30250fb800000000000000000000001d5fda95b19298000000000000000000002d4b267649fdfc5⟩,9,14,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe059 : confirms patch059 z059 indicator .neg=true := by decide +kernel
lemma cell059 : Plane.Sweep system tests (Passed indicator .neg system tests) patch059 patch059 :=
  cell small checked059 rfl rfl probe059
end PL01.Family.TwoQuery.Slate.Profit.Alpha
