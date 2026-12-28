import Papers.ZephyrGProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Gamma
open PL01.Family.TwoQuery.Slate.Gamma
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z050 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x25400000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffd6d557ffffffffffffffffffffffffffffbd5beae800000000000000000000000000f19dddbe37ffffffffffffffffffffffffc1cd8d2d24c7fffffffffffffffffffffc9ad491cf79f9e800000000000000000005939158c45451b718000000000000000006af02460482040f7fc7ffffffffffffffddbe6c328b623fcd7386b80000000000001203f50cd5448b8e3bb59028000000000098c33c29eb008b71cbe08ba507fffffffea1caf065184e42ac432d00089bc7fffffdef9ac190cfd839305321098200c908000f5cc34ca68c389c764568e64ea607d48
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d8c3bf3a49a2ba6fa275e83431376461
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff58837fffffffffffffffffffffffffffff1c0f628000000000000000000000000003c27987e57ffffffffffffffffffffffffe6e79dbce537ffffffffffffffffffffff28105c5dbf9f8800000000000000000001a33d9d51a770904800000000000000000178ee25aaec14d933b7fffffffffffffff575a789b0b8ce1711df98000000000000097de62a8785c63fa5878738000000000036dbc2ba2b811391f1b8e361a7ffffffff380fb3e83c43fdb066cbe60efd37fffffeed1048338a6825fbc7e3ca48e07208000000504ff14493c7d7d135e0e0cc16014, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001d67ffffffffffffffffffffffffffffffdea977ffffffffffffffffffffffffffff5841c5d800000000000000000000000003426eece3e80000000000000000000000044abfc5758f4800000000000000000000214cf96f5225bca⟩,24,25,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe050 : confirms patch050 z050 indicator .falls=true := by decide +kernel
lemma cell050 : Plane.Sweep system tests (Passed indicator .falls system tests) patch050 patch050 :=
  cell small checked050 rfl rfl probe050
def z051 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x25800000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffd87b87ffffffffffffffffffffffffffffbb77d01800000000000000000000000000eeb6581eb7ffffffffffffffffffffffffcb2f439014e7fffffffffffffffffffffc98cf194352de8800000000000000000005785faf26446651a8000000000000000006d5ac1b0efffe7e7a47ffffffffffffffdde6fa9cdc95d652dba1a80000000000001159122d332f262a83c2157800000000009909f5f4c6eb317bf14cb90457fffffffea395a4db294c1b48eb6225e3f617fffffdece02202b33b28048b1cdf3a7c1658000f5ab189cbe28b711653359eb621dee95
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d8496af3e51bcb2384c625703253facc
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff5e7c7fffffffffffffffffffffffffffff144c008000000000000000000000000003b8b620997ffffffffffffffffffffffffe93d283b9117ffffffffffffffffffffff272d7e5eea0b18000000000000000000019c8e613031381ce800000000000000000184644b79b6465366a7fffffffffffffff57e2583d2e41feed60cb80000000000000949729729e22d424cfc16a80000000000370341175e7618d077eac00917ffffffff38b5d83d57dd4504e3c96dd59a67fffffeeb810ccb9b859ab11d0af2862a548800000063a303f98caa70e7b560b01c43cad, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001d57ffffffffffffffffffffffffffffffdf3d07ffffffffffffffffffffffffffff57be3b2800000000000000000000000003403061a77800000000000000000000000450efb79d9e480000000000000000000021514762815336d⟩,71,74,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe051 : confirms patch051 z051 indicator .falls=true := by decide +kernel
lemma cell051 : Plane.Sweep system tests (Passed indicator .falls system tests) patch051 patch051 :=
  cell small checked051 rfl rfl probe051
def z052 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x25c00000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffda2127ffffffffffffffffffffffffffffb9a77c5800000000000000000000000000ebba722497ffffffffffffffffffffffffd4738823b8c7fffffffffffffffffffffc971d8c3953fd68000000000000000000055d1f2a2287985378000000000000000006fb975eeea6be5bc307ffffffffffffffde106ec6ac8743389b003800000000000010aefc55dfd84c39ffb277080000000000994e05ccb6011a75f7e551c407fffffffea561297ee171c6b4c1080c65c7e7fffffdea2918af0560d711c1b82095eae998000f589d0e1ca546ca544f5a3846e105fb1
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d7ce95026c8946c1edba3ff06ae6322b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff64797fffffffffffffffffffffffffffff0cd6ba8000000000000000000000000003ae85d01c7ffffffffffffffffffffffffeb8d00488f87ffffffffffffffffffffff266528c2a6c3680000000000000000000195ce92d7a2219e280000000000000000018fa085d2def41c7d47fffffffffffffff58723950115efaa78c8280000000000000915147896a57dabad4414c800000000003728fba951bcf29a30d0bbe517ffffffff395bcb54b0a2cd391d2bfcf20877fffffee9f31e2d9125c1876b9dc87e584b27ffffffe4f4afc36be6216d3a015ea2f2bac, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001d37ffffffffffffffffffffffffffffffdfcfc7ffffffffffffffffffffffffffff573cac38000000000000000000000000033e12dce2480000000000000000000000045743847567e80000000000000000000021559b821357762⟩,47,49,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe052 : confirms patch052 z052 indicator .falls=true := by decide +kernel
lemma cell052 : Plane.Sweep system tests (Passed indicator .falls system tests) patch052 patch052 :=
  cell small checked052 rfl rfl probe052
def z053 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x26000000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffdbc5f7ffffffffffffffffffffffffffffb7eae7d800000000000000000000000000e8ab053647ffffffffffffffffffffffffdd999363ce87fffffffffffffffffffffc95bede2901f8a80000000000000000000541d264e7ba554a9800000000000000000720c3b2c7b6da7b7ec7ffffffffffffffde3ac4376e83167a4c84c80000000000001005b7f86c471540752254780000000000998f6eeec412e6f226a74d4377fffffffea72d76573f18ee72ea7c40ff63e7fffffde775a72e26f76900059dce7891de38000f5685dd2fdc5ded18c08506991c5596b
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d7533eaa757f9ba209dd88b9ec52aec4
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff6a777fffffffffffffffffffffffffffff05a90e8000000000000000000000000003a4050f557ffffffffffffffffffffffffedd66f6e2047ffffffffffffffffffffff25b16b70e001d8000000000000000000018f08c94fea151f880000000000000000019aaddea077bd385897fffffffffffffff59063e610312bb3613e4800000000000008e0e30b269717785a03f4280000000000374de91f2ac4d07bcc52c73e97ffffffff3a0233575ff7877aad4ab4fa61a7fffffee8667c8e59e3be191d8e26a9fb5367ffffff66d4065b8ace09310de9cbdc203bc, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001d27ffffffffffffffffffffffffffffffe06217ffffffffffffffffffffffffffff56bd6a58000000000000000000000000033bf359c4380000000000000000000000045d923665fab8000000000000000000002159f5df55ebe0b⟩,70,73,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe053 : confirms patch053 z053 indicator .falls=true := by decide +kernel
lemma cell053 : Plane.Sweep system tests (Passed indicator .falls system tests) patch053 patch053 :=
  cell small checked053 rfl rfl probe053
def z054 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x26400000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffdd6997ffffffffffffffffffffffffffffb642065800000000000000000000000000e588ea4be7ffffffffffffffffffffffffe6a0a6481487fffffffffffffffffffffc94b1fbac6c602800000000000000000005267bf2248c735d080000000000000000074530c9df177e136d57ffffffffffffffde65f674932f17395d41080000000000000f5d4970098f24eafa937fc8000000000099ce34a99678c6afdfb92c1007fffffffea8fa8375123b593b8cc893435657fffffde4c5cf08907287238368b769e76348000f546bfa9e202f0c4167b4e36020a58a1
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d6d769306dac0e40def43894ef52fab7
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff70697ffffffffffffffffffffffffffffefeaf2480000000000000000000000000039978b8997fffffffffffffffffffffffff018880ff6c7ffffffffffffffffffffff25025e4a16bba8000000000000000000018856b8ccbb4e7668000000000000000001a5ad79b4564c3063a7fffffffffffffff5994358a3d4a789e10a9800000000000008ad0e895687546e85ed9c3800000000003774a9e9b3985b6be57bc7fc27ffffffff3aaaed59631ef9ce9eda185ae3b7fffffee6db29ec8b7b4e23dd9e81372fb4f80000007621747b6682a8a25dd01f49452c5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001d07ffffffffffffffffffffffffffffffe0f507ffffffffffffffffffffffffffff56416478000000000000000000000000033973298bf8000000000000000000000004636a23ef902800000000000000000000215e56543d68e1f⟩,91,95,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe054 : confirms patch054 z054 indicator .falls=true := by decide +kernel
lemma cell054 : Plane.Sweep system tests (Passed indicator .falls system tests) patch054 patch054 :=
  cell small checked054 rfl rfl probe054
def z055 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x26800000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffdf0bb7ffffffffffffffffffffffffffffb4acc77800000000000000000000000000e254f9c037ffffffffffffffffffffffffef880a3f0de7fffffffffffffffffffffc93f5cacc738518000000000000000000050b1e5bd206bf6af800000000000000000768de695e198016bcc7ffffffffffffffde920101f49a3089e220980000000000000eb5b5017fd2278cac32b07800000000009a0a5a5d127ff9aa75be90ecf7fffffffeaac848f330b92ee94e9932f63427fffffde21991b6e5e314c42e9f0bf8fa2978000f524f6a0189a4f14b2f37477fa7322f3
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d65b15d893da7b3670ad4f81c2b39b36
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff76617ffffffffffffffffffffffffffffef80b8580000000000000000000000000038e6ddeef7fffffffffffffffffffffffff2549c168967ffffffffffffffffffffff24739c00e5c2d800000000000000000001818bda9b68503788000000000000000001b064de5a8ad5201ec7fffffffffffffff5a2e1c367a51b20b80b18000000000000087940deb215cee94d05ad680000000000379895dfeb7e0cf587812393f7ffffffff3b52a9f492846915b37e81ee2307fffffee551269efe7a381ada5cf310852d580000005136112305fb6bbba16fa95a94824, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001cf7ffffffffffffffffffffffffffffffe186a7ffffffffffffffffffffffffffff55c6f1e800000000000000000000000003373ac7f36800000000000000000000000469947b7fc128000000000000000000002162bcecdc6eb49⟩,45,47,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe055 : confirms patch055 z055 indicator .falls=true := by decide +kernel
lemma cell055 : Plane.Sweep system tests (Passed indicator .falls system tests) patch055 patch055 :=
  cell small checked055 rfl rfl probe055
def z056 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x26c00000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffe0abe7ffffffffffffffffffffffffffffb32b16c800000000000000000000000000df100b2387fffffffffffffffffffffffff84f1126fae7fffffffffffffffffffffc93892b4cd7173800000000000000000004efbc230031e7bce80000000000000000078bcc6814cab73a65e7ffffffffffffffdebedf6240de992cc2aac80000000000000e0efedb275a0f6619f7133800000000009a43e37a03b88afd2a025975e7fffffffeac96bef6a992532805ed6fc821f7fffffddf70f0a20b366213e9b70f000afc18000f50302ef5a26cb09c0a2b41782ed6b8b
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d5de45e6f10c2711f0c116ad61d79b0c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff7c577ffffffffffffffffffffffffffffef1b3428000000000000000000000000003830e49f57fffffffffffffffffffffffff489e106a1c7ffffffffffffffffffffff23fbf1ea64eda8000000000000000000017ab7c2a5ad48a6a8000000000000000001bae6340360e99ee417fffffffffffffff5ace0370d4b9a02e1bb18000000000000084599ebf1045c37a46f9578000000000037bb2e03d5908f3ef3c528d947ffffffff3bfa739a5efc53ba712abc2d0927fffffee3c8738a22101a42a740a1e40d80c7ffffffdc11c5695e7c13993f4f2fdc7bf8c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001cd7ffffffffffffffffffffffffffffffe217a7ffffffffffffffffffffffffffff554e9648000000000000000000000000033513c32c280000000000000000000000046fd0c035c51800000000000000000000216729a3b815144⟩,67,70,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe056 : confirms patch056 z056 indicator .falls=true := by decide +kernel
lemma cell056 : Plane.Sweep system tests (Passed indicator .falls system tests) patch056 patch056 :=
  cell small checked056 rfl rfl probe056
def z057 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x27000000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffe249f7ffffffffffffffffffffffffffffb1bcdbe800000000000000000000000000dbbaf50f7800000000000000000000000000f515451127fffffffffffffffffffffc936af6f7fd939800000000000000000004d457bfa51cc961e8000000000000000007adfaae3aea2d89eba7ffffffffffffffdeec8d17634dc992ce54b80000000000000d692b14e3c4d8a4df52f99800000000009a7ad381c22b9a3963a21c4847fffffffeae65ddaef712841835b0bfd71477fffffddccbed2338dac4a9b8cf9529f067a8000f4e0e4d17553fcfdf6c1aa3c1f1f4456
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d560fa9f519fc5e17553c6799cc0bb5e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff82447ffffffffffffffffffffffffffffeeb98f080000000000000000000000000037785cee87fffffffffffffffffffffffff6b7e7bbfe57ffffffffffffffffffffff23911cde1557580000000000000000000173ea64a551841928000000000000000001c547764dde6147c077fffffffffffffff5b6d76159efad17a86698000000000000081234c9997f96a8835694d8000000000037de2036002512bb2045c1f6c7ffffffff3ca37f2cc1cfd1b2ae5c59277b07fffffee241118333d8eefb816548d914e2180000001317bf0c0e89d929538119f560003, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001cc7ffffffffffffffffffffffffffffffe2a897ffffffffffffffffffffffffffff54d8ee680000000000000000000000000332c1fe3b9800000000000000000000000475d5c95aa7c800000000000000000000216b9c748c596f7⟩,22,23,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe057 : confirms patch057 z057 indicator .falls=true := by decide +kernel
lemma cell057 : Plane.Sweep system tests (Passed indicator .falls system tests) patch057 patch057 :=
  cell small checked057 rfl rfl probe057
def z058 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x27400000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffe3e577ffffffffffffffffffffffffffffb061fa8800000000000000000000000000d8568cfbc80000000000000000000000000979793b0087fffffffffffffffffffffc939a01ea64fca800000000000000000004b8f3a06e3fa86068000000000000000007cf69352f8dc6e441f7ffffffffffffffdf1b05a2ec1e3728c9c2b80000000000000cc43db0213a70e2e0ac3a1800000000009aaf2e05d8826a90f3ac1c1a37fffffffeb0359d562ff002ed27e5c8412597fffffdda2a888410c77acbd2d68d34ab8148000f4be9c804de4342cd8c477030b4239f2
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d4e335453e8ae289d8006a882ffd4e9b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff882c7ffffffffffffffffffffffffffffee5c97b80000000000000000000000000036baea9977fffffffffffffffffffffffff8decbc13497ffffffffffffffffffffff233cde6d9bdca8000000000000000000016d1503a19dc10278000000000000000001cf7286e1f097ab7eb7fffffffffffffff5c12c4b5ebc623dc0b8e800000000000007def8a0e464d301f679f1b8000000000037ffc0c16fb42a440fe4ecda77ffffffff3d4c93ecf358a75b0c21268b1a77fffffee0bb017554614c76c7224da9d088a7fffffffa454ce9e7f2acea31222c0244dbc, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001ca7ffffffffffffffffffffffffffffffe338d7ffffffffffffffffffffffffffff54655a380000000000000000000000000330818ea7280000000000000000000000047bec907e45d80000000000000000000021701557f43460d⟩,87,91,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe058 : confirms patch058 z058 indicator .falls=true := by decide +kernel
lemma cell058 : Plane.Sweep system tests (Passed indicator .falls system tests) patch058 patch058 :=
  cell small checked058 rfl rfl probe058
def z059 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x27800000000000000000000000000000, 0x400000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffffe57e27ffffffffffffffffffffffffffffaf1a52c800000000000000000000000000d4e3a714f800000000000000000000000011dba7fad077fffffffffffffffffffffc94151addadc348000000000000000000049d922a9439605408000000000000000007f018073789dac2ab47ffffffffffffffdf4a448676932f295ae4380000000000000c203a97d3a537b7f29d7d2800000000009ae0f6a7aa26515a493b353737fffffffeb205f631375ca504f3d44ca7b717fffffdd78cc3feb3e5be76f8e1ee09badc48000f49c2a35dbb7ba09ac0550300d7a1f78
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1d464f71bf6a4cc75a7a05b96ed7467c3
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffffff8e0d7ffffffffffffffffffffffffffffee0402880000000000000000000000000035f9976e87fffffffffffffffffffffffffafe4f5eb9b7ffffffffffffffffffffff22fb9d37887b3800000000000000000001663d54f70bf0a868000000000000000001d96eb597d10c0a6667fffffffffffffff5cbbbbfe0265cf44242f800000000000007abef2fcc5cf9b11929bd88000000000038209fb8083ac45a67b7a6e257ffffffff3df617939c44f67e2f51d515a4e7fffffedf364434f994906fb80321a68e2bf7ffffffe5df368c6ee3bf09fbe5c30a16ce3, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000001c87ffffffffffffffffffffffffffffffe3c897ffffffffffffffffffffffffffff53f40cc8000000000000000000000000032e3e67791800000000000000000000000481fca18e58b80000000000000000000021749448a66818c⟩,43,45,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe059 : confirms patch059 z059 indicator .falls=true := by decide +kernel
lemma cell059 : Plane.Sweep system tests (Passed indicator .falls system tests) patch059 patch059 :=
  cell small checked059 rfl rfl probe059
end PL01.Family.TwoQuery.Slate.Profit.Gamma
