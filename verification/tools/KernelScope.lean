import Papers
open Lean Elab Command

private def project (n : Name) :=
  [`PL01,`Family,`Papers].any (·.isPrefixOf n)

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut projectModules := 0
  let mut localRows := 0
  let mut allRows := 0
  let mut proofRows := 0
  let mut filtered := 0
  let mut filteredProofs := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    allRows := allRows + data.constants.size
    unless project m do continue
    projectModules := projectModules + 1
    for ci in data.constants do
      localRows := localRows + 1
      if ci.isTheorem then proofRows := proofRows + 1
      if ci.isUnsafe || ci.isPartial then
        filtered := filtered + 1
        if ci.isTheorem then filteredProofs := filteredProofs + 1
        let entry := Json.mkObj [("name", toJson ci.name.toString), ("module", toJson m.toString),
          ("theorem", toJson ci.isTheorem), ("isUnsafe", toJson ci.isUnsafe),
          ("isPartial", toJson ci.isPartial)]
        IO.println ("SKIP\t" ++ entry.compress)
  let info := Json.mkObj [
    ("importedModules", toJson env.header.moduleNames.size), ("allRows", toJson allRows),
    ("projectModules", toJson projectModules), ("localRows", toJson localRows),
    ("proofRows", toJson proofRows), ("filtered", toJson filtered), ("filteredProofs", toJson filteredProofs)]
  IO.println ("TOTAL\t" ++ info.compress)
