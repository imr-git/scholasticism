import Scholasticism.Aquinas
import Scholasticism.Lombard
import Lean.Elab.Print

/-! Inspect the compiled theorems named in both books' source concordances.
    The indices store the short proof name; resolve it within each author's
    imported library and then use the kernel dependency traversal. A proof
    can cite a passage in either author when that passage supplies a premise. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let links ← IO.FS.readFile "docs/theology/derivations.tsv"
  -- A volume audit includes any registered derivation in which it participates.
  let volume ← IO.getEnv "THEOLOGY_AUDIT_BOOK"
  let unitPrefix ← match volume with
    | none => pure ""
    | some "aquinas" => pure "ST."
    | some "lombard" => pure "L."
    | some other => throwError "Unknown theology volume {other}"
  let mut proofsAtLoci : NameMap Name := {}
  for (book, author) in [("lombard", `Lombard), ("aquinas", `Aquinas)] do
    let main ← IO.FS.readFile s!"docs/theology/{book}-coverage.tsv"
    let prologues ← IO.FS.readFile s!"docs/theology/{book}-prologues-coverage.tsv"
    let entries := (main.trim.splitOn "\n").drop 1 ++ (prologues.trim.splitOn "\n").drop 1
    let mut wanted : NameSet := {}
    let mut units : NameMap (List String) := {}
    for row in entries do
      let cells := row.splitOn "\t"
      if cells[4]? == some "has_paired_reading" then
        let some names := cells[6]? | throwError "Missing proof field in {row}"
        units := units.insert (Name.mkSimple cells.head!) (names.splitOn ";")
        for name in names.splitOn ";" do
          wanted := wanted.insert name.toName
    let mut resolved : NameMap Name := {}
    for (fullName, info) in env.constants.toList do
      unless author.isPrefixOf fullName do continue
      let .thmInfo _ := info | continue
      let .str _ short := fullName | continue
      let localName := Name.mkSimple short
      unless wanted.contains localName do continue
      if resolved.contains localName then throwError "Ambiguous proof: {fullName}"
      resolved := resolved.insert localName fullName
    let mut count := 0
    for name in wanted.toList do
      let some fullName := resolved.find? name | throwError "Missing compiled theorem {author}.{name}"
      let (_, state) := ((CollectAxioms.collect fullName).run env).run {}
      for axiomName in state.axioms do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "{fullName} depends on additional axiom {axiomName}"
      count := count + 1
    if count == 0 then throwError "Empty theorem catalogue for {author}"
    logInfo m!"{author}: {count} distinct registered theorems passed the logical axiom audit."
    for (unit, names) in units.toList do
      for name in names do
        let some fullName := resolved.find? name.toName | throwError "Unresolved proof {name} at {unit}"
        proofsAtLoci := proofsAtLoci.insert (Name.str unit name) fullName
  let mut checkedLinks := 0
  let mut selectedLinks := 0
  for link in (links.trim.splitOn "\n").drop 1 do
    let [u, source, v, application] := link.splitOn "\t"
      | throwError "Malformed derivation: {link}"
    if !(u.startsWith unitPrefix || v.startsWith unitPrefix) then continue
    selectedLinks := selectedLinks + 1
    let some required := proofsAtLoci.find? (Name.str (Name.mkSimple u) source)
      | throwError "Source theorem {source} is missing at {u}"
    let some result := proofsAtLoci.find? (Name.str (Name.mkSimple v) application)
      | throwError "Application theorem {application} is missing at {v}"
    let some (.thmInfo proof) := env.find? result | throwError "Missing compiled proof: {result}"
    unless proof.value.getUsedConstants.contains required do
      throwError "{result} does not apply {required}"
    checkedLinks := checkedLinks + 1
  unless checkedLinks > 0 && checkedLinks == selectedLinks do
    throwError "Unresolved rows in the derivation register"
  logInfo m!"Verified {checkedLinks} source-to-application links in compiled Lean proofs."
