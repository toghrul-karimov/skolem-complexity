import Project11Frames
import Lean.Replay
import P11Parse

/-!
Recheck MIT's readable EffectiveSubspaceProved proof export in the local Lean kernel.
Project11Frames has already compiled the definitions and small lemmas for abc.
All other project declarations must be justified by their proof terms. The parser
only decodes the data, and this file introduces no mathematical axioms.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let report := fun (msg : String) => do
    let out ← IO.getStdout
    out.putStrLn msg
    out.flush
  let start ← IO.monoMsNow
  report "Decoding the solution export"
  let source ← IO.FS.realPath (← getFileName)
  let some dir := source.parent | throwError "Cannot locate the replay source"
  let input := dir / ".." / ".lake" / "project11" / "EffectiveSubspaceProved.solution.ndjson"
  let exported ← IO.FS.withFile input .read fun handle =>
    LeanExport.parseStream (.ofHandle handle)
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in exported.constMap do
    if !env.contains n then
      if ci.isUnsafe || ci.isPartial then throwError "unsafe or partial declaration {n}"
      if let .axiomInfo _ := ci then throwError "new axiom {n}"
      fresh := fresh.insert n ci
  unless fresh.contains `EffectiveSubspaceProof.theoremProved do
    throwError "Missing the solution theorem"
  report s!"{exported.constMap.size} declarations decoded in {(← IO.monoMsNow) - start} ms. Replaying {fresh.size} fresh declarations."
  let checked ← env.toKernelEnv.replay fresh
  for (n, _) in fresh do
    unless (checked.find? n).isSome do throwError "failed to replay {n}"
  report s!"Kernel replay complete after {(← IO.monoMsNow) - start} ms"
  -- The export contains kernel declarations but no namespace extension.
  let mut out := Environment.ofKernelEnv checked
  for (n, _) in fresh do
    let mut p := (privateToUserName n).getPrefix
    while !p.isAnonymous do
      out := out.registerNamespace p
      p := p.getPrefix
  setEnv out
