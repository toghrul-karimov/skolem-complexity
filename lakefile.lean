import Lake
open Lake DSL

package skolem_complexity where
  moreLeanArgs := #["-s", "65536"]

require "leanprover-community" / "mathlib" @ git "d13f23b723b8a846827a245b89c10fc7d3f11612"

-- Prepare the external inputs before Lake follows the proof imports.
target prepare pkg : Unit := Job.async do
  let mathlib := pkg.dir / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
  unless ← mathlib.pathExists do
    proc {cmd := "lake", args := #["--no-cache", "exe", "cache", "get"], cwd := pkg.dir}
      (quiet := true)
  proc {cmd := "python3", args := #["scripts/project11.py"], cwd := pkg.dir}

-- The native parser only decodes the export. Project11Replay checks it in Lean.
lean_lib P11Parse where
  srcDir := ".lake/project11"
  needs := #[prepare]
  precompileModules := true

lean_lib Project11Frames where
  srcDir := ".lake/project11"
  needs := #[prepare]

lean_lib Project11Replay where
  srcDir := "scripts"
  needs := #[prepare]

lean_lib Skolem where
  globs := #[.submodules `Skolem]
  needs := #[prepare]

@[default_target]
lean_lib MainResults where
  needs := #[prepare]
