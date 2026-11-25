import Lake
open Lake DSL

package sablebettertps_verify

@[default_target]
lean_lib SableBetterTpsVerify where
  globs := #[.submodules `SableBetterTpsVerify]

lean_exe source_pin_check where
  root := `SableBetterTpsVerify.SourcePin

@[default_target]
target sourcePins pkg : Unit := do
  let exe ← source_pin_check.fetch
  exe.mapM fun bin => do
    let result ← IO.Process.output {
      cmd := bin.toString
      cwd := pkg.dir }
    if result.exitCode != 0 then error (result.stdout ++ result.stderr)
    logInfo result.stdout.trimAscii.toString
