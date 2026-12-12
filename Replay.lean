import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
This driver never imports Four. Extract the project constants as data, then
rebuild them in a fresh Std environment with the kernel's addDeclCore.
-/
open Lean

def projectModules : Array Name :=
  #[`Four.Base, `Four.Graph, `Four.Bezout, `Four.Bridge,
    `Four.Local, `Four.Average, `Four.Ranks, `Four.Winding, `Four.Estimate,
    `Four.Upper, `Four.Oriented, `Four.Exact, `Four.Period, `Four.Rigidity,
    `Four.Align, `Four.Saturation, `Four.Tight, `Four.Form, `Four.Cycles,
    `Four.Exist, `Four.Unique, `Four.Mixed, `Four.Classification, `Four.Project,
    `Four.Routes, `Four.Slack, `Four.Dilation, `Four.Obstruction, `Four]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut names : Array Name := #[]
  for mod in projectModules do
    let (data, _) ← readModuleData (← findOLean mod)
    for imp in data.imports do
      unless projectModules.contains imp.module || #[`Init, `Std].contains imp.module do
        throw <| IO.userError s!"Unlisted import {imp.module}"
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Untrusted declaration {ci.name}"
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"Project axiom {ci.name}"
      if decls.contains ci.name || base.contains ci.name then
        throw <| IO.userError s!"Name collision {ci.name}"
      decls := decls.insert ci.name ci
      names := names.push ci.name
    IO.println s!"read {mod}  {data.constants.size} constants"
  let checked ← Environment.replay decls base
  IO.println s!"kernel replay OK  {decls.size} constants"
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut thms := 0
  for n in names do
    let some ci := checked.find? n | throw <| IO.userError s!"Missing {n}"
    let (_, state) := ((CollectAxioms.collect n).run checked).run {}
    for a in state.axioms do
      unless permitted.contains a do throw <| IO.userError s!"Unexpected axiom {a} in {n}"
    if ci matches .thmInfo _ then
      thms := thms + 1
      IO.println s!"{n}  {state.axioms.toList}"
  IO.println s!"axiom audit OK  {names.size} constants, {thms} theorem constants including generated ones"
