-- Audit of Revisions 35-85: every theorem in these modules depends only on propext, Classical.choice and Quot.sound.
import PublicationRevision35
import PublicationRevision36a
import PublicationRevision36b
import PublicationRevision36c
import PublicationRevision36d
import PublicationRevision36e
import PublicationRevision36f
import PublicationRevision36g
import PublicationRevision36h
import PublicationRevision36i
import PublicationRevision36j
import PublicationRevision36
import PublicationRevision37a
import PublicationRevision37
import PublicationRevision37b
import PublicationRevision37c
import PublicationRevision37d
import PublicationRevision37e
import PublicationRevision40a
import PublicationRevision40b
import PublicationRevision40c
import PublicationRevision40
import PublicationRevision37f
import PublicationRevision37g
import PublicationRevision37h
import PublicationRevision37i
import PublicationRevision37j
import PublicationRevision37k
import PublicationRevision38a
import PublicationRevision38b
import PublicationRevision38c
import PublicationRevision38d
import PublicationRevision38e
import PublicationRevision38f
import PublicationRevision38
import PublicationRevision38g
import PublicationRevision38h
import PublicationRevision38i
import PublicationRevision39a
import PublicationRevision39
import PublicationRevision39b
import PublicationRevision39c
import PublicationRevision39d
import PublicationRevision39e
import PublicationRevision39f
import PublicationRevision39g
import PublicationRevision41a
import PublicationRevision41b
import PublicationRevision41
import PublicationRevision41d
import PublicationRevision40d
import PublicationRevision41c
import PublicationRevision41e
import PublicationRevision41f
import PublicationRevision41g
import PublicationRevision41h
import PublicationRevision41i
import PublicationRevision41j
import PublicationRevision41k
import PublicationRevision42a
import PublicationRevision42b
import PublicationRevision42
import PublicationRevision45a
import PublicationRevision45b
import PublicationRevision45c
import PublicationRevision46a
import PublicationRevision46b
import PublicationRevision46
import PublicationRevision47a
import PublicationRevision47b
import PublicationRevision47c
import PublicationRevision48a
import PublicationRevision48b
import PublicationRevision48c
import PublicationRevision48d
import PublicationRevision48e
import PublicationRevision48f
import PublicationRevision49a
import PublicationRevision49b
import PublicationRevision49
import PublicationRevision50
import PublicationRevision51a
import PublicationRevision51b
import PublicationRevision51c
import PublicationRevision52a
import PublicationRevision52b
import PublicationRevision52c
import PublicationRevision52d
import PublicationRevision53a
import PublicationRevision53b
import PublicationRevision53c
import PublicationRevision54a
import PublicationRevision54b
import PublicationRevision54c
import PublicationRevision54d
import PublicationRevision55a
import PublicationRevision55b
import PublicationRevision55c
import PublicationRevision56a
import PublicationRevision56b
import PublicationRevision57
import PublicationRevision57b
import PublicationRevision58
import PublicationRevision59
import PublicationRevision60
import PublicationRevision61
import PublicationRevision62
import PublicationRevision63
import PublicationRevision64
import PublicationRevision65
import PublicationRevision66
import PublicationRevision67
import PublicationRevision68
import PublicationRevision69
import PublicationRevision70
import PublicationRevision71
import PublicationRevision72
import PublicationRevision73
import PublicationRevision74
import PublicationRevision75
import PublicationRevision76
import PublicationRevision77
import PublicationRevision78
import PublicationRevision79
import PublicationRevision80
import PublicationRevision81
import PublicationRevision82
import PublicationRevision83
import PublicationRevision84
import PublicationRevision85
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let targets : List Name := [`PublicationRevision35, `PublicationRevision36a, `PublicationRevision36b, `PublicationRevision36c, `PublicationRevision36d, `PublicationRevision36e, `PublicationRevision36f, `PublicationRevision36g, `PublicationRevision36h, `PublicationRevision36i, `PublicationRevision36j, `PublicationRevision36, `PublicationRevision37a, `PublicationRevision37, `PublicationRevision37b, `PublicationRevision37c, `PublicationRevision37d, `PublicationRevision37e, `PublicationRevision40a, `PublicationRevision40b, `PublicationRevision40c, `PublicationRevision40, `PublicationRevision37f, `PublicationRevision37g, `PublicationRevision37h, `PublicationRevision37i, `PublicationRevision37j, `PublicationRevision37k, `PublicationRevision38a, `PublicationRevision38b, `PublicationRevision38c, `PublicationRevision38d, `PublicationRevision38e, `PublicationRevision38f, `PublicationRevision38, `PublicationRevision38g, `PublicationRevision38h, `PublicationRevision38i, `PublicationRevision39a, `PublicationRevision39, `PublicationRevision39b, `PublicationRevision39c, `PublicationRevision39d, `PublicationRevision39e, `PublicationRevision39f, `PublicationRevision39g, `PublicationRevision41a, `PublicationRevision41b, `PublicationRevision41, `PublicationRevision41d, `PublicationRevision40d, `PublicationRevision41c, `PublicationRevision41e, `PublicationRevision41f, `PublicationRevision41g, `PublicationRevision41h, `PublicationRevision41i, `PublicationRevision41j, `PublicationRevision41k, `PublicationRevision42a, `PublicationRevision42b, `PublicationRevision42, `PublicationRevision45a, `PublicationRevision45b, `PublicationRevision45c, `PublicationRevision46a, `PublicationRevision46b, `PublicationRevision46, `PublicationRevision47a, `PublicationRevision47b, `PublicationRevision47c, `PublicationRevision48a, `PublicationRevision48b, `PublicationRevision48c, `PublicationRevision48d, `PublicationRevision48e, `PublicationRevision48f, `PublicationRevision49a, `PublicationRevision49b, `PublicationRevision49, `PublicationRevision50, `PublicationRevision51a, `PublicationRevision51b, `PublicationRevision51c, `PublicationRevision52a, `PublicationRevision52b, `PublicationRevision52c, `PublicationRevision52d, `PublicationRevision53a, `PublicationRevision53b, `PublicationRevision53c, `PublicationRevision54a, `PublicationRevision54b, `PublicationRevision54c, `PublicationRevision54d, `PublicationRevision55a, `PublicationRevision55b, `PublicationRevision55c, `PublicationRevision56a, `PublicationRevision56b, `PublicationRevision57, `PublicationRevision57b, `PublicationRevision58, `PublicationRevision59, `PublicationRevision60, `PublicationRevision61, `PublicationRevision62, `PublicationRevision63, `PublicationRevision64, `PublicationRevision65, `PublicationRevision66, `PublicationRevision67, `PublicationRevision68, `PublicationRevision69, `PublicationRevision70, `PublicationRevision71, `PublicationRevision72, `PublicationRevision73, `PublicationRevision74, `PublicationRevision75, `PublicationRevision76, `PublicationRevision77, `PublicationRevision78, `PublicationRevision79, `PublicationRevision80, `PublicationRevision81, `PublicationRevision82, `PublicationRevision83, `PublicationRevision84, `PublicationRevision85]
  let mut n : Nat := 0
  let mut bad : Array String := #[]
  for (c, info) in env.constants.toList do
    match env.getModuleIdxFor? c with
    | none => pure ()
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        if let .thmInfo _ := info then
          if !c.isInternal then
            n := n + 1
            let axs ← liftCoreM (Lean.collectAxioms c)
            for a in axs do
              if !([`propext, `Classical.choice, `Quot.sound].contains a) then
                bad := bad.push s!"{c}: {a}"
  if !bad.isEmpty || n < 1000 then throwError s!"closure audit failed: {n} theorems, nonstandard axioms {bad}"
  logInfo s!"theorems audited: {n}; nonstandard axioms: {bad}"
