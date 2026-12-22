import Proofs.Discv5IDVerifyRISCV64SupplierFamily

namespace Discv5.IDVerify.Supplier.RISCV64
open Crypto.Secp256k1 Crypto.Secp256k1.Verify Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000

open PointAdd.RISCV64 (fieldImage)

theorem embed_field {base : Addr} {s t : CPU} {events : List (List Access)}
    {j : Fin 8} {b} (active : (scalarAt j).right = some b)
    (p : Crypto.P256.ModAdd.RISCV64.Linked.Replay (fieldImage (fieldKind j))
      (base + destination (operation (scalarSite j))) s events t) :
    Replay (images base) s events t := by
  have site : destination (operation (scalarSite j)) = 4464#64 :=
    (by decide +kernel : ∀ k : Fin 8, (scalarAt k).right ≠ none →
      destination (operation (scalarSite k)) = 4464#64) j (by rw [active]; simp)
  have addr : (PointAdd.RISCV64.Routine.field .mul).address
      (PointMul.RISCV64.addBase (base + destination .multiply)) = base + 4464#64 := by
    simp only [PointAdd.RISCV64.Routine.address, PointMul.RISCV64.addBase, BitVec.add_assoc]
    rfl
  rw [site, ← addr] at p
  exact embed_multiply (PointMul.RISCV64.embed_add (.segment (r := .field .mul) p))

attribute [local irreducible] Schedulable initialKey request framed tested expected entrance
variable {base events} {s t : CPU}

theorem scalarPath {j v} (path : ScalarPath base j s v events t) :
    Replay (images base) s events t := by
  cases path with
  | @leaf j s v b f =>
    exact Replay.append (embed_main f.launch) (embed_field (j := j) f.start.input.right f.child)
  | power f => exact Replay.append (embed_main f.launch) (embed_affine f.child)

theorem scalarRun {js v} (path : ScalarRun base js s v events t) :
    Replay (images base) s events t := by
  induction path with
  | done => exact .nil _
  | next p _ ih => exact Replay.append (scalarPath p) ih

theorem pointPath {j k q} (path : PointPath base s j k q events t) :
    Replay (images base) s events t := by
  cases path with
  | run p l m n =>
    exact Replay.append (Replay.append (Replay.append (Replay.append (embed_main p.launch) (embed_multiply p.child))
      (Replay.append (embed_main l.launch) (embed_multiply l.child)))
      (Replay.append (embed_main m.launch) (embed_multiply m.child)))
      (Replay.append (embed_main n.launch) (embed_affine n.child))

theorem calculation {r z e q} (path : Calculation base s r z e q events t) :
    Replay (images base) s events t := by
  cases path with
  | run f g _ => exact Replay.append (scalarRun f) (pointPath g)

theorem computation {d q} (path : Computation base s d q events t) :
    Replay (images base) s events t := by
  cases path with
  | rejected w _ => exact embed_main w.path
  | full w m =>
    cases m with
    | done calls c _ => exact Replay.append (embed_main w.path) (Replay.append (calculation calls) (embed_main c.replay))

theorem decision {d key} (path : Decision base s d key events t) :
    Replay (images base) s events t := by
  cases path with
  | invalid _ => exact .nil _
  | valid _ h => exact (computation h)

theorem verifyPath (path : VerifyPath base s events t) :
    Replay (images base) s events t := by
  cases path with
  | done h p l =>
    have w := ((h.cross p).ready l).1
    exact Replay.append (Replay.append (Replay.append (Replay.append (embed_main h.toLaunch.replay) (embed_lift p.run))
      (embed_main (h.keyStart p).replay)) (decision l)) (embed_main w.run.1)

end Discv5.IDVerify.Supplier.RISCV64
