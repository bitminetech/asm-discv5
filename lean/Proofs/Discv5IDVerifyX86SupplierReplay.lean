import Proofs.Discv5IDVerifyX86SupplierFamily

namespace Discv5.IDVerify.Supplier.X86_64
open Crypto.Secp256k1.Verify.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open X86 Crypto.X86_64
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
attribute [local irreducible] expected Crypto.Secp256k1.Verify.reference

open Crypto.Secp256k1
open Crypto.Secp256k1.Verify (operation scalarSite scalarAt)
open Crypto.X86_64.Linked (LinkedReplay)
attribute [local irreducible] initialKey request framed tested entrance

variable {base : Val} {a : Authority} {s t : Cpu} {events : List Event}

private theorem leaf_target : ∀ j : Fin 8, (scalarAt j).right ≠ none →
    destination (operation (scalarSite j)) = 4896#64 := by
  decide +kernel

/-- Only a binary scalar operation enters the multiplier. The inverse
    uses the power code in the affine family. -/
theorem scalar_path {j v} (path : ScalarPath base a j s v events t) :
    Replay base a s events t := by
  cases path with
  | @leaf j s v b f =>
    have target : base + destination (operation (scalarSite j)) =
        (LiftX.X86_64.Image.field .mul).address (liftBase base) := by
      rw [leaf_target j (by rw [f.start.input.right]; simp)]
      simp only [LiftX.X86_64.Image.address,LiftX.X86_64.fieldBase,
        LiftX.X86_64.powerBase,liftBase,BitVec.add_assoc]
      rfl
    have child := f.child
    rw [target] at child
    exact LinkedReplay.append (Replay.main f.launch)
      (Replay.lift (LiftX.X86_64.field_linked (op := .mul) child))
  | power f => exact LinkedReplay.append (Replay.main f.launch) (Replay.affine f.child)

theorem scalar_run {js v} (path : ScalarRun base a js s v events t) :
    Replay base a s events t := by
  induction path with
  | done => exact .nil _
  | next p _ ih => exact LinkedReplay.append (scalar_path p) ih

theorem points {j k q} (path : PointPath base a s j k q events t) :
    Replay base a s events t := by
  cases path with
  | run p l m n =>
    have first := LinkedReplay.append (Replay.main p.launch) (Replay.product p.child)
    have second := LinkedReplay.append (Replay.main l.launch) (Replay.product l.child)
    have add := LinkedReplay.append (Replay.main m.launch) (Replay.product m.child)
    have affine := LinkedReplay.append (Replay.main n.launch) (Replay.affine n.child)
    exact ((first.append second).append add).append affine

theorem calculation {r z e q} (path : Calculation base a s r z e q events t) :
    Replay base a s events t := by
  cases path with
  | run f g _ => exact LinkedReplay.append (scalar_run f) (points g)

theorem computation {d q} (path : Computation base a s d q events t) :
    Replay base a s events t := by
  cases path with
  | rejected w _ => exact Replay.main w.path
  | full w m =>
    cases m with
    | done calls c _ =>
      exact LinkedReplay.append (Replay.main w.path)
        (LinkedReplay.append (calculation calls) (Replay.main c.replay))

theorem decision {d key} (path : Decision base a s d key events t) :
    Replay base a s events t := by
  cases path with
  | invalid _ => exact .nil _
  | valid _ h => exact computation h

theorem replay (path : VerifyPath base a s events t) : Replay base a s events t := by
  cases path with
  | done h p l =>
    have w := ((h.cross p).ready l).1
    have start := LinkedReplay.append (Replay.main h.toLaunch.replay) (Replay.lift p.run)
    have gate := start.append (Replay.main (h.keyStart p).replay)
    exact (gate.append (decision l)).append (Replay.main w.run.1)

end Discv5.IDVerify.Supplier.X86_64
