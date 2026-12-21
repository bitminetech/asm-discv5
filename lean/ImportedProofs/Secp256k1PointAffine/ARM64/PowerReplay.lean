import ImportedProofs.Secp256k1PointAffine.ARM64.Replay
import ImportedProofs.Discv5MessageDecrypt.ARM64.PermissionReplay
import Proofs.P256ModPow.ARMResult

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (BorrowScope)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow viewMemory viewMemory_refines idle)

abbrev PowerInvocation (base : Word) := Crypto.P256.ModPow.ARM64.Invocation (powBase base)

noncomputable def powerView (base : Word) (s : Arm64.State) : Arm64.State :=
  s.setMem (viewMemory (Crypto.P256.ModPow.ARM64.scopeAt (powBase base) s) s.mem)

theorem powerView_scope (base : Word) (s : Arm64.State) :
    Crypto.P256.ModPow.ARM64.scopeAt (powBase base) (powerView base s) =
      Crypto.P256.ModPow.ARM64.scopeAt (powBase base) s := rfl

theorem powerView_projection (base : Word) (s : Arm64.State) :
    CPUProjection (powerView base s) = CPUProjection s := by
  cases s
  rfl

structure PowerReplayResult {base : Word} (call : PowerInvocation base) (actual out : Arm64.State)
    (parent : BorrowScope) : Prop where
  live : out.status = .Running
  cpu : CPUProjection call.returned = CPUProjection out
  memory : PermissionRefines (Crypto.P256.ModPow.ARM64.scopeAt (powBase base) call.cpu).protected
    call.returned.mem out.mem
  frame : ∀ p, parent.protected p → ¬(Crypto.P256.ModPow.ARM64.scopeAt (powBase base) call.cpu).exclusive p →
    out.mem.cells p = actual.mem.cells p

attribute [local irreducible] Crypto.P256.ModPow.ARM64.Invocation.returned
attribute [local irreducible] Crypto.P256.ModPow.ARM64.Invocation.trace

private theorem projected_refines {base : Word} {serial actual : Arm64.State}
    (view : serial = powerView base actual)
    (stable : ∀ p, (Crypto.P256.ModPow.ARM64.scopeAt (powBase base) actual).protected p →
      actual.mem.isLazyFree p = false) :
    PermissionRefines (Crypto.P256.ModPow.ARM64.scopeAt (powBase base) serial).protected serial.mem actual.mem := by
  subst serial
  rw [powerView_scope]
  exact viewMemory_refines _ _ stable

private theorem child_borrow {base : Word} {serial actual : Arm64.State} {parent : BorrowScope}
    (view : serial = powerView base actual)
    (loans : ChildBorrow parent (Crypto.P256.ModPow.ARM64.scopeAt (powBase base) actual)) :
    ChildBorrow parent (Crypto.P256.ModPow.ARM64.scopeAt (powBase base) serial) := by
  subst serial
  rwa [powerView_scope]

private theorem run_in_actual {base : Word} {serial done actual : Arm64.State} {events : List InstructionObservation}
    {parent child : BorrowScope} (run : LinkedExecution (images base) serial events done)
    (loans : ChildBorrow parent child)
    (permissions : Crypto.HMACSHA256.ARM64.ScopedPermissions child serial.mem)
    (cpu : CPUProjection serial = CPUProjection actual)
    (view : PermissionRefines child.protected serial.mem actual.mem)
    (live : done.status = .Running) :
    ∃ out, LinkedExecution (images base) actual events out ∧ out.status = .Running ∧
      CPUProjection done = CPUProjection out ∧
      PermissionRefines child.protected done.mem out.mem ∧
      (∀ p, parent.protected p → ¬child.exclusive p → out.mem.cells p = actual.mem.cells p) := by
  obtain ⟨out, schedule, cpuOut, memoryOut, frame⟩ :=
    Discv5.MessageDecrypt.ARM64.LinkedExecution.schedule_refined run loans (idle parent) permissions 0 actual cpu view
  have running : out.status = .Running :=
    (congrArg Arm64.State.status cpuOut).symm.trans live
  exact ⟨out, Discv5.MessageDecrypt.ARM64.LinkedSchedule.idle_execution schedule running,
    running, cpuOut, memoryOut, frame⟩

theorem power_replay_actual {base : Word} (call : PowerInvocation base) (actual : Arm64.State)
    (parent : BorrowScope)
    (admitted : call.cpu = powerView base actual)
    (loans : ChildBorrow parent (Crypto.P256.ModPow.ARM64.scopeAt (powBase base) actual))
    (stable : ∀ p, (Crypto.P256.ModPow.ARM64.scopeAt (powBase base) actual).protected p →
      actual.mem.isLazyFree p = false) :
    ∃ out, LinkedExecution (images base) actual call.trace out ∧ PowerReplayResult call actual out parent := by
  have cpu : CPUProjection call.cpu = CPUProjection actual :=
    (congrArg CPUProjection admitted).trans (powerView_projection base actual)
  have lifted : LinkedExecution (images base) call.cpu call.trace call.returned :=
    pow_replay call.execution
  obtain ⟨out, execution, live, cpuOut, memoryOut, frame⟩ :=
    run_in_actual lifted (child_borrow admitted loans) call.permissions cpu
      (projected_refines admitted stable) call.returned_status
  exact ⟨out, execution, ⟨live, cpuOut, memoryOut, frame⟩⟩

end Discv5.Imported.Secp256k1PointAffine.ARM64
