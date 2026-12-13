import ImportedProofs.Secp256k1Decompress.ARM64.Frame
import ImportedProofs.Discv5MessageDecrypt.ARM64.OpenEntry

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State Program)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow idle viewMemory viewMemory_scoped viewMemory_refines)
open Secp256k1Decompress.ARM64 (serial_frame)

noncomputable def scopedState (scope : BorrowScope) (s : State) : State :=
  {s with mem := viewMemory scope s.mem}

theorem scoped_state_cpu (scope : BorrowScope) (s : State) :
    CPUProjection (scopedState scope s) = CPUProjection s := rfl

structure NativeChild {Image : Type} (images : Image → Program) (scope : BorrowScope)
    (s serial out : State) (events : List InstructionObservation) : Prop where
  native : LinkedExecution images s events out
  schedule : LinkedSchedule images (idle scope) 0 s events out
  registers : CPUProjection serial = CPUProjection out
  memory : PermissionRefines scope.protected serial.mem out.mem
  frame : ∀ p, ¬ scope.exclusive p → out.mem.cells p = s.mem.cells p
  accesses : ∀ e ∈ events, CallAccess scope (observedAccessEvent e)

theorem scoped_replay {Image : Type} {images : Image → Program} {scope : BorrowScope} {s serial : State}
    {events : List InstructionObservation}
    (run : LinkedExecution images (scopedState scope s) events serial)
    (live : serial.status = .Running)
    (stable : ∀ p, scope.protected p → s.mem.isLazyFree p = false) :
    ∃ out, NativeChild images scope s serial out events := by
  have self : ChildBorrow scope scope := ⟨fun _ h => h, fun _ h => h⟩
  have rules : ScopedPermissions scope (scopedState scope s).mem := viewMemory_scoped scope s.mem
  have refined : PermissionRefines scope.protected (scopedState scope s).mem s.mem :=
    viewMemory_refines scope s.mem stable
  obtain ⟨actual, schedule, cpu, memory, _⟩ :=
    Discv5.MessageDecrypt.ARM64.LinkedExecution.schedule_refined run self (idle scope)
      rules 0 s (scoped_state_cpu scope s) refined
  have running : actual.status = .Running := (congrArg State.status cpu).symm.trans live
  have linked := Discv5.MessageDecrypt.ARM64.LinkedSchedule.idle_execution schedule running
  have accesses := run.borrowed_accesses rules
  exact ⟨actual, linked, schedule, cpu, memory, serial_frame linked _ accesses, accesses⟩

namespace NativeChild

variable {Image : Type} {images : Image → Program} {scope : BorrowScope} {s serial out : State}
variable {events : List InstructionObservation}

theorem readRegister (run : NativeChild images scope s serial out events) (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
  simpa only [projection_read64] using congrArg (fun q : State => q.readReg64 r) run.registers.symm

theorem pc (run : NativeChild images scope s serial out events) : out.pc = serial.pc := congrArg (fun p => p.pc) run.registers.symm

theorem stack (run : NativeChild images scope s serial out events) : out.sp = serial.sp := by
  simpa only [projection_sp] using congrArg (fun p => p.sp) run.registers.symm

theorem live (run : NativeChild images scope s serial out events) : out.status = serial.status := congrArg (fun p => p.status) run.registers.symm

end NativeChild

end Discv5.Imported.Secp256k1Verify.ARM64
