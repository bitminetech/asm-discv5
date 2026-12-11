import ImportedProofs.Discv5MessageDecrypt.ARM64.Complete
import ImportedProofs.Discv5MessageDecrypt.ARM64.Project

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.Reference
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.AES128CTR.ARM64 (NativeReturn)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)

open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

theorem Entry.native_serial {base copy gcm calls s packet header key capacity}
    (entry : Entry base copy gcm calls s packet header key capacity) :
    ∃ out events, LinkedExecution (imageAt base copy gcm calls) s events out ∧
      events.length ≤ openBudget packet.bytes header ∧
      NativeResult s out capacity (sealed packet.bytes header).size (openMessage packet.bytes header key capacity) := by
  by_cases small : (sealed packet.bytes header).size < 17
  · obtain ⟨aligned, frameAligned, writable, frameRead⟩ := entry.save_grants
    obtain ⟨rdHeader, rdPacket, headerCount, packetCount⟩ := entry.readCountFields
    obtain ⟨_, _, decoded⟩ := entry.matched
    obtain ⟨out, trace, run, budget, pc, sp, live, status, memory, saved, platform, _⟩ :=
      short_native (copy := copy) (gcm := gcm) decoded small entry.pc entry.live entry.wrapperImage
        aligned frameAligned writable frameRead rdHeader rdPacket packetCount headerCount
    have stack := Writable.slice entry.stackAccess 2848 96 (show 2848 + 96 ≤ 2944 by decide)
    rw [← save_buffer_last] at stack
    refine ⟨out, trace, run, ?_, ⟨⟨pc, sp, live.trans entry.live, saved⟩, platform, ?_, ?_, ?_, ?_⟩⟩
    · dsimp only [openBudget]
      omega
    · rw [openMessage_short key capacity small]
      exact status
    · intro val none
      rw [openMessage_short key capacity small] at none
      cases none
    · intro p inside _
      have stayed := save_keeps_other_cells s stack.valid p (fun h => entry.stackMessage p ⟨entry.save_inside p h, inside⟩)
      rw [memory]
      simp [Memory.read8, stayed]
    · intro p outside _
      rw [memory]
      exact save_keeps_other_cells _ stack.valid p (fun h => outside (entry.save_inside p h))
  · exact entry.open_native_serial (Nat.le_of_not_gt small)

structure ScheduledResult (s out : State) (capacity sealedCount : Nat) (result : Nat × Option ByteList) : Prop where
  abi : NativeReturn s out
  platform : RegisterFrame platformReserved s out
  status : out.readReg64 .x0 = BitVec.ofNat 64 result.1
  output : ∀ value, result.2 = some value → value.WellFormed ∧ value.size ≤ capacity ∧
    EncodedByteList out.mem (messageBuffer s capacity).base value

  outputFrame : ∀ p, (messageBuffer s capacity).Contains p →
    ¬(outputWrites (messageBuffer s capacity).base sealedCount result.1).Contains p →
    out.mem.read8 p = s.mem.read8 p

theorem Entry.native_scheduled {base copy gcm calls s packet header key capacity}
    (entry : Entry base copy gcm calls s packet header key capacity)
    (env : BorrowEnvironment (parentScope base copy gcm s packet.size capacity) (fun _ => True)) (tick : Nat) :
    let scope := parentScope base copy gcm s packet.size capacity
    ∃ out events, LinkedSchedule (imageAt base copy gcm calls) env tick s events out ∧
      events.length ≤ openBudget packet.bytes header ∧
      ScheduledResult s out capacity (sealed packet.bytes header).size (openMessage packet.bytes header key capacity) ∧
      (∀ e ∈ events, CallAccess scope (observedAccessEvent e)) ∧
      (∀ p, scope.protected p → ¬scope.exclusive p → out.mem.cells p = s.mem.cells p) := by
  let scope := parentScope base copy gcm s packet.size capacity
  have child : ChildBorrow scope scope := ⟨fun _ => id, fun _ => id⟩
  obtain ⟨serial, events, run, size, result⟩ := entry.project.native_serial
  have permissions := projected_scoped base copy gcm s packet.size capacity
  obtain ⟨out, scheduled, registers, memory, frame⟩ := LinkedExecution.schedule_refined run child env permissions tick s
    (projection_projected base copy gcm s packet.size capacity) entry.refines
  have register (r : Reg) : out.readReg64 r = serial.readReg64 r := by
    have eq := congrArg (fun state : State => state.readReg64 r) registers.symm
    simpa only [projection_read64] using eq
  have abi : NativeReturn s out :=
    ⟨(congrArg State.pc registers).symm.trans result.abi.pc,
      (congrArg State.sp registers).symm.trans result.abi.stack,
      (congrArg State.status registers).symm.trans result.abi.running,
      fun i => (register _).trans (result.abi.saved i)⟩
  refine ⟨out, events, scheduled, size, ⟨abi, platform_transfer (projection_projected base copy gcm s packet.size capacity) registers result.platform,
    (register _).trans result.status, ?_, ?_⟩,
    run.borrowed_accesses permissions, frame⟩
  · intro value released
    obtain ⟨well, fits, encoded⟩ := result.output value released
    have held (p : BitVec 64) (h : (messageBuffer s capacity).Contains p) : scope.protected p := .inr (.inr h)
    exact ⟨well, fits, encoded_of_refines encoded well fits entry.messageAccess.valid held memory⟩
  · intro p inside untouched
    have held : scope.protected p := .inr (.inr inside)
    exact (memory.octets p held).symm.trans ((result.outputFrame p inside untouched).trans (entry.refines.octets p held))


end Discv5.MessageDecrypt.ARM64
