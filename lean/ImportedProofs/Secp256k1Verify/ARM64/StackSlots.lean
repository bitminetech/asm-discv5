import ImportedProofs.Secp256k1Verify.ARM64.Admission
import ImportedProofs.Secp256k1Decompress.ARM64.Frame
import Proofs.P256ModPow.ARMInvocation

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock writeLimbs)
open Crypto.P256.ModPow.ARM64 (readable_block writable_block)
open Secp256k1Decompress.ARM64 (serial_readable)

theorem stack_slot_address {s t : State} (sp : t.sp = s.sp - 928#64) (offset : Nat) :
    t.sp + BitVec.ofNat 64 offset = (stack s).base + BitVec.ofNat 64 (928 + offset) := by
  rw [sp, BitVec.ofNat_add]
  change s.sp - 928#64 + BitVec.ofNat 64 offset = s.sp - 1856#64 + (928#64 + BitVec.ofNat 64 offset)
  bv_omega

theorem Entry.localRead {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t)
    (sp : t.sp = s.sp - 928#64) (offset : Nat) (fits : offset + 32 ≤ 832) :
    ReadBlock t.mem (t.sp + BitVec.ofNat 64 offset) := by
  rw [stack_slot_address sp]
  apply readable_block _ _ _ h.stackGrant.toReadable.valid
  · intro p inside
    exact serial_readable run p 1 (h.stackGrant.toReadable.bytes p inside)
  · change 928 + offset + 32 ≤ 1856
    omega

theorem Entry.localWrite {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t)
    (sp : t.sp = s.sp - 928#64) (offset : Nat) (fits : offset + 32 ≤ 832) :
    WriteBlock t.mem (t.sp + BitVec.ofNat 64 offset) := by
  rw [stack_slot_address sp]
  apply writable_block _ _ _ h.stackGrant.toReadable.valid
  · intro p inside
    have perm := run.keeps_permissions p
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, ← perm] using
      h.stackGrant.writes p inside
  · change 928 + offset + 32 ≤ 1856
    omega

def localSlot (s : State) (offset size : Nat) : Region := regionSlice (stack s) (928 + offset) size

theorem local_slot_base {s t : State} (sp : t.sp = s.sp - 928#64) (offset size : Nat) :
    (localSlot s offset size).base = t.sp + BitVec.ofNat 64 offset :=
  (stack_slot_address sp offset).symm

theorem Entry.localSlotValid {s : State} (h : Entry s) (offset size : Nat) (fits : offset + size ≤ 832) :
    (localSlot s offset size).Valid :=
  regionSlice_valid _ _ _ h.stackGrant.toReadable.valid (by change 928 + offset + size ≤ 1856; omega)

theorem Entry.localSlotInside {s : State} (h : Entry s) (offset size : Nat) (fits : offset + size ≤ 832)
    (p : Word) (inside : (localSlot s offset size).Contains p) : (stack s).Contains p :=
  regionSlice_inside _ _ _ h.stackGrant.toReadable.valid (by change 928 + offset + size ≤ 1856; omega) p inside

theorem Entry.writeLocalFrame {s t : State} (h : Entry s) (sp : t.sp = s.sp - 928#64)
    (offset : Nat) (fits : offset + 32 ≤ 832) (value : Words) (p : Word)
    (outside : ¬ (localSlot s offset 32).Contains p) :
    (writeLimbs t.mem (t.sp + BitVec.ofNat 64 offset) value).cells p = t.mem.cells p := by
  rw [← local_slot_base sp offset 32]
  unfold writeLimbs
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (h.localSlotValid offset 32 fits) p outside)

end Discv5.Imported.Secp256k1Verify.ARM64
