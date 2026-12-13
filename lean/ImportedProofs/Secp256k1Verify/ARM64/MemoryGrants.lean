import ImportedProofs.Secp256k1Verify.ARM64.CallAdmission

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid readGrant_slice writeGrant_slice)
open Secp256k1Decompress.ARM64 (serial_readable)

theorem Entry.stackReadable {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) :
    Readable t.mem (stack s) :=
  ⟨h.stackGrant.toReadable.valid, fun p hp => serial_readable run p 1 (h.stackGrant.toReadable.bytes p hp)⟩

theorem Entry.stackWritable {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) :
    Writable t.mem (stack s) :=
  ⟨h.stackReadable run, fun p hp => by
    have perm := run.keeps_permissions p
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, ← perm] using
      h.stackGrant.writes p hp⟩

theorem Entry.stackSliceRead {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (off size : Nat) (fits : off + size ≤ 1856) :
    Readable t.mem (regionSlice (stack s) off size) :=
  ⟨regionSlice_valid _ _ _ h.stackGrant.toReadable.valid fits,
    readGrant_slice _ _ _ _ h.stackGrant.toReadable.valid fits (h.stackReadable run).bytes⟩

theorem Entry.stackSliceWrite {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (off size : Nat) (fits : off + size ≤ 1856) :
    Writable t.mem (regionSlice (stack s) off size) :=
  ⟨h.stackSliceRead run off size fits,
    writeGrant_slice _ _ _ _ h.stackGrant.toReadable.valid fits (h.stackWritable run).writes⟩

theorem Entry.imageSliceRead {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (off size : Nat) (fits : off + size ≤ 0x1418) :
    Readable t.mem (regionSlice (linked s) off size) :=
  ⟨regionSlice_valid _ _ _ h.imageGrant.valid fits,
    readGrant_slice _ _ _ _ h.imageGrant.valid fits
      (fun p hp => serial_readable run p 1 (h.imageGrant.bytes p hp))⟩

theorem aligned8_add (a b : Word) (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0) :
    (a + b).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, ha, hb]

theorem Entry.localAligned {s t : State} (h : Entry s) (sp : t.sp = s.sp - 928#64) :
    t.sp.toNat % 16 = 0 := by
  rw [sp]
  exact Crypto.HMACSHA256.stackRegion_aligned s.sp 928 h.stackAligned (by decide) (by have := h.stackSize; omega)

end Discv5.Imported.Secp256k1Verify.ARM64
