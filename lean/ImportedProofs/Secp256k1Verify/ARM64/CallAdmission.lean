import ImportedProofs.Secp256k1Verify.ARM64.SignaturePath
import ImportedProofs.Secp256k1Verify.ARM64.Multiply

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs writeLimbs)
open Crypto.P256.ModPow.ARM64 (readable_block)
open Crypto.P256.ModMul.ARM64 (Operands inverse)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Secp256k1Decompress.ARM64 (serial_readable)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem BodyFrame.afterLocalStore {s t u : State} (frame : BodyFrame s t) (h : Entry s)
    (sp : t.sp = s.sp - 928#64) (off : Nat) (fits : off + 32 ≤ 832) (words : Words)
    (memory : u.mem = writeLimbs t.mem (t.sp + BitVec.ofNat 64 off) words) :
    BodyFrame s u := by
  apply frame.transfer
  intro p hp
  rw [memory]
  apply h.writeLocalFrame sp off fits
  intro hit
  rcases hp with saved | outside
  · exact regionSlices_disjoint _ (928 + off) 32 1760 96 h.stackGrant.toReadable.valid
      (by omega) (by decide : 1760 + 96 ≤ 1856) p ⟨hit, spilled_slice s ▸ saved⟩
  · exact outside (h.localSlotInside off 32 fits p hit)

theorem Entry.linkedWord {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (off : Nat) (fits : off + 8 ≤ 0x1418) :
    t.mem.canRead (s.pc + BitVec.ofNat 64 off) 8 = true :=
  serial_readable run _ _ (caller_region_read _ _ h.imageGrant.valid h.imageGrant.bytes off 8 fits)

theorem Entry.linkedBlock {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (off : Nat) (fits : off + 32 ≤ 0x1418) :
    ReadBlock t.mem (s.pc + BitVec.ofNat 64 off) :=
  readable_block _ _ _ h.imageGrant.valid
    (fun p inside => serial_readable run p 1 (h.imageGrant.bytes p inside)) fits

theorem Entry.linkedCells {s t : State} (h : Entry s) (frame : BodyFrame s t)
    (p : Word) (inside : (linked s).Contains p) : t.mem.cells p = s.mem.cells p :=
  frame.external p (fun stack => h.stackCode p ⟨stack, inside⟩)

theorem Entry.orderAt {s t : State} (h : Entry s) (frame : BodyFrame s t) :
    (readLimbs t.mem (s.pc + BitVec.ofNat 64 orderRecordOffset)).value = order := by
  have words := read_limbs_on h.imageGrant.valid (h.linkedCells frame) orderRecordOffset
    (by decide : orderRecordOffset + 32 ≤ 0x1418)
  exact (congrArg Words.value words).trans h.orderValue

theorem Entry.inverseAt {s t : State} (h : Entry s) (frame : BodyFrame s t) :
    (t.mem.read64 (s.pc + BitVec.ofNat 64 (orderRecordOffset + 32))).toNat = montgomeryWord := by
  have value := read_word_on h.imageGrant.valid (h.linkedCells frame) (orderRecordOffset + 32)
    (by decide : orderRecordOffset + 32 + 8 ≤ 0x1418)
  rw [show (linked s).base = s.pc from rfl] at value
  rw [value, h.orderInverse]
  decide +kernel

theorem Entry.mulOperands {s t : State} {events : List InstructionObservation} (h : Entry s) (site : Site)
    (kind : site.child = .mul) (run : LinkedExecution (images s.pc) s events t)
    (pc : t.pc = s.pc + BitVec.ofNat 64 site.argumentOffset) (sp : t.sp = s.sp - 928#64)
    (table : t.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset) (frame : BodyFrame s t)
    (reduced : (readLimbs t.mem (t.sp + BitVec.ofNat 64 site.other)).value < order) :
    Operands (site.enter t) := by
  have regs := site.operands s.pc t pc
  have orderAddress : (site.enter t).readReg64 .x3 = s.pc + BitVec.ofNat 64 orderRecordOffset := by
    rw [regs.modulus, kind]
    exact table
  have right : (site.enter t).readReg64 .x2 = t.sp + BitVec.ofNat 64 site.other := by
    rw [regs.second, kind]
  have bounds : site.destination + 32 ≤ 832 ∧ site.operand + 32 ≤ 832 ∧ site.other + 32 ≤ 832 := by
    cases site <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs.memory, regs.first]
    exact h.localRead run sp _ bounds.2.1
  · rw [regs.memory, right]
    exact h.localRead run sp _ bounds.2.2
  · rw [regs.memory, orderAddress]
    exact h.linkedBlock run orderRecordOffset (by decide)
  · rw [regs.memory, orderAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.linkedWord run (orderRecordOffset + 32) (by decide)
  · rw [Crypto.P256.ModMul.ARM64.inverse, regs.memory, orderAddress, BitVec.add_assoc, ← BitVec.ofNat_add,
      h.orderAt frame, h.inverseAt frame]
    exact modulus_record
  · rw [regs.memory, regs.destination]
    exact h.localWrite run sp _ bounds.1
  · rw [regs.memory, right, orderAddress, h.orderAt frame]
    exact reduced

theorem Entry.localWriteKeeps {s t u : State} (h : Entry s)
    (sp : t.sp = s.sp - 928#64) (newSP : u.sp = t.sp)
    (target offset : Nat) (targetFits : target + 32 ≤ 832) (offsetFits : offset + 32 ≤ 832)
    (apart : target + 32 ≤ offset ∨ offset + 32 ≤ target) (words : Words)
    (memory : u.mem = writeLimbs t.mem (t.sp + BitVec.ofNat 64 target) words) :
    readLimbs u.mem (u.sp + BitVec.ofNat 64 offset) = readLimbs t.mem (t.sp + BitVec.ofNat 64 offset) := by
  have base := local_slot_base (s := s) (t := t) sp offset 32
  have same p (hp : (localSlot s offset 32).Contains p) : u.mem.cells p = t.mem.cells p := by
    rw [memory]
    apply h.writeLocalFrame sp target targetFits
    intro hit
    rcases apart with below | above
    · exact regionSlices_disjoint _ (928 + target) 32 (928 + offset) 32 h.stackGrant.toReadable.valid
        (by omega) (by change 928 + offset + 32 ≤ 1856; omega) p ⟨hit, hp⟩
    · exact regionSlices_disjoint _ (928 + offset) 32 (928 + target) 32 h.stackGrant.toReadable.valid
        (by omega) (by change 928 + target + 32 ≤ 1856; omega) p ⟨hp, hit⟩
  have kept := read_limbs_on (h.localSlotValid offset 32 offsetFits) same 0 (by change 0 + 32 ≤ 32; decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, base] at kept
  rw [newSP]
  exact kept

end Discv5.Imported.Secp256k1Verify.ARM64
