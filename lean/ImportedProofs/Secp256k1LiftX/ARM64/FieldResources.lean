import ImportedProofs.Secp256k1LiftX.ARM64.PowerGeometry
import ImportedProofs.Secp256k1LiftX.Arithmetic
import Proofs.P256PointLoad.WordMemory

namespace Discv5.Imported.Secp256k1LiftX.ARM64

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModPow.ARM64 (limbs_preserved cells_preserved)
open Crypto.P256.ModPow.ARM64 (readable_block writable_block)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldAccess fieldValue fieldCode fieldRun)

inductive LimbSlot where
  | rawX | radicand | candidate | scratch | one | zero
  | pointX | pointY | pointZ
  | prime | montgomeryOne | montgomeryR2 | montgomerySeven | exponent
  deriving DecidableEq

def LimbSlot.region (slot : LimbSlot) (initial : State) : Region :=
  match slot with
  | .rawX => regionSlice (frameRegion initial) 160 32
  | .radicand => regionSlice (frameRegion initial) 192 32
  | .candidate => regionSlice (frameRegion initial) 224 32
  | .scratch => regionSlice (frameRegion initial) 256 32
  | .one => regionSlice (frameRegion initial) 288 32
  | .zero => regionSlice (frameRegion initial) 320 32
  | .pointX => regionSlice (outputRegion initial) 0 32
  | .pointY => regionSlice (outputRegion initial) 32 32
  | .pointZ => regionSlice (outputRegion initial) 64 32
  | .prime => regionSlice (linkedRegion initial.pc) modulusOffset 32
  | .montgomeryOne => regionSlice (linkedRegion initial.pc) (modulusOffset + 40) 32
  | .montgomeryR2 => regionSlice (linkedRegion initial.pc) (modulusOffset + 72) 32
  | .montgomerySeven => regionSlice (linkedRegion initial.pc) sevenOffset 32
  | .exponent => regionSlice (linkedRegion initial.pc) exponentOffset 32

def LimbSlot.contents (slot : LimbSlot) (initial current : State) :=
  readLimbs current.mem (slot.region initial).base

def Call.slots (site : Call) : LimbSlot × LimbSlot × LimbSlot :=
  match site with
  | .encodeX => (.pointX, .rawX, .montgomeryR2)
  | .squareX => (.radicand, .pointX, .pointX)
  | .cubeX => (.radicand, .radicand, .pointX)
  | .addSeven => (.radicand, .radicand, .montgomerySeven)
  | .squareRoot => (.candidate, .radicand, .exponent)
  | .squareY => (.scratch, .candidate, .candidate)
  | .decodeY => (.scratch, .candidate, .one)
  | .negateY => (.candidate, .zero, .candidate)

structure WorkingRegisters (initial current : State) : Prop where
  stack : current.sp = initial.sp - 288#64
  output : current.readReg64 .x19 = (outputRegion initial).base
  table : current.readReg64 .x28 = (LimbSlot.prime.region initial).base

theorem Call.uses_slots (site : Call) {initial current : State}
    (pc : current.pc = initial.pc + BitVec.ofNat 64 (site.offset - 16))
    (registers : WorkingRegisters initial current) :
    site.arguments current = ((site.slots.1.region initial).base,
      (site.slots.2.1.region initial).base, (site.slots.2.2.region initial).base) := by
  cases site <;> simp only [Call.arguments, Call.slots, LimbSlot.region, registers.stack,
    registers.output, registers.table, pc, regionSlice, frameRegion, outputRegion, linkedRegion,
    Crypto.HMACSHA256.stackRegion, Call.offset, modulusOffset, sevenOffset, exponentOffset,
    BitVec.add_assoc, BitVec.add_zero] <;>
    repeat' first | apply Prod.ext | rfl | bv_omega

structure FieldResources (initial current : State) : Prop where
  registers : WorkingRegisters initial current
  frame : Writable current.mem (frameRegion initial)
  output : Writable current.mem (outputRegion initial)
  image : Readable current.mem (linkedRegion initial.pc)
  frameImage : (frameRegion initial).Disjoint (linkedRegion initial.pc)
  outputImage : (outputRegion initial).Disjoint (linkedRegion initial.pc)
  modulusWord : (LimbSlot.prime.contents initial current).value = prime
  inverseWord : current.mem.read64 ((LimbSlot.prime.region initial).base + 32#64) =
    0xd838091dd2253531#64

private theorem read_at {s : State} {parent : Region} (r : Readable s.mem parent) (off : Nat)
    (fits : off + 32 ≤ parent.bytes) :
    ReadBlock s.mem (regionSlice parent off 32).base :=
  readable_block s.mem parent off r.valid r.bytes fits

private theorem write_at {s : State} {parent : Region} (r : Writable s.mem parent) (off : Nat)
    (fits : off + 32 ≤ parent.bytes) :
    WriteBlock s.mem (regionSlice parent off 32).base :=
  writable_block s.mem parent off r.toReadable.valid r.writes fits

theorem FieldResources.readSlot {initial current : State} (r : FieldResources initial current)
    (slot : LimbSlot) : ReadBlock current.mem (slot.region initial).base := by
  cases slot <;> first
    | exact read_at r.frame.toReadable _ (by change _ ≤ 448; decide)
    | exact read_at r.output.toReadable _ (by change _ ≤ 96; decide)
    | exact read_at r.image _ (by change _ ≤ exponentOffset + 32; decide)

theorem FieldResources.writeSlot {initial current : State} (r : FieldResources initial current)
    (site : Call) :
    WriteBlock current.mem (site.slots.1.region initial).base := by
  cases site <;> first
    | exact write_at r.frame _ (by change _ ≤ 448; decide)
    | exact write_at r.output _ (by change _ ≤ 96; decide)

theorem FieldResources.arithmeticAccess {initial current : State} (r : FieldResources initial current)
    (site : Call) (op : FieldOp)
    (pc : current.pc = initial.pc + BitVec.ofNat 64 (site.offset - 16))
    (rhs : (site.slots.2.2.contents initial current).value < prime) :
    fieldAccess op (site.enteredState current) := by
  let child := site.enteredState current
  have jump : CallEntered site initial.pc current child := site.entered current initial.pc pc
  have address := site.uses_slots pc r.registers
  have left : ReadBlock child.mem (child.readReg64 .x1) := by
    rw [jump.memory, jump.x1, address]
    exact r.readSlot _
  have right : ReadBlock child.mem (child.readReg64 .x2) := by
    rw [jump.memory, jump.x2, address]
    exact r.readSlot _
  have table : ReadBlock child.mem (child.readReg64 .x3) := by
    rw [jump.memory, jump.x3, r.registers.table]
    exact r.readSlot .prime
  have dest : WriteBlock child.mem (child.readReg64 .x0) := by
    rw [jump.memory, jump.x0, address]
    exact r.writeSlot site
  cases op
  · have inverse : child.mem.canRead (child.readReg64 .x3 + 32#64) 8 = true := by
      rw [jump.memory, jump.x3, r.registers.table]
      change current.mem.canRead ((linkedRegion initial.pc).base + BitVec.ofNat 64 modulusOffset + 32#64) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_read _ _ r.image.valid r.image.bytes (modulusOffset + 32) 8
        (by change _ ≤ exponentOffset + 32; decide)
    have inverseNumeric : Crypto.P256.ModMul.ARM64.inverse child = 0xd838091dd2253531 := by
      unfold Crypto.P256.ModMul.ARM64.inverse
      rw [jump.memory, jump.x3, r.registers.table, r.inverseWord]
      rfl
    have modulusNumeric : (readLimbs child.mem (child.readReg64 .x3)).value = prime := by
      rw [jump.memory, jump.x3, r.registers.table]
      exact r.modulusWord
    refine ⟨left, right, table, inverse, ?_, dest, ?_⟩
    · rw [modulusNumeric, inverseNumeric]
      exact modulus_inverse
    · rw [modulusNumeric, jump.memory, jump.x2, address]
      exact rhs
  · exact ⟨left, right, table, dest⟩
  · exact ⟨left, right, table, dest⟩

private theorem Call.destinationValid (site : Call) {initial current : State}
    (r : FieldResources initial current) : (site.slots.1.region initial).Valid := by
  cases site <;> first
    | exact regionSlice_valid _ _ _ r.frame.toReadable.valid (by change _ ≤ 448; decide)
    | exact regionSlice_valid _ _ _ r.output.toReadable.valid (by change _ ≤ 96; decide)

private theorem Call.destinationSeparate (site : Call) {initial current : State}
    (r : FieldResources initial current) : (site.slots.1.region initial).Disjoint (linkedRegion initial.pc) := by
  cases site <;> first
    | exact disjoint_subsets r.frameImage
        (regionSlice_inside _ _ _ r.frame.toReadable.valid (by change _ ≤ 448; decide)) (fun _ h => h)
    | exact disjoint_subsets r.outputImage
        (regionSlice_inside _ _ _ r.output.toReadable.valid (by change _ ≤ 96; decide)) (fun _ h => h)

private theorem Call.limbWidth (site : Call) (initial : State) :
    (site.slots.1.region initial).bytes = 32 := by cases site <;> rfl

private theorem writable_after_assign {m : Arm64.Memory} {r : Region} (p : Word)
    (value : Words) (h : Writable m r) : Writable (writeLimbs m p value) r :=
  ⟨⟨h.toReadable.valid, fun a hit => writeWords_canRead _ _ _ _ _ _ (h.toReadable.bytes a hit)⟩,
    fun a hit => (writeWords_canWrite _ _ _ _ _ _).trans (h.writes a hit)⟩

theorem FieldResources.after_write {initial before after : State} (r : FieldResources initial before)
    (dst : Region) (valid : dst.Valid) (width : 32 ≤ dst.bytes)
    (separate : dst.Disjoint (linkedRegion initial.pc))
    (newValue : Words) (registers : WorkingRegisters initial after)
    (store : after.mem = writeLimbs before.mem dst.base newValue) :
    FieldResources initial after := by
  refine ⟨registers, ?_, ?_, ⟨r.image.valid, ?_⟩, r.frameImage, r.outputImage, ?_, ?_⟩
  · rw [store]
    exact writable_after_assign _ _ r.frame
  · rw [store]
    exact writable_after_assign _ _ r.output
  · intro p hp
    rw [store]
    exact writeWords_canRead _ _ _ _ _ _ (r.image.bytes p hp)
  · rw [LimbSlot.contents, store]
    change (readLimbs (writeLimbs before.mem dst.base newValue)
      ((linkedRegion initial.pc).base + BitVec.ofNat 64 modulusOffset)).value = _
    rw [limbs_preserved _ _ _ _ modulusOffset width (by change _ ≤ exponentOffset + 32; decide)
      valid r.image.valid separate]
    exact r.modulusWord
  · rw [store]
    change (writeLimbs before.mem dst.base newValue).read64
      ((linkedRegion initial.pc).base + BitVec.ofNat 64 modulusOffset + 32#64) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have word := Crypto.BlsFp2Add.word_read_after_disjoint_writes before.mem dst
      (linkedRegion initial.pc) (wordAt newValue) 4 width valid r.image.valid separate
      (modulusOffset + 32) (by change _ ≤ exponentOffset + 32; decide)
    rw [writeLimbs, word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact r.inverseWord

structure FieldSiteEffect (initial before after : State) (site : Call) (op : FieldOp) : Prop where
  pc : after.pc = initial.pc + BitVec.ofNat 64 (site.offset + 4)
  live : after.status = .Running
  parity : after.readReg64 .x21 = before.readReg64 .x21
  resource : FieldResources initial after
  number : (site.slots.1.contents initial after).value = fieldValue op prime
    (site.slots.2.1.contents initial before).value (site.slots.2.2.contents initial before).value
  frame : ∀ p, ¬ (site.slots.1.region initial).Contains p → after.mem.cells p = before.mem.cells p

def Call.fieldEvents (site : Call) (op : FieldOp) (s : State) : List InstructionObservation :=
  site.headEvents s ++ Crypto.HMACSHA256.ARM64.decodedEvents
    (Crypto.P256.PointLoad.ARM64.fieldCode op) (site.enteredState s)

def Call.fieldReturned (site : Call) (op : FieldOp) (s : State) : State :=
  fieldRun op (site.enteredState s)

theorem FieldResources.execute_site_exact {initial before : State} (r : FieldResources initial before)
    (site : Call) (op : FieldOp) (kind : site.child = fieldChild op)
    (pc : before.pc = initial.pc + BitVec.ofNat 64 (site.offset - 16))
    (code : (Discv5.Imported.Secp256k1LiftX.ARM64.image initial.pc).CodeLoaded before.mem)
    (callee : (images initial.pc (.arithmetic site.child)).CodeLoaded before.mem)
    (live : before.status = .Running)
    (lhs : (site.slots.2.1.contents initial before).value < prime)
    (rhs : (site.slots.2.2.contents initial before).value < prime) :
    LinkedExecution (images initial.pc) before (site.fieldEvents op before) (site.fieldReturned op before) ∧
      (site.fieldEvents op before).length ≤ 256 ∧ FieldSiteEffect initial before (site.fieldReturned op before) site op := by
  have address := site.uses_slots pc r.registers
  have modulus : (readLimbs before.mem (before.readReg64 .x28)).value = prime := by
    rw [r.registers.table]
    exact r.modulusWord
  have numericLhs : (readLimbs before.mem (site.arguments before).2.1).value <
      (readLimbs before.mem (before.readReg64 .x28)).value := by
    rwa [address, modulus]
  have numericRhs : (readLimbs before.mem (site.arguments before).2.2).value <
      (readLimbs before.mem (before.readReg64 .x28)).value := by
    rwa [address, modulus]
  obtain ⟨value, replay, effect⟩ := site.field_stage op kind pc code callee live
    (r.arithmeticAccess site op pc rhs) numericLhs numericRhs
  have memory := effect.memory
  rw [address] at memory
  have regs : WorkingRegisters initial (fieldRun op (site.enteredState before)) :=
    ⟨effect.stack.trans r.registers.stack, effect.output.trans r.registers.output,
      effect.modulus.trans r.registers.table⟩
  refine ⟨replay, site.field_length op before, ⟨effect.pc, effect.live, effect.tag,
    r.after_write _ (site.destinationValid r) (by rw [site.limbWidth initial])
      (site.destinationSeparate r) value regs memory, ?_, ?_⟩⟩
  · rw [LimbSlot.contents, Call.fieldReturned, memory, Crypto.P256.ModPow.ARM64.limbs_written,
      effect.value, address, modulus]
    rfl
  · intro p away
    rw [Call.fieldReturned, memory]
    exact cells_preserved _ _ _ _ (by rw [site.limbWidth initial]) (site.destinationValid r) away

theorem FieldResources.execute_site {initial before : State} (r : FieldResources initial before)
    (site : Call) (op : FieldOp) (kind : site.child = fieldChild op)
    (pc : before.pc = initial.pc + BitVec.ofNat 64 (site.offset - 16))
    (code : (Discv5.Imported.Secp256k1LiftX.ARM64.image initial.pc).CodeLoaded before.mem)
    (callee : (images initial.pc (.arithmetic site.child)).CodeLoaded before.mem)
    (live : before.status = .Running)
    (lhs : (site.slots.2.1.contents initial before).value < prime)
    (rhs : (site.slots.2.2.contents initial before).value < prime) :
    ∃ after events, LinkedExecution (images initial.pc) before events after ∧
      events.length ≤ 256 ∧ FieldSiteEffect initial before after site op := by
  obtain ⟨run, cost, result⟩ := r.execute_site_exact site op kind pc code callee live lhs rhs
  exact ⟨_, _, run, cost, result⟩

theorem LimbSlot.valid (slot : LimbSlot) {initial current : State}
    (r : FieldResources initial current) : (slot.region initial).Valid := by
  cases slot <;> first
    | exact regionSlice_valid _ _ _ r.frame.toReadable.valid (by change _ ≤ 448; decide)
    | exact regionSlice_valid _ _ _ r.output.toReadable.valid (by change _ ≤ 96; decide)
    | exact regionSlice_valid _ _ _ r.image.valid (by change _ ≤ exponentOffset + 32; decide)

theorem FieldSiteEffect.contents_kept {initial before after : State} {site : Call} {op : FieldOp}
    (effect : FieldSiteEffect initial before after site op) (slot : LimbSlot)
    (separate : (site.slots.1.region initial).Disjoint (slot.region initial)) :
    slot.contents initial after = slot.contents initial before := by
  have width : 0 + 32 ≤ (slot.region initial).bytes := by cases slot <;> change 0 + 32 ≤ 32 <;> decide
  have same := Crypto.P256.PointLoad.read_limbs_on (slot.valid effect.resource)
    (fun p hit => effect.frame p (fun changed => separate p ⟨changed, hit⟩)) 0 width
  simpa only [LimbSlot.contents, BitVec.add_zero] using same

end Discv5.Imported.Secp256k1LiftX.ARM64
