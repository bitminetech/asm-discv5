import ImportedProofs.Secp256k1PointMul.ARM64.Control
import ImportedProofs.Secp256k1PointMul.ARM64.Shared

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside
  writeWords_canRead writeWords_canWrite read64_eq_of_cells)

def wordOffset (i : Nat) : Word := BitVec.ofNat 64 (8 * i)

def selectCode : List Arm64.Instr :=
  [.ldr .W64 .X64 false .x12 (.RegOffset .sp .x9 .UXTX 0),
   .ldr .W64 .X64 false .x13 (.RegOffset .x11 .x9 .UXTX 0),
   .logicalShift .W64 .EOR .x13 .x13 .x12 .LSL 0,
   .logicalShift .W64 .AND .x13 .x13 .x10 .LSL 0,
   .logicalShift .W64 .EOR .x12 .x12 .x13 .LSL 0,
   .str .X64 .x12 (.RegOffset .sp .x9 .UXTX 0),
   .addSubImm .W64 .ADD .x9 .x9 8 false,
   .addSubImm .W64 .SUBS .xzr .x9 96 false, selectionLatch]

theorem select_checked : checkStraightLine program selectOffset selectCode = true :=
  by decide +kernel

def selectWord (s : Arm64.State) := runDecoded selectCode s
def selectAddress (s : Arm64.State) := s.sp + s.readReg64 .x9
def selectOther (s : Arm64.State) := s.readReg64 .x11 + s.readReg64 .x9

structure SelectGrant (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  left : s.mem.canRead (selectAddress s) 8 = true
  right : s.mem.canRead (selectOther s) 8 = true
  write : s.mem.canWrite (selectAddress s) 8 = true

structure SelectView (s out : Arm64.State) (bit : Bool) (i : Fin 12) : Prop where
  mem : out.mem = s.mem.write64 (selectAddress s) (s.mem.read64 (if bit then selectOther s else selectAddress s))
  cursor : out.readReg64 .x9 = wordOffset (i.val + 1)
  mask : out.readReg64 .x10 = s.readReg64 .x10
  candidate : out.readReg64 .x11 = s.readReg64 .x11
  destination : out.readReg64 .x19 = s.readReg64 .x19
  scalar : out.readReg64 .x20 = s.readReg64 .x20
  index : out.readReg64 .x21 = s.readReg64 .x21
  platform : out.readReg64 .x18 = s.readReg64 .x18
  stack : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc + (if i.val + 1 < 12 then 0#64 else 36#64)

private theorem chooseWord (a b : Word) (bit : Bool) :
    a ^^^ ((b ^^^ a) &&& (if bit then -1#64 else 0#64)) = if bit then b else a := by
  cases bit
  · simp
  · change a ^^^ ((b ^^^ a) &&& BitVec.allOnes 64) = b
    rw [BitVec.and_allOnes, BitVec.xor_comm b a, ← BitVec.xor_assoc]
    simp

private theorem indexBump (i : Fin 12) : wordOffset i.val + 8#64 = wordOffset (i.val + 1) := by
  unfold wordOffset
  rw [Nat.mul_succ, BitVec.ofNat_add]

private theorem selectFlag (i : Fin 12) :
    Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (wordOffset (i.val + 1)) 18446744073709551519#64 true).2 =
      decide (i.val + 1 < 12) := by revert i; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
set_option linter.unusedSimpArgs false in
theorem selectWord_effect (s : Arm64.State) (i : Fin 12) (bit : Bool) (ready : SelectGrant s)
    (cursor : s.readReg64 .x9 = wordOffset i.val)
    (mask : s.readReg64 .x10 = if bit then -1#64 else 0#64) :
    SelectView s (selectWord s) bit i := by
  obtain ⟨aligned, left, right, write⟩ := ready
  unfold Arm64.State.spAligned at aligned
  have idx : s.regs.regs 9#5 = wordOffset i.val := cursor
  have maskBits : s.regs.regs 10#5 = if bit then -1#64 else 0#64 := mask
  simp (config := {decide := true}) [selectAddress, selectOther, Arm64.State.readReg64, Arm64.RegFile.read,
    idx] at left right write
  by_cases more : i.val + 1 < 12 <;> constructor <;>
    simp (config := {decide := true}) [selectWord, selectCode, selectionLatch, selectAddress, selectOther, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execLogicalShift, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode,
      Arm64.extendVal, Arm64.State.spAligned, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem, Arm64.State.setPState,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      addWithCarry64_add, aligned, left, right, write, idx, maskBits, indexBump, selectFlag,
      more, BitVec.add_assoc]
  all_goals
    let l := s.sp + wordOffset i.val
    let r := s.readReg64 .x11 + wordOffset i.val
    have result := chooseWord (s.mem.read64 l) (s.mem.read64 r) bit
    change s.mem.write64 l (s.mem.read64 l ^^^ ((s.mem.read64 r ^^^ s.mem.read64 l) &&&
      (if bit then -1#64 else 0#64))) = s.mem.write64 l (s.mem.read64 (if bit then r else l))
    rw [result]
    cases bit <;> rfl

def selectPrefix (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => selectWord (selectPrefix s n)

def selectedFieldWord (s : Arm64.State) (bit : Bool) (i : Nat) :=
  s.mem.read64 (s.sp + wordOffset i + if bit then 96#64 else 0#64)

structure SelectInput (s : Arm64.State) (bit : Bool) : Prop where
  aligned : s.spAligned = true
  initial : s.readReg64 .x9 = 0#64
  mask : s.readReg64 .x10 = if bit then -1#64 else 0#64
  candidate : s.readReg64 .x11 = s.sp + 96
  readable : ∀ i : Fin 12, s.mem.canRead (s.sp + wordOffset i.val) 8 = true
  right : ∀ i : Fin 12, s.mem.canRead (s.sp + 96#64 + wordOffset i.val) 8 = true
  write : ∀ i : Fin 12, s.mem.canWrite (s.sp + wordOffset i.val) 8 = true

structure SelectPrefixView (s out : Arm64.State) (n : Nat) (bit : Bool) : Prop where
  memory : out.mem = writeWords s.mem s.sp (selectedFieldWord s bit) n
  cursor : out.readReg64 .x9 = wordOffset n
  mask : out.readReg64 .x10 = s.readReg64 .x10
  candidate : out.readReg64 .x11 = s.readReg64 .x11
  destination : out.readReg64 .x19 = s.readReg64 .x19
  platform : out.readReg64 .x18 = s.readReg64 .x18
  scalar : out.readReg64 .x20 = s.readReg64 .x20
  index : out.readReg64 .x21 = s.readReg64 .x21
  stack : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc + (if n < 12 then 0#64 else 36#64)

private theorem freshWord (s : Arm64.State) (bit : Bool) (n : Nat) (fit : n < 12) (addend : Nat) (tail : addend ≤ 96) :
    (writeWords s.mem s.sp (selectedFieldWord s bit) n).read64 (s.sp + wordOffset n + BitVec.ofNat 64 addend) =
      s.mem.read64 (s.sp + wordOffset n + BitVec.ofNat 64 addend) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem selectPrefix_effect (s : Arm64.State) (bit : Bool) (ready : SelectInput s bit) (n : Nat) (bound : n ≤ 12) :
    SelectPrefixView s (selectPrefix s n) n bit := by
  induction n with
  | zero =>
    exact ⟨rfl, ready.initial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [selectPrefix]⟩
  | succ n ih =>
    let mid := selectPrefix s n
    let i : Fin 12 := ⟨n, by omega⟩
    have prev := ih (by omega)
    have a : selectAddress mid = s.sp + wordOffset n := by rw [selectAddress, prev.stack, prev.cursor]
    have b : selectOther mid = s.sp + 96#64 + wordOffset n := by rw [selectOther, prev.candidate, ready.candidate, prev.cursor]; rfl
    have permissions : SelectGrant mid := by
      constructor
      · unfold Arm64.State.spAligned
        rw [prev.stack]
        exact ready.aligned
      · rw [a, prev.memory]
        exact writeWords_canRead _ _ _ _ _ _ (ready.readable i)
      · rw [b, prev.memory]
        exact writeWords_canRead _ _ _ _ _ _ (ready.right i)
      · rw [a, prev.memory, writeWords_canWrite]
        exact ready.write i
    have step := selectWord_effect mid i bit permissions prev.cursor (prev.mask.trans ready.mask)
    have current : mid.mem.read64 (if bit then selectOther mid else selectAddress mid) =
        selectedFieldWord s bit n := by
      rw [a, b, prev.memory]
      cases bit
      · have read := freshWord s false n (by omega) 0 (by decide)
        simpa [selectedFieldWord] using read
      · have read := freshWord s true n (by omega) 96 (by decide)
        simpa [selectedFieldWord, BitVec.add_assoc, BitVec.add_comm (wordOffset n)] using read
    change SelectPrefixView s (selectWord mid) (n + 1) bit
    refine ⟨?_, step.cursor, step.mask.trans prev.mask, step.candidate.trans prev.candidate,
      step.destination.trans prev.destination, step.platform.trans prev.platform, step.scalar.trans prev.scalar,
      step.index.trans prev.index, step.stack.trans prev.stack, step.status.trans prev.status, ?_⟩
    · rw [step.mem, current, a, prev.memory, wordOffset]
      rfl
    · rw [step.pc, prev.pc, if_pos (by omega : n < 12), BitVec.add_zero]

theorem selectPrefix_word (s : Arm64.State) (bit : Bool) (ready : SelectInput s bit) (i : Fin 12) :
    (selectPrefix s 12).mem.read64 (s.sp + wordOffset i.val) = selectedFieldWord s bit i.val := by
  rw [(selectPrefix_effect s bit ready 12 (by decide)).memory, wordOffset]
  exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Secp256k1PointDouble (montgomeryPoint)

def selectEvents (s : Arm64.State) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => selectEvents s n ++ decodedEvents selectCode (selectPrefix s n)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem select_replay {base : Word} {s : Arm64.State} (bit : Bool) (ready : SelectInput s bit)
    (pc : s.pc = base + BitVec.ofNat 64 selectOffset) (loaded : ImagesLoaded base s.mem)
    (running : s.status = .Running) (n : Nat) (bound : n ≤ 12) :
    LinkedExecution (images base) s (selectEvents s n) (selectPrefix s n) ∧ (selectEvents s n).length = 9 * n := by
  induction n with
  | zero => exact ⟨.nil _ running, rfl⟩
  | succ n ih =>
    obtain ⟨prior, length⟩ := ih (by omega)
    have before := selectPrefix_effect s bit ready n (by omega)
    have after := selectPrefix_effect s bit ready (n + 1) bound
    have here : (selectPrefix s n).pc = base + BitVec.ofNat 64 selectOffset := by
      rw [before.pc, if_pos (by omega : n < 12), BitVec.add_zero, pc]
    have next := wrapper_fragment select_checked here (loaded_after prior loaded)
      (after.status.trans running)
    refine ⟨prior.append next, ?_⟩
    rw [selectEvents, List.length_append, decodedEvents_length, length, Nat.mul_succ]
    rfl

theorem select_input {base : Word} {inv : Invocation base} {s : Arm64.State} {bit : Bool}
    (active : Active inv s) (initial : s.readReg64 .x9 = 0)
    (mask : s.readReg64 .x10 = if bit then -1#64 else 0#64)
    (candidate : s.readReg64 .x11 = s.sp + 96) : SelectInput s bit := by
  let acc := localRegion inv.cpu .accumulator
  let cand := localRegion inv.cpu .candidate
  have atAcc : acc.base = s.sp := by
    change (localRegion inv.cpu .accumulator).base = s.sp
    rw [local_base, active.stackAt]
    simp [Local.offset, coreSP]
  have atCand : cand.base = s.sp + 96#64 := by
    change (localRegion inv.cpu .candidate).base = s.sp + 96#64
    rw [local_base, active.stackAt]
    rfl
  have fits (i : Fin 12) : 8 * i.val + 8 ≤ 96 := by have := i.isLt; omega
  refine ⟨active.aligned, initial, mask, candidate, ?_, ?_, ?_⟩
  · intro i
    rw [← atAcc]
    exact caller_region_read _ _ (local_valid inv.stackValid .accumulator)
      (active.read (fun p hp => inv.stackRead p (local_inside inv.stackValid _ _ hp))) _ _ (fits i)
  · intro i
    rw [← atCand]
    exact caller_region_read _ _ (local_valid inv.stackValid .candidate)
      (active.read (fun p hp => inv.stackRead p (local_inside inv.stackValid _ _ hp))) _ _ (fits i)
  · intro i
    rw [← atAcc]
    exact caller_region_write _ _ (local_valid inv.stackValid .accumulator)
      (active.write (fun p hp => inv.stackWrite p (local_inside inv.stackValid _ _ hp))) _ _ (fits i)

theorem selection_frame {base : Word} {inv : Invocation base} {s : Arm64.State} {bit : Bool}
    (active : Active inv s) (ready : SelectInput s bit) (p : Word)
    (outside : ¬(localRegion inv.cpu .accumulator).Contains p) :
    (selectPrefix s 12).mem.cells p = s.mem.cells p := by
  rw [(selectPrefix_effect s bit ready 12 (by decide)).memory]
  apply writeWords_outside
  have atAcc : (localRegion inv.cpu .accumulator).base = s.sp := by
    rw [local_base, active.stackAt]
    simp [Local.offset, coreSP]
  change 96 ≤ (p - s.sp).toNat
  rw [← atAcc]
  exact caller_outside_delta _ (local_valid inv.stackValid _) p outside

attribute [local irreducible] selectPrefix

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem selectValues (s : Arm64.State) (bit : Bool) (ready : SelectInput s bit)
    (coordinate : Fin 3) :
    ValueAt (selectPrefix s 12).mem (s.sp + BitVec.ofNat 64 (32 * coordinate.val)) =
      ValueAt s.mem (s.sp + BitVec.ofNat 64 (32 * coordinate.val) + if bit then 96#64 else 0#64) := by
  have each (i : Fin 4) :
      (selectPrefix s 12).mem.read64
        (s.sp + BitVec.ofNat 64 (32 * coordinate.val) + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (s.sp + BitVec.ofNat 64 (32 * coordinate.val) +
        (if bit then 96#64 else 0#64) + BitVec.ofNat 64 (8 * i.val)) := by
    let index : Fin 12 := ⟨4 * coordinate.val + i.val, by
      have := coordinate.isLt
      have := i.isLt
      omega⟩
    have written := selectPrefix_word s bit ready index
    have address : wordOffset index.val = BitVec.ofNat 64 (32 * coordinate.val) +
        BitVec.ofNat 64 (8 * i.val) := by
      rw [wordOffset, ← BitVec.ofNat_add]
      congr 1
      change 8 * (4 * coordinate.val + i.val) = _
      omega
    rw [address] at written
    simpa only [selectedFieldWord, address, BitVec.add_assoc, BitVec.add_comm
      (BitVec.ofNat 64 (8 * i.val))] using written
  have w0 := each 0
  let a := s.sp + BitVec.ofNat 64 (32 * coordinate.val)
  let b := a + if bit then 96#64 else 0#64
  have w1 : (selectPrefix s 12).mem.read64 (a + 8#64) = s.mem.read64 (b + 8#64) := each 1
  have w2 : (selectPrefix s 12).mem.read64 (a + 16#64) = s.mem.read64 (b + 16#64) := each 2
  have w3 : (selectPrefix s 12).mem.read64 (a + 24#64) = s.mem.read64 (b + 24#64) := each 3
  have first : (selectPrefix s 12).mem.read64 a = s.mem.read64 b := by
    simpa only [a, b, Fin.val_zero, Nat.mul_zero, BitVec.add_zero] using w0
  change (readLimbs (selectPrefix s 12).mem a).value = (readLimbs s.mem b).value
  unfold readLimbs
  rw [first, w1, w2, w3]

theorem select_values (s : Arm64.State) (bit : Bool) (ready : SelectInput s bit) :
    let t := selectPrefix s 12
    let p := s.sp + if bit then 96#64 else 0#64
    ValueAt t.mem s.sp = ValueAt s.mem p ∧
      ValueAt t.mem (s.sp + 32) = ValueAt s.mem (p + 32) ∧
      ValueAt t.mem (s.sp + 64) = ValueAt s.mem (p + 64) := by
  cases bit
  · exact ⟨by simpa using selectValues s false ready 0,
      by simpa using selectValues s false ready 1,
      by simpa using selectValues s false ready 2⟩
  · exact ⟨by simpa using selectValues s true ready 0,
      by simpa [BitVec.add_assoc] using selectValues s true ready 1,
      by simpa [BitVec.add_assoc] using selectValues s true ready 2⟩

end Discv5.Imported.Secp256k1PointMul.ARM64
