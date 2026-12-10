import Proofs.Discv5ShellSendARM64LinuxAuthority
import Proofs.Discv5StoreBEARM64Contract

namespace Discv5.ShellSend.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.StoreBE.ARM64 (write8_commute write8_perm)
open Discv5.ENREndpoint.ARM64 (read32_same read64_same canRead_same)

set_option maxRecDepth 5000
set_option maxHeartbeats 3800000

def Away (a : Address) (access : Option (Address × Nat)) : Prop :=
  ∀ p n, access = some (p, n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ a

theorem cellsPatch (m : Memory) (a p : Address) (b : BitVec 8) (n : Nat)
    (apart : ∀ i < n, p + BitVec.ofNat 64 i ≠ a) :
    ∀ i < n, (m.write8 a b).cells (p + BitVec.ofNat 64 i) = m.cells (p + BitVec.ofNat 64 i) := by
  intro i hi
  simp [Memory.write8, apart i hi]

theorem permPatch (m : Memory) (a p : Address) (b : BitVec 8) (permission : Option Perm → Bool)
    (width : Nat) : (m.write8 a b).allPerm permission p width = m.allPerm permission p width := by
  induction width generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allPerm, write8_perm, ih]

theorem fetchPatch (program : Program) (s : State) (a : Address) (b : BitVec 8)
    (apart : ∀ i < 4, s.pc + BitVec.ofNat 64 i ≠ a) :
    program.fetchMem (patch s a b).mem (patch s a b).pc = program.fetchMem s.mem s.pc := by
  have word := read32_same s.pc (cellsPatch s.mem a s.pc b 4 apart)
  change program.fetchMem (s.mem.write8 a b) s.pc = _
  simp only [Program.fetchMem, Memory.canExec, permPatch, word]
  rfl

private theorem sameSized (m : Memory) (a p : Address) (b : BitVec 8) (size : MemWidth) (signed : Bool)
    (apart : ∀ i < size.bytes, p + BitVec.ofNat 64 i ≠ a) :
    (m.write8 a b).readSized size signed p = m.readSized size signed p := by
  cases size with
  | B8 =>
    have h := cellsPatch m a p b 1 apart 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    simp only [Memory.readSized, Memory.read8, h]
  | H16 =>
    have h := cellsPatch m a p b 2 apart
    simp only [Memory.readSized, Memory.read16, Memory.read8, h 0 (by decide), h 1 (by decide)]
  | W32 => simp only [Memory.readSized, read32_same p (cellsPatch m a p b 4 apart)]
  | X64 => exact read64_same p (cellsPatch m a p b 8 apart)

private theorem commutesSized (m : Memory) (a p : Address) (b : BitVec 8) (value : Address)
    (size : MemWidth) (apart : ∀ i < size.bytes, p + BitVec.ofNat 64 i ≠ a) :
    (m.write8 a b).writeSized size p value = (m.writeSized size p value).write8 a b := by
  have swapped (i : Nat) (hi : i < size.bytes) (m' : Memory) (x : BitVec 8) :
      (m'.write8 a b).write8 (p + BitVec.ofNat 64 i) x =
        (m'.write8 (p + BitVec.ofNat 64 i) x).write8 a b :=
    write8_commute _ _ _ _ _ (apart i hi).symm
  have first (m' : Memory) (x : BitVec 8) :
      (m'.write8 a b).write8 p x = (m'.write8 p x).write8 a b := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      swapped 0 (by cases size <;> decide) m' x
  cases size with
  | B8 => exact first _ _
  | H16 =>
    simp only [Memory.writeSized, Memory.write16, swapped 0 (by decide), swapped 1 (by decide)]
  | W32 =>
    simp only [Memory.writeSized, Memory.write32, swapped 0 (by decide), swapped 1 (by decide),
      swapped 2 (by decide), swapped 3 (by decide)]
  | X64 =>
    simp only [Memory.writeSized, Memory.write64, swapped 0 (by decide), swapped 1 (by decide),
      swapped 2 (by decide), swapped 3 (by decide), swapped 4 (by decide), swapped 5 (by decide),
      swapped 6 (by decide), swapped 7 (by decide)]

private theorem addrPatch (s : State) (a : Address) (b : BitVec 8) (mode : AddrMode) :
    evalAddrMode (patch s a b) mode = evalAddrMode s mode := by
  cases mode <;> rfl

private theorem alignPatch (s : State) (a : Address) (b : BitVec 8) (mode : AddrMode) :
    checkAddrSPAligned (patch s a b) mode = checkAddrSPAligned s mode := rfl

theorem scalarLoadPatch (program : Program) (s : State) (a : Address) (b : BitVec 8) (w : Width)
    (size : MemWidth) (signed : Bool) (r : Reg) (mode : AddrMode)
    (apart : ∀ i < size.bytes, (evalAddrMode s mode).1 + BitVec.ofNat 64 i ≠ a) :
    program.evalInst (.ldr w size signed r mode) (patch s a b) =
      patch (program.evalInst (.ldr w size signed r mode) s) a b := by
  have readable := canRead_same (evalAddrMode s mode).1 size.bytes (cellsPatch s.mem a _ b _ apart)
  have loaded := sameSized s.mem a _ b size signed apart
  unfold Program.evalInst
  simp only [execInstWithSvc, execLdr, alignPatch, addrPatch]
  split
  · rfl
  · change (if !(s.mem.write8 a b).canRead _ _ then _ else _) =
      patch (if !s.mem.canRead _ _ then _ else _) a b
    rw [readable]
    split
    · rfl
    · simp only [patch, State.setMem] at loaded ⊢
      rw [loaded]
      split <;> rfl

theorem scalarStorePatch (program : Program) (s : State) (a : Address) (b : BitVec 8)
    (size : MemWidth) (r : Reg) (mode : AddrMode)
    (apart : ∀ i < size.bytes, (evalAddrMode s mode).1 + BitVec.ofNat 64 i ≠ a) :
    program.evalInst (.str size r mode) (patch s a b) =
      patch (program.evalInst (.str size r mode) s) a b := by
  have memory := commutesSized s.mem a (evalAddrMode s mode).1 b (s.readReg64 r) size apart
  unfold Program.evalInst
  simp only [execInstWithSvc, execStr, alignPatch, addrPatch]
  split
  · rfl
  · change (if !(s.mem.write8 a b).canWrite _ _ then _ else _) =
      patch (if !s.mem.canWrite _ _ then _ else _) a b
    simp only [Memory.canWrite, permPatch]
    split
    · rfl
    · have value : (patch s a b).readReg64 r = s.readReg64 r := by cases r <;> rfl
      rw [value]
      change (match (evalAddrMode s mode).2 with
        | some (base, next) => (s.setMem ((s.mem.write8 a b).writeSized size (evalAddrMode s mode).1 (s.readReg64 r))).writeReg64 base next
        | none => s.setMem ((s.mem.write8 a b).writeSized size (evalAddrMode s mode).1 (s.readReg64 r))).advancePC = _
      rw [memory]
      cases eq : (evalAddrMode s mode).2 <;> rfl


private theorem splitPair {p a : Address}
    (away : ∀ i < 16, p + BitVec.ofNat 64 i ≠ a) :
    (∀ i < 8, p + BitVec.ofNat 64 i ≠ a) ∧
    (∀ i < 8, p + 8#64 + BitVec.ofNat 64 i ≠ a) := by
  refine ⟨fun i hi => away i (by omega), ?_⟩
  intro i hi
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
  exact away (8 + i) (by omega)

theorem pairLoadPatch (program : Program) (s : State) (a : Address) (b : BitVec 8)
    (left right : Reg) (mode : AddrMode)
    (apart : ∀ i < 16, (evalAddrMode s mode).1 + BitVec.ofNat 64 i ≠ a) :
    program.evalInst (.ldp .W64 false left right mode) (patch s a b) =
      patch (program.evalInst (.ldp .W64 false left right mode) s) a b := by
  let p := (evalAddrMode s mode).1
  obtain ⟨one, two⟩ := splitPair apart
  have oneRead := canRead_same p 8 (cellsPatch s.mem a p b 8 one)
  have twoRead := canRead_same (p + 8#64) 8 (cellsPatch s.mem a (p + 8#64) b 8 two)
  have first := read64_same p (cellsPatch s.mem a p b 8 one)
  have second := read64_same (p + 8#64) (cellsPatch s.mem a (p + 8#64) b 8 two)
  unfold Program.evalInst
  simp only [execInstWithSvc, execLdp, alignPatch, addrPatch]
  split
  · rfl
  · change (if !((s.mem.write8 a b).canRead p 8 && (s.mem.write8 a b).canRead (p + 8#64) 8)
      then _ else _) = patch (if !(s.mem.canRead p 8 && s.mem.canRead (p + 8#64) 8) then _ else _) a b
    rw [oneRead, twoRead]
    split
    · rfl
    · simp only [Bool.false_eq_true, ite_false, Memory.readSized]
      have first' : (patch s a b).mem.read64 p = s.mem.read64 p := first
      have second' : (patch s a b).mem.read64 (p + 8#64) = s.mem.read64 (p + 8#64) := second
      rw [first', second']
      cases eq : (evalAddrMode s mode).2 <;> rfl

theorem pairStorePatch (program : Program) (s : State) (a : Address) (b : BitVec 8)
    (left right : Reg) (mode : AddrMode)
    (apart : ∀ i < 16, (evalAddrMode s mode).1 + BitVec.ofNat 64 i ≠ a) :
    program.evalInst (.stp .W64 left right mode) (patch s a b) =
      patch (program.evalInst (.stp .W64 left right mode) s) a b := by
  let p := (evalAddrMode s mode).1
  obtain ⟨one, two⟩ := splitPair apart
  have first := commutesSized s.mem a p b (s.readReg64 left) .X64 one
  have second := commutesSized (s.mem.write64 p (s.readReg64 left)) a (p + 8#64) b (s.readReg64 right)
    .X64 two
  have memory : ((s.mem.write8 a b).write64 p (s.readReg64 left)).write64 (p + 8#64) (s.readReg64 right) =
      ((s.mem.write64 p (s.readReg64 left)).write64 (p + 8#64) (s.readReg64 right)).write8 a b := by
    change (((s.mem.write8 a b).writeSized .X64 p (s.readReg64 left)).writeSized .X64
      (p + 8#64) (s.readReg64 right)) = _
    rw [first]
    exact second
  unfold Program.evalInst
  simp only [execInstWithSvc, execStp, alignPatch, addrPatch]
  split
  · rfl
  · change (if !((s.mem.write8 a b).canWrite p 8 && (s.mem.write8 a b).canWrite (p + 8#64) 8)
      then _ else _) = patch (if !(s.mem.canWrite p 8 && s.mem.canWrite (p + 8#64) 8) then _ else _) a b
    simp only [Memory.canWrite, permPatch]
    split
    · rfl
    · have value (r : Reg) : (patch s a b).readReg64 r = s.readReg64 r := by cases r <;> rfl
      rw [value, value]
      change (match (evalAddrMode s mode).2 with
        | some (base, next) => (s.setMem (((s.mem.write8 a b).write64 p (s.readReg64 left)).write64
          (p + 8#64) (s.readReg64 right))).writeReg64 base next
        | none => s.setMem (((s.mem.write8 a b).write64 p (s.readReg64 left)).write64
          (p + 8#64) (s.readReg64 right))).advancePC = _
      rw [memory]
      cases eq : (evalAddrMode s mode).2 <;> rfl


def admits (ins : Instr) : Bool :=
  match ins with
  | .addSubImm .. | .addSubShift .. | .logicalShift .. | .moveWide .. | .dataProc1 ..
  | .b .. | .bCond .. | .bl .. | .cbz .. | .ret ..
  | .ldr .. | .str .. | .ldp .W64 false .. | .stp .W64 .. => true
  | _ => false

theorem ordinaryObservationPatch (ins : Instr) (s : State) (a : Address) (b : BitVec 8) :
    Discv5.ShellSockaddr.ARM64.observe ins (patch s a b) = Discv5.ShellSockaddr.ARM64.observe ins s := by
  unfold Discv5.ShellSockaddr.ARM64.observe
  split <;> first | (rw [addrPatch]; rfl) | rfl

set_option linter.unusedSimpArgs false in
theorem scalarPatch (program : Program) (s : State) (a : Address) (b : BitVec 8) (ins : Instr)
    (valid : admits ins = true)
    (read : Away a (Discv5.ShellSockaddr.ARM64.observe ins s).read)
    (write : Away a (Discv5.ShellSockaddr.ARM64.observe ins s).write) :
    program.evalInst ins (patch s a b) = patch (program.evalInst ins s) a b := by
  cases ins <;> try contradiction
  case ldr w size signed r mode =>
    exact scalarLoadPatch program s a b w size signed r mode (read _ _ rfl)
  case str size r mode =>
    exact scalarStorePatch program s a b size r mode (write _ _ rfl)
  case ldp w signed r1 r2 mode =>
    cases w <;> cases signed <;> try contradiction
    exact pairLoadPatch program s a b r1 r2 mode (read _ _ rfl)
  case stp w r1 r2 mode =>
    cases w <;> try contradiction
    exact pairStorePatch program s a b r1 r2 mode (write _ _ rfl)
  case addSubImm w op dst src n shift =>
    cases w <;> cases op <;> rfl
  case addSubShift w op dst left right shift amount =>
    cases w <;> cases op <;> rfl
  case logicalShift w op dst left right shift amount =>
    cases w <;> cases op <;> rfl
  case bCond cond off =>
    change (if ConditionHolds cond s.pstate then _ else _) =
      patch (if ConditionHolds cond s.pstate then _ else _) a b
    by_cases yes : ConditionHolds cond s.pstate = true <;> simp only [yes, if_true, if_false] <;> rfl
  case cbz w nonzero r off =>
    let take := if nonzero then (s.readReg w r == 0#64) != true else s.readReg w r == 0#64
    change (if take then _ else _) = patch (if take then _ else _) a b
    by_cases yes : take = true <;> simp only [yes, if_true, if_false] <;> rfl
  all_goals rfl

private theorem readBytesPatch (m : Memory) (p a : Address) (b : BitVec 8) (n : Nat)
    (apart : ∀ i < n, p + BitVec.ofNat 64 i ≠ a) :
    readBytes (m.write8 a b) p n = readBytes m p n := by
  apply List.map_congr_left
  intro i ih
  simp only [Memory.read8, cellsPatch m a p b n apart i (List.mem_range.mp ih)]

theorem transferredPatch (c : Completion) (s : State) (a : Address) (b : BitVec 8)
    (payload : ∀ i < (arguments s).payloadLength.toNat, (arguments s).payloadAddress + BitVec.ofNat 64 i ≠ a)
    (destination : ∀ i < (arguments s).destinationLength.toNat, (arguments s).destinationAddress + BitVec.ofNat 64 i ≠ a) :
    transferred c (patch s a b) = transferred c s := by
  change SendEffect.mk (arguments s)
      (readBytes (s.mem.write8 a b) (arguments s).payloadAddress (arguments s).payloadLength.toNat)
      (readBytes (s.mem.write8 a b) (arguments s).destinationAddress (arguments s).destinationLength.toNat) c = _
  rw [readBytesPatch _ _ _ _ _ payload, readBytesPatch _ _ _ _ _ destination]
  rfl

private theorem svcIdentity (c : Completion) (s : State) : evalSvc (sendBoundary c) s = sendBoundary c s := by
  have same (m : Memory) :
      (⟨fun i => if (m.perm i).frozen then m.cells i else m.cells i⟩ : Memory) = m := by
    cases m
    congr
    funext i
    simp
  unfold evalSvc sendBoundary
  dsimp only
  split
  · change {((s.writeReg64 .x0 (reply c)).advancePC) with
      mem := ⟨fun i => if (s.mem.perm i).frozen then s.mem.cells i else s.mem.cells i⟩,
      tpidrEl0 := s.tpidrEl0, symtab := s.symtab} = _
    rw [same]
    rfl
  · change {(s.setStatus (.Exception "invalid sendto boundary")) with
      mem := ⟨fun i => if (s.mem.perm i).frozen then s.mem.cells i else s.mem.cells i⟩,
      tpidrEl0 := s.tpidrEl0, symtab := s.symtab} = _
    rw [same]
    rfl

theorem svcPatch (base : Address) (c : Completion) (s : State) (a : Address) (b : BitVec 8)
    (payload : ∀ i < (arguments s).payloadLength.toNat, (arguments s).payloadAddress + BitVec.ofNat 64 i ≠ a)
    (destination : ∀ i < (arguments s).destinationLength.toNat, (arguments s).destinationAddress + BitVec.ofNat 64 i ≠ a) :
    (program base c).evalInst (.system false 0) (patch s a b) =
      patch ((program base c).evalInst (.system false 0) s) a b := by
  change evalSvc (sendBoundary c) (patch s a b) = patch (evalSvc (sendBoundary c) s) a b
  rw [svcIdentity, svcIdentity]
  have pay := canRead_same (arguments s).payloadAddress (arguments s).payloadLength.toNat
    (cellsPatch s.mem a _ b _ payload)
  have dest := canRead_same (arguments s).destinationAddress (arguments s).destinationLength.toNat
    (cellsPatch s.mem a _ b _ destination)
  unfold sendBoundary
  have lhs : arguments (patch s a b) = arguments s := rfl
  rw [lhs]
  change (if (arguments s).number = 206#64 ∧ (arguments s).flags = 0#64 ∧
      (s.mem.write8 a b).canRead (arguments s).payloadAddress (arguments s).payloadLength.toNat = true ∧
      (s.mem.write8 a b).canRead (arguments s).destinationAddress (arguments s).destinationLength.toNat = true
      then _ else _) = _
  rw [pay, dest]
  have h :
      (if (arguments s).number = 206#64 ∧ (arguments s).flags = 0#64 ∧
          s.mem.canRead (arguments s).payloadAddress (arguments s).payloadLength.toNat = true ∧
          s.mem.canRead (arguments s).destinationAddress (arguments s).destinationLength.toNat = true
          then ((patch s a b).writeReg64 .x0 (reply c)).advancePC
          else (patch s a b).setStatus (.Exception "invalid sendto boundary")) =
        patch (if (arguments s).number = 206#64 ∧ (arguments s).flags = 0#64 ∧
          s.mem.canRead (arguments s).payloadAddress (arguments s).payloadLength.toNat = true ∧
          s.mem.canRead (arguments s).destinationAddress (arguments s).destinationLength.toNat = true
          then (s.writeReg64 .x0 (reply c)).advancePC
          else s.setStatus (.Exception "invalid sendto boundary")) a b := by
    split <;> rfl
  exact h


private theorem writeSizeOutside (m : Memory) (size : MemWidth) (p value a : Address)
    (apart : ∀ i < size.bytes, p + BitVec.ofNat 64 i ≠ a) :
    (m.writeSized size p value).cells a = m.cells a := by
  have outside (i : Nat) (hi : i < size.bytes) (mem : Memory) (byte : BitVec 8) :
      (mem.write8 (p + BitVec.ofNat 64 i) byte).cells a = mem.cells a := by
    simp [Memory.write8, (apart i hi).symm]
  cases size with
  | B8 =>
    simpa only [Memory.writeSized, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      using outside 0 (by decide) m (value.truncate 8)
  | H16 =>
    simp only [Memory.writeSized, Memory.write16, outside 0 (by decide), outside 1 (by decide)]
  | W32 =>
    simp only [Memory.writeSized, Memory.write32, outside 0 (by decide), outside 1 (by decide),
      outside 2 (by decide), outside 3 (by decide)]
  | X64 =>
    simp only [Memory.writeSized, Memory.write64, outside 0 (by decide), outside 1 (by decide),
      outside 2 (by decide), outside 3 (by decide), outside 4 (by decide), outside 5 (by decide),
      outside 6 (by decide), outside 7 (by decide)]

set_option linter.unusedSimpArgs false in
theorem ordinaryKeep (program : Program) (s : State) (a : Address) (ins : Instr)
    (valid : admits ins = true) (write : Away a (Discv5.ShellSockaddr.ARM64.observe ins s).write) :
    (program.evalInst ins s).mem.cells a = s.mem.cells a := by
  cases ins <;> try contradiction
  case str size r mode =>
    have memory := writeSizeOutside s.mem size (evalAddrMode s mode).1 (s.readReg64 r) a (write _ _ rfl)
    unfold Program.evalInst
    simp only [execInstWithSvc, execStr]
    split
    · rfl
    · split
      · rfl
      · cases eq : (evalAddrMode s mode).2 <;> exact memory
  case stp w left right mode =>
    cases w <;> try contradiction
    let p := (evalAddrMode s mode).1
    obtain ⟨one, two⟩ := splitPair (write p 16 rfl)
    have first := writeSizeOutside s.mem .X64 p (s.readReg64 left) a one
    have second := writeSizeOutside (s.mem.write64 p (s.readReg64 left)) .X64 (p + 8#64)
      (s.readReg64 right) a two
    unfold Program.evalInst
    simp only [execInstWithSvc, execStp]
    split
    · rfl
    · split
      · rfl
      · cases eq : (evalAddrMode s mode).2 <;> exact second.trans first
  case ldr w size signed r mode =>
    unfold Program.evalInst
    simp only [execInstWithSvc, execLdr]
    repeat' first | rfl | split
  case ldp w signed left right mode =>
    unfold Program.evalInst
    simp only [execInstWithSvc, execLdp]
    repeat' first | rfl | split
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift, execLogicalShift, execMoveWide, execDataProc1]
    repeat' first | rfl | split

theorem sendKeep (base : Address) (c : Completion) (s : State) :
    ((program base c).evalInst (.system false 0) s).mem = s.mem := by
  change (evalSvc (sendBoundary c) s).mem = _
  rw [svcIdentity]
  unfold sendBoundary
  dsimp only
  split <;> rfl

end Discv5.ShellSend.ARM64.Linux
