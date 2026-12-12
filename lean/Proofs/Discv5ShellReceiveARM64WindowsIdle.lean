import Proofs.Discv5ShellReceiveARM64WindowsReturn
import Proofs.Discv5ShellReceiveWindowsWords
import Proofs.Discv5BucketARM64Memory

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (observe)

set_option maxRecDepth 4096

private abbrev r : BitVec 5 → Reg := .gpr

private def size : Instr := .moveWide .W64 .MOVZ (r 10) 24 0
private def kind : Instr := .moveWide .W64 .MOVZ (r 10) 8 0
private def status : Instr := .moveWide .W64 .MOVZ .x0 0 0
private def store (src : BitVec 5) (offset : Address) : Instr :=
  .str .X64 (r src) (.Offset (r 21) offset)

theorem idleDecode :
    ((words.drop 67).take 6).map decode =
      [size, store 10 0, kind, store 10 8, store 23 16, status].map some := by
  decide +kernel

def idleMemory (m : Memory) (pointer diagnostic : Address) : Memory :=
  ((m.write64 pointer 24).write64 (pointer + 8) 8).write64 (pointer + 16) diagnostic

def publishIdle (base : Address) (s : State) : State :=
  let p := program base
  let writtenSize := p.evalInst (store 10 0) (p.evalInst size s)
  let writtenKind := p.evalInst (store 10 8) (p.evalInst kind writtenSize)
  p.evalInst status (p.evalInst (store 23 16) writtenKind)

set_option linter.unusedSimpArgs false in
theorem publish_idle (base : Address) (s : State)
    (first : s.mem.canWrite (s.readReg64 (r 21)) 8 = true)
    (second : (s.mem.write64 (s.readReg64 (r 21)) 24).canWrite
      (s.readReg64 (r 21) + 8) 8 = true)
    (third : ((s.mem.write64 (s.readReg64 (r 21)) 24).write64
      (s.readReg64 (r 21) + 8) 8).canWrite (s.readReg64 (r 21) + 16) 8 = true) :
    let out := publishIdle base s
    out.mem = idleMemory s.mem (s.readReg64 (r 21)) (s.readReg64 (r 23)) ∧
    out.readReg64 .x0 = 0 ∧ out.pc = s.pc + 24 ∧ out.sp = s.sp := by
  change s.mem.canWrite (s.regs.regs 21#5) 8 = true at first
  change (s.mem.write64 (s.regs.regs 21#5) 24#64).canWrite
    (s.regs.regs 21#5 + 8#64) 8 = true at second
  change ((s.mem.write64 (s.regs.regs 21#5) 24#64).write64
    (s.regs.regs 21#5 + 8#64) 8#64).canWrite (s.regs.regs 21#5 + 16#64) 8 = true at third
  simp [publishIdle, size, kind, store, status, Program.evalInst, execInstWithSvc, execMoveWide,
    execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.setMem, State.advancePC,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
    Memory.writeSized, idleMemory, first, second, third, BitVec.add_assoc]

private theorem readOtherWord (m : Memory) (pointer value : Address)
    (reader writer : Nat) (readFits : reader + 8 ≤ 24) (writeFits : writer + 8 ≤ 24)
    (apart : reader + 8 ≤ writer ∨ writer + 8 ≤ reader) :
    (m.write64 (pointer + BitVec.ofNat 64 writer) value).read64
      (pointer + BitVec.ofNat 64 reader) = m.read64 (pointer + BitVec.ofNat 64 reader) := by
  apply Discv5.Bucket.ARM64.read64_write64_disjoint
  intro i hi
  rintro ⟨j, hj, eq⟩
  exact Discv5.ShellReceive.WindowsWait.headerWordsApart pointer reader writer i j
    readFits writeFits apart hi hj eq

theorem idle_memory_words (m : Memory) (pointer value : Address) :
    let written := idleMemory m pointer value
    written.read64 pointer = 24 ∧ written.read64 (pointer + 8) = 8 ∧
      written.read64 (pointer + 16) = value := by
  let sized := m.write64 pointer 24
  let tagged := sized.write64 (pointer + 8) 8
  have afterDiagSize := readOtherWord tagged pointer value 0 16 (by decide) (by decide) (by decide)
  have afterKindSize := readOtherWord sized pointer 8 0 8 (by decide) (by decide) (by decide)
  have afterDiagKind := readOtherWord tagged pointer value 8 16 (by decide) (by decide) (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at afterDiagSize afterKindSize afterDiagKind
  exact ⟨afterDiagSize.trans (afterKindSize.trans (Discv5.Bucket.ARM64.read64_write64 _ _ _)),
    afterDiagKind.trans (Discv5.Bucket.ARM64.read64_write64 _ _ _), Discv5.Bucket.ARM64.read64_write64 _ _ _⟩

def idleSized (s : State) : State := (s.writeReg64 (r 10) 24).advancePC
def idleStoredSize (s : State) : State := writePacketWord (idleSized s) 0 10
def idleTagged (s : State) : State := ((idleStoredSize s).writeReg64 (r 10) 8).advancePC
def idleStoredKind (s : State) : State := writePacketWord (idleTagged s) 8 10
def idleHeader (s : State) : State := writePacketWord (idleStoredKind s) 16 23

set_option maxHeartbeats 2500000 in
theorem publish_idle_header {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (frame : Frame owner s)
    (live : s.status = .Running) (output : s.readReg64 (r 21) = (event owner).base)
    (pc : s.pc = pcAt owner.pc ⟨67, by decide⟩) :
    ∃ trace, Replay api owner socket s none trace [] (idleHeader s) none ∧ trace.length = 5 ∧
      Frame owner (idleHeader s) ∧ (idleHeader s).status = .Running ∧
      (idleHeader s).pc = pcAt owner.pc ⟨72, by decide⟩ ∧ (idleHeader s).sp = s.sp ∧
      (idleHeader s).mem = idleMemory s.mem (s.readReg64 (r 21)) (s.readReg64 (r 23)) := by
  have sizeStep : (program owner.pc).evalInst size s = idleSized s := rfl
  obtain ⟨a, runA, countA⟩ := arithmetic_step entry frame live ⟨67, by decide⟩ pc
    (by decide +kernel) (by constructor <;> simp [size, observe]) sizeStep
  have pcB : (idleSized s).pc = pcAt owner.pc ⟨68, by decide⟩ := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [pcAt, BitVec.add_assoc]
  obtain ⟨b, runB, countB, frameB⟩ := packet_store (s := idleSized s) entry
    (frame_same_memory (show (idleSized s).mem = s.mem from rfl) frame)
    (show (idleSized s).status = .Running from live)
    (show (idleSized s).readReg64 (r 21) = (event owner).base from output)
    ⟨68, by decide⟩ pcB 0 (by decide) 10 (by decide +kernel)
  have pcC : (idleStoredSize s).pc = pcAt owner.pc ⟨69, by decide⟩ := by
    change (idleSized s).pc + 4#64 = _
    rw [pcB]
    simp [pcAt, BitVec.add_assoc]
  have kindStep : (program owner.pc).evalInst kind (idleStoredSize s) = idleTagged s := rfl
  obtain ⟨c, runC, countC⟩ := arithmetic_step (s := idleStoredSize s) entry frameB
    (show (idleStoredSize s).status = .Running from live) ⟨69, by decide⟩ pcC
    (by decide +kernel) (by constructor <;> simp [kind, observe]) kindStep
  have pcD : (idleTagged s).pc = pcAt owner.pc ⟨70, by decide⟩ := by
    change (idleStoredSize s).pc + 4#64 = _
    rw [pcC]
    simp [pcAt, BitVec.add_assoc]
  obtain ⟨d, runD, countD, frameD⟩ := packet_store (s := idleTagged s) entry
    (frame_same_memory (show (idleTagged s).mem = (idleStoredSize s).mem from rfl) frameB)
    (show (idleTagged s).status = .Running from live)
    (show (idleTagged s).readReg64 (r 21) = (event owner).base from output)
    ⟨70, by decide⟩ pcD 8 (by decide) 10 (by decide +kernel)
  have pcE : (idleStoredKind s).pc = pcAt owner.pc ⟨71, by decide⟩ := by
    change (idleTagged s).pc + 4#64 = _
    rw [pcD]
    simp [pcAt, BitVec.add_assoc]
  obtain ⟨f, runE, countE, frameE⟩ := packet_store (s := idleStoredKind s) entry frameD
    (show (idleStoredKind s).status = .Running from live)
    (show (idleStoredKind s).readReg64 (r 21) = (event owner).base from output)
    ⟨71, by decide⟩ pcE 16 (by decide) 23 (by decide +kernel)
  refine ⟨_, (((runA.append runB).append runC).append runD).append runE, ?_, frameE, live, ?_, rfl, ?_⟩
  · simp [countA, countB, countC, countD, countE]
  · change (idleStoredKind s).pc + 4#64 = _
    rw [pcE]
    simp [pcAt, BitVec.add_assoc]
  · change ((s.mem.write64 (s.readReg64 (r 21) + 0#64) 24).write64
      (s.readReg64 (r 21) + 8) 8).write64 (s.readReg64 (r 21) + 16)
      (s.readReg64 (r 23)) = _
    rw [BitVec.add_zero]
    rfl

private theorem idle_saved_word {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (m : Memory) (value : Address)
    (offset : Nat) (fits : offset + 8 ≤ 64) :
    (idleMemory m (event owner).base value).read64 (savedBase owner + BitVec.ofNat 64 offset) =
      m.read64 (savedBase owner + BitVec.ofNat 64 offset) := by
  have stackBase : savedBase owner = (stack owner).base + 240#64 := by
    change owner.sp - 64#64 = owner.sp - 304#64 + 240#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have apart (eventOff : Nat) (bounded : eventOff + 8 ≤ eventCapacity) :
      ∀ i < 8, ¬Discv5.Zero.ARM64.Within ((event owner).base + BitVec.ofNat 64 eventOff) 8
        (savedBase owner + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
    intro i hi
    rintro ⟨j, hj, same⟩
    have stackHit : (stack owner).Contains (savedBase owner + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
      rw [stackBase, BitVec.add_assoc, BitVec.add_assoc,
        show 240#64 = BitVec.ofNat 64 240 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      apply Discv5.Bucket.ARM64.offset_in (entry.regionsValid _ (by simp [ownerWrites]))
      change 240 + (offset + i) < 304
      omega
    exact entry.separate _ (same ▸ stackHit) (event_contains entry eventOff 8 bounded hj)
  have a := apart 0 (by decide)
  have b := apart 8 (by decide)
  have c := apart 16 (by decide)
  simp only [BitVec.add_zero] at a
  change (((m.write64 (event owner).base 24).write64 ((event owner).base + 8#64) 8).write64
    ((event owner).base + 16#64) value).read64 (savedBase owner + BitVec.ofNat 64 offset) = _
  rw [Discv5.Bucket.ARM64.read64_write64_disjoint _ _ _ _ c,
    Discv5.Bucket.ARM64.read64_write64_disjoint _ _ _ _ b,
    Discv5.Bucket.ARM64.read64_write64_disjoint _ _ _ _ a]

theorem publish_idle_and_return {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (frame : Frame owner s)
    (live : s.status = .Running) (output : s.readReg64 (r 21) = (event owner).base)
    (pc : s.pc = pcAt owner.pc ⟨67, by decide⟩) (saved : SavedRegisters owner s)
    (sp : s.sp = localBase owner) :
    ∃ out trace, Replay api owner socket s none trace [] out none ∧ trace.length = 12 ∧
      Returned owner out ∧ out.mem = idleMemory s.mem (s.readReg64 (r 21)) (s.readReg64 (r 23)) ∧
      out.mem.read64 (s.readReg64 (r 21)) = 24 ∧ out.mem.read64 (s.readReg64 (r 21) + 8) = 8 ∧
      out.mem.read64 (s.readReg64 (r 21) + 16) = s.readReg64 (r 23) := by
  obtain ⟨headerTrace, first, firstSize, stable, running, atReturn, ptr, memory⟩ :=
    publish_idle_header entry frame live output pc
  have savedAfter : SavedRegisters owner (idleHeader s) := by
    simp only [SavedRegisters] at saved ⊢
    rw [memory, output]
    obtain ⟨fp, link, x19, x20, x21, x22, x23, x24⟩ := saved
    have word (n : Nat) (fits : n + 8 ≤ 64) := idle_saved_word entry s.mem (s.readReg64 (r 23)) n fits
    have a := word 0 (by decide)
    simp only [BitVec.add_zero] at a
    exact ⟨a.trans fp, (word 8 (by decide)).trans link, (word 16 (by decide)).trans x19,
      (word 24 (by decide)).trans x20, (word 32 (by decide)).trans x21, (word 40 (by decide)).trans x22,
      (word 48 (by decide)).trans x23, (word 56 (by decide)).trans x24⟩
  obtain ⟨out, lastTrace, tail, tailSize, unchanged, returned⟩ :=
    return_from_status entry stable running (ptr.trans sp) atReturn savedAfter
  have mem := unchanged.trans memory
  refine ⟨out, headerTrace ++ lastTrace, first.append tail, by simp [firstSize, tailSize], returned,
    mem, ?_⟩
  rw [mem]
  exact idle_memory_words s.mem (s.readReg64 (r 21)) (s.readReg64 (r 23))

end Discv5.ShellReceive.ARM64.Windows
