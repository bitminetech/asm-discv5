import Proofs.Discv5ShellReceiveX86_64WindowsPacket
import Proofs.Discv5ShellReceiveX86_64WindowsReturn
import Proofs.Discv5ShellReceiveWindowsWords
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (writeN_outside read_word_unchanged spillAddress)

set_option linter.unusedSimpArgs false

private def field (offset : Val) : Ea := {base := some .r12, disp := offset}
private def size : Instr := ⟨.mov .q (.mem (field 0)) (.imm 24), 8⟩
private def kind : Instr := ⟨.mov .q (.mem (field 8)) (.imm 8), 9⟩
private def diagnostic : Instr := ⟨.mov .q (.mem (field 16)) (.reg .r13), 5⟩
private def status : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

theorem idleDecode :
    ((chunks.drop 70).take 4).map decode = [size, kind, diagnostic, status].map some := by
  decide +kernel

def idleMemory (m : Mem) (pointer value : Val) : Mem :=
  ((m.writeSize .q pointer 24).writeSize .q (pointer + 8) 8).writeSize .q (pointer + 16) value

def publishIdle (s : Cpu) : Cpu :=
  step status (step diagnostic (step kind (step size s)))

private theorem writeSize (s : Cpu) (live : s.ms = none) :
    step size s = { s with mem := s.mem.writeSize .q s.regs.r12 24, rip := s.rip + 8 } := by
  simp [size, field, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask]

private theorem writeKind (s : Cpu) (live : s.ms = none) :
    step kind s = { s with mem := s.mem.writeSize .q (s.regs.r12 + 8) 8, rip := s.rip + 9 } := by
  simp [kind, field, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask]

private theorem writeDiagnostic (s : Cpu) (live : s.ms = none) :
    step diagnostic s =
      { s with mem := s.mem.writeSize .q (s.regs.r12 + 16) s.regs.r13, rip := s.rip + 5 } := by
  rw [diagnostic, step_mov_mem_reg .q (field 16) .r13 live rfl]
  simp [field, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Value.trunc_q]

private theorem writeStatus (s : Cpu) (live : s.ms = none) :
    (step status s).regs.rax = 0 ∧ (step status s).mem = s.mem ∧
      (step status s).rip = s.rip + 2 ∧ (step status s).regs.rsp = s.regs.rsp := by
  rw [status, step_xor_reg_reg .d .rax .rax live]
  simp [Regs.set, Value.writeView, Value.trunc, Size.mask]

theorem publish_idle (s : Cpu) (live : s.ms = none) :
    let out := publishIdle s
    out.mem = idleMemory s.mem s.regs.r12 s.regs.r13 ∧
      out.regs.rax = 0 ∧ out.rip = s.rip + 24 ∧ out.regs.rsp = s.regs.rsp := by
  let t := step diagnostic (step kind (step size s))
  have executed : t = { s with mem := idleMemory s.mem s.regs.r12 s.regs.r13, rip := s.rip + 22 } := by
    simp [t, writeSize, writeKind, writeDiagnostic, live, idleMemory, BitVec.add_assoc]
  have running : t.ms = none := by rw [executed]; exact live
  obtain ⟨rax, mem, rip, rsp⟩ := writeStatus t running
  change (step status t).mem = _ ∧ (step status t).regs.rax = _ ∧
    (step status t).rip = _ ∧ (step status t).regs.rsp = _
  rw [mem, rax, rip, rsp, executed]
  simp [BitVec.add_assoc]

private theorem readOtherWord (m : Mem) (pointer value : Val)
    (reader writer : Nat) (readFits : reader + 8 ≤ 24) (writeFits : writer + 8 ≤ 24)
    (apart : reader + 8 ≤ writer ∨ writer + 8 ≤ reader) :
    (m.writeSize .q (pointer + BitVec.ofNat 64 writer) value).readSize .q
      (pointer + BitVec.ofNat 64 reader) = m.readSize .q (pointer + BitVec.ofNat 64 reader) := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply Discv5.Bucket.X86_64.writeN_outside
  intro j hj
  exact Discv5.ShellReceive.WindowsWait.headerWordsApart pointer reader writer i j
    readFits writeFits apart hi hj

theorem idle_memory_words (m : Mem) (pointer value : Val) :
    let written := idleMemory m pointer value
    written.readSize .q pointer = 24 ∧ written.readSize .q (pointer + 8) = 8 ∧
      written.readSize .q (pointer + 16) = value := by
  let sized := m.writeSize .q pointer 24
  let tagged := sized.writeSize .q (pointer + 8) 8
  have afterDiagSize := readOtherWord tagged pointer value 0 16 (by decide) (by decide) (by decide)
  have afterKindSize := readOtherWord sized pointer 8 0 8 (by decide) (by decide) (by decide)
  have afterDiagKind := readOtherWord tagged pointer value 8 16 (by decide) (by decide) (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at afterDiagSize afterKindSize afterDiagKind
  exact ⟨afterDiagSize.trans (afterKindSize.trans (Discv5.Bucket.X86_64.read_write_word _ _ _)),
    afterDiagKind.trans (Discv5.Bucket.X86_64.read_write_word _ _ _), Discv5.Bucket.X86_64.read_write_word _ _ _⟩

def idleHeader (s : Cpu) : Cpu := step diagnostic (step kind (step size s))

private theorem write_idle_word {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (frame : Frame owner s)
    (live : s.ms = none) (output : s.regs.r12 = (event owner).base)
    (slot : Fin chunks.length) (pc : s.rip = (Site.wrapper slot).pc owner.rip)
    (offset len : Nat) (fits : offset + 8 ≤ eventCapacity) (value : Val) (instr : Instr)
    (decoded : decode (Site.wrapper slot).encoding = some instr)
    (write : (observe s instr).write = some (s.regs.r12 + BitVec.ofNat 64 offset, 8))
    (read : (observe s instr).read = none)
    (retired : step instr s = {s with
      mem := s.mem.writeSize .q (s.regs.r12 + BitVec.ofNat 64 offset) value
      rip := s.rip + BitVec.ofNat 64 len}) :
    let out := step instr s
    Replay g api owner socket s none [.nativeInstruction (observe s instr)] [] out none ∧
      Frame owner out ∧ ∀ a, ¬(event owner).Contains a → out.mem.read a = s.mem.read a := by
  let region := event owner
  have ev : region ∈ ownerWrites owner := by simp [region, ownerWrites]
  have bytes (i : Nat) (hi : i < 8) :
      region.Contains (s.regs.r12 + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
    rw [output]
    exact event_contains entry offset 8 fits hi
  have access : AccessLoan g owner s instr := by
    constructor
    · intro p n seen
      rw [read] at seen
      contradiction
    · intro p n seen
      rw [write, Option.some.injEq, Prod.mk.injEq] at seen
      obtain ⟨rfl, rfl⟩ := seen
      exact ⟨fun i hi => ⟨region, ev, bytes i hi⟩, fun i hi => entry.writes _ ev _ (bytes i hi)⟩
  have code : (⟨owner.rip, body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
  have replay := retire_wrapper (error := none) entry (stable_loaded entry frame code entry.wrapper)
    slot live pc decoded access
  refine ⟨replay, ?_, ?_⟩
  · intro a outside
    rw [retired]
    change (s.mem.writeN (s.regs.r12 + BitVec.ofNat 64 offset) value 8).read a = _
    rw [writeN_outside, frame a outside]
    intro i hi hit
    exact outside _ ev (hit ▸ bytes i hi)
  · intro a outside
    rw [retired]
    exact writeN_outside _ _ _ _ _ (fun i hi hit => outside (hit ▸ bytes i hi))

theorem publish_idle_header {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (frame : Frame owner s)
    (live : s.ms = none) (output : s.regs.r12 = (event owner).base)
    (pc : s.rip = owner.rip + 0x11f) :
    ∃ trace, Replay g api owner socket s none trace [] (idleHeader s) none ∧ trace.length = 3 ∧
      Frame owner (idleHeader s) ∧ (idleHeader s).ms = none ∧
      (idleHeader s).rip = owner.rip + 0x135 ∧ (idleHeader s).regs = s.regs ∧
      (idleHeader s).mem = idleMemory s.mem s.regs.r12 s.regs.r13 ∧
      ∀ a, ¬(event owner).Contains a → (idleHeader s).mem.read a = s.mem.read a := by
  have zero : s.regs.r12 + BitVec.ofNat 64 0 = s.regs.r12 := BitVec.add_zero _
  have pcA : s.rip = (Site.wrapper ⟨70, by decide⟩).pc owner.rip := pc
  obtain ⟨a, frameA, writesA⟩ := write_idle_word entry frame live output ⟨70, by decide⟩ pcA
    0 8 (by decide) 24 size (by decide +kernel) (by
      simp [observe, Discv5.ShellReceive.X86_64.Linux.observe, size, field, Ea.addr, Ea.offset, Regs.get, Size.bytes]) rfl (by rw [zero]; exact writeSize s live)
  have liveA : (step size s).ms = none := by rw [writeSize s live]; exact live
  have outA : (step size s).regs.r12 = (event owner).base := by rw [writeSize s live]; exact output
  have pcB : (step size s).rip = (Site.wrapper ⟨71, by decide⟩).pc owner.rip := by
    rw [writeSize s live]
    change s.rip + 8#64 = owner.rip + 0x127#64
    rw [pc, BitVec.add_assoc]
    rfl
  obtain ⟨b, frameB, writesB⟩ := write_idle_word entry frameA liveA outA ⟨71, by decide⟩ pcB
    8 9 (by decide) 8 kind (by decide +kernel) (by
      simp [observe, Discv5.ShellReceive.X86_64.Linux.observe, kind, field, Ea.addr, Ea.offset, Regs.get, Size.bytes]) rfl (writeKind _ liveA)
  let t := step kind (step size s)
  have liveB : t.ms = none := by dsimp only [t]; rw [writeKind _ liveA, writeSize s live]; exact live
  have outB : t.regs.r12 = (event owner).base := by
    dsimp only [t]
    rw [writeKind _ liveA, writeSize s live]
    exact output
  have pcC : t.rip = (Site.wrapper ⟨72, by decide⟩).pc owner.rip := by
    change (step kind (step size s)).rip = _
    rw [writeKind _ liveA, writeSize s live]
    change s.rip + 8#64 + 9#64 = owner.rip + 0x130#64
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  obtain ⟨c, frameC, writesC⟩ := write_idle_word entry frameB liveB outB ⟨72, by decide⟩ pcC
    16 5 (by decide) t.regs.r13 diagnostic (by decide +kernel) (by
      simp [observe, Discv5.ShellReceive.X86_64.Linux.observe, diagnostic, field, Ea.addr, Ea.offset, Regs.get, Size.bytes]) rfl (writeDiagnostic _ liveB)
  have state : idleHeader s = {s with
      mem := idleMemory s.mem s.regs.r12 s.regs.r13
      rip := owner.rip + 0x135} := by
    unfold idleHeader
    rw [writeDiagnostic _ liveB]
    dsimp only [t]
    rw [writeKind _ liveA, writeSize s live]
    simp [pc, idleMemory, BitVec.add_assoc]
  refine ⟨_, (a.append b).append c, rfl, frameC, ?_, ?_, ?_, ?_, ?_⟩
  · rw [state]; exact live
  · rw [state]
  · rw [state]
  · rw [state]
  · intro a outside
    exact (writesC a outside).trans ((writesB a outside).trans (writesA a outside))

theorem publish_idle_and_return {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (frame : Frame owner s)
    (live : s.ms = none) (output : s.regs.r12 = (event owner).base)
    (pc : s.rip = owner.rip + 0x11f) (saved : SavedRegisters owner s)
    (sp : s.regs.rsp = localBase owner) :
    ∃ out trace, Replay g api owner socket s none trace [] out none ∧ trace.length = 12 ∧
      Returned owner out ∧ out.mem = idleMemory s.mem s.regs.r12 s.regs.r13 ∧
      out.mem.readSize .q s.regs.r12 = 24 ∧ out.mem.readSize .q (s.regs.r12 + 8) = 8 ∧
      out.mem.readSize .q (s.regs.r12 + 16) = s.regs.r13 := by
  obtain ⟨headerTrace, first, firstSize, stable, running, atReturn, regs, memory, eventOnly⟩ :=
    publish_idle_header entry frame live output pc
  have savedAfter : SavedRegisters owner (idleHeader s) := by
    intro k fit
    have original : (idleHeader s).mem.readSize .q (spillAddress owner (k + 1)) =
        s.mem.readSize .q (spillAddress owner (k + 1)) := by
      apply read_word_unchanged
      intro j hj
      exact eventOnly _ (entry.separate _ (spill_in_stack entry (by omega) (by omega) hj))
    exact original.trans (saved k fit)
  have ptr : (idleHeader s).regs.rsp = localBase owner := by rw [regs, sp]
  obtain ⟨out, lastTrace, tail, tailSize, unchanged, returned⟩ :=
    return_from_status entry stable running savedAfter atReturn ptr
  have mem := unchanged.trans memory
  refine ⟨out, headerTrace ++ lastTrace, first.append tail, by simp [firstSize, tailSize], returned,
    mem, ?_⟩
  rw [mem]
  exact idle_memory_words s.mem s.regs.r12 s.regs.r13

end Discv5.ShellReceive.X86_64.Windows
