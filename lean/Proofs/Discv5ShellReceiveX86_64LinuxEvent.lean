import Proofs.Discv5ShellReceiveX86_64LinuxRecv
import Proofs.Discv5ShellReceiveX86_64LinuxEpilogue
import Proofs.Discv5ShellReceiveX86_64LinuxPadding

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillRegister spillAddress writeN_outside)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def rememberStatus : Instr := ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩
def invertStatus : Instr := ⟨.un .neg .q (.reg .r13), 3⟩
def idleSize : Instr := ⟨.mov .q (.mem {base := some .r12}) (.imm 24), 8⟩
def idleKind : Instr := ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm 8), 9⟩
def idleError : Instr := ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .r13), 5⟩

def statusRemembered (u : Cpu) : Cpu := step rememberStatus u
def statusInverted (u : Cpu) : Cpu := step invertStatus (statusRemembered u)
def idleSized (u : Cpu) : Cpu := step idleSize u
def idleKinded (u : Cpu) : Cpu := step idleKind (idleSized u)
def idleWritten (u : Cpu) : Cpu := step idleError (idleKinded u)

def idleMemory (m : Mem) (out errno : Val) : Mem :=
  ((m.writeSize .q out 24).writeSize .q (out + 8) 8).writeSize .q (out + 16) errno

theorem event_byte {g table socket deadline s} (e : Entry g table socket deadline s)
    {i : Nat} (fit : i < eventCapacity) :
    (eventRegion s).Contains (s.regs.rdx + BitVec.ofNat 64 i) :=
  offset_in (e.regionsValid _ (by simp)) fit

theorem event_writes_span {g table socket deadline s} (e : Entry g table socket deadline s)
    (off width : Nat) (fit : off + width ≤ eventCapacity) :
    WritesSpan s (s.regs.rdx + BitVec.ofNat 64 off) width := by
  intro i byte
  right
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact event_byte e (by omega)

theorem event_store_frame {g table socket deadline s} (e : Entry g table socket deadline s)
    (offset : Nat) (fit : offset + 8 ≤ eventCapacity) (value : Val) (memory : Mem)
    (a : Val) (outside : ¬ Writes s a) :
    (memory.writeSize .q (s.regs.rdx + BitVec.ofNat 64 offset) value).read a = memory.read a := by
  unfold Mem.writeSize
  apply writeN_outside
  intro j byte equal
  change j < 8 at byte
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at equal
  exact outside (.inr (equal ▸ event_byte e (by omega)))

theorem positive_errno {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨75, by decide⟩) (live : u.ms = none) (stable : Frame s u) :
    let v := statusInverted u
    Replay s.rip (continuation s) s.regs.rsp u
      [.user (observe u rememberStatus), .user (observe (statusRemembered u) invertStatus)] [] v ∧
      v.rip = pcAt s.rip ⟨77, by decide⟩ ∧ v.mem = u.mem ∧ v.ms = none ∧
      v.regs = {u.regs with r13 := -u.regs.rax} ∧ v.flags.df = u.flags.df ∧
      TraceWithin s [.user (observe u rememberStatus), .user (observe (statusRemembered u) invertStatus)] := by
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have a : statusRemembered u = {u with
      regs := {u.regs with r13 := u.regs.rax}
      rip := pcAt s.rip ⟨76, by decide⟩} := by
    rw [statusRemembered, rememberStatus, step_mov_reg_reg .q .r13 .rax live]
    simp [Regs.get, Regs.set, Cpu.getReg, Value.writeView, pc, pcAt, offsets, BitVec.add_assoc]
  have ra : Replay s.rip (continuation s) s.regs.rsp u [.user (observe u rememberStatus)] [] (statusRemembered u) :=
    ordinary_step e ⟨75, by decide⟩ _ rfl live stable pc rfl
  have rb : Replay s.rip (continuation s) s.regs.rsp (statusRemembered u)
      [.user (observe (statusRemembered u) invertStatus)] [] (statusInverted u) :=
    ordinary_step e ⟨76, by decide⟩ _ rfl (by simpa [a]) (by simpa [Frame, a] using stable) (by rw [a]) rfl
  have inside : TraceWithin s [.user (observe u rememberStatus),
      .user (observe (statusRemembered u) invertStatus)] := by
    intro obs listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨parent_fetch_within (length := 3) e pc (by decide), AccessWithin.noData rfl rfl⟩
    · have site : (statusRemembered u).rip = pcAt s.rip ⟨76, by decide⟩ := by rw [a]
      exact ⟨parent_fetch_within (length := 3) e site (by decide), AccessWithin.noData rfl rfl⟩
  refine ⟨ra.append rb, ?_, ?_, ?_, ?_, ?_, inside⟩
  all_goals simp [statusInverted, invertStatus, a, step, Cpu.stopped, live, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get, Regs.set, Value.writeView, Value.trunc,
    Size.mask, full, Flags.neg, Flags.sub, Flags.subResult, Flags.fromResult, pcAt, offsets, BitVec.add_assoc]

theorem write_idle {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨77, by decide⟩) (live : u.ms = none) (stable : Frame s u)
    (output : u.regs.r12 = s.regs.rdx) :
    let v := idleWritten u
    Replay s.rip (continuation s) s.regs.rsp u
      [.user (observe u idleSize), .user (observe (idleSized u) idleKind),
        .user (observe (idleKinded u) idleError)] [] v ∧
      v.rip = pcAt s.rip ⟨80, by decide⟩ ∧ v.ms = none ∧ v.regs = u.regs ∧ v.flags = u.flags ∧
      v.mem = idleMemory u.mem s.regs.rdx u.regs.r13 ∧ Frame s v ∧
      TraceWithin s [.user (observe u idleSize), .user (observe (idleSized u) idleKind),
        .user (observe (idleKinded u) idleError)] := by
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have a : idleSized u = {u with
      mem := u.mem.writeSize .q s.regs.rdx 24
      rip := pcAt s.rip ⟨78, by decide⟩} := by
    simp [idleSized, idleSize, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, full, output, pc, pcAt, offsets, BitVec.add_assoc]
  have b : idleKinded u = {u with
      mem := (idleSized u).mem.writeSize .q (s.regs.rdx + 8) 8
      rip := pcAt s.rip ⟨79, by decide⟩} := by
    simp [idleKinded, idleKind, a, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, full, output, pc, pcAt, offsets, BitVec.add_assoc]
  have c : idleWritten u = {u with
      mem := (idleKinded u).mem.writeSize .q (s.regs.rdx + 16) u.regs.r13
      rip := pcAt s.rip ⟨80, by decide⟩} := by
    unfold idleWritten idleError
    rw [step_mov_mem_reg .q _ .r13 (by simpa [b]) rfl]
    simp [b, Ea.addr, Ea.offset, Regs.get, Cpu.getReg, Value.trunc, Size.mask, full, output, pc, pcAt, offsets, BitVec.add_assoc]
  have frameA : Frame s (idleSized u) := by
    intro addr outside
    rw [a]
    have writes := event_store_frame e 0 (by decide) 24 u.mem addr outside
    change (u.mem.writeSize .q (s.regs.rdx + 0#64) 24).read addr = u.mem.read addr at writes
    rw [BitVec.add_zero] at writes
    exact writes.trans (stable addr outside)
  have frameB : Frame s (idleKinded u) := by
    intro addr outside
    rw [b]
    exact (event_store_frame e 8 (by decide) 8 _ addr outside).trans (frameA addr outside)
  have frameC : Frame s (idleWritten u) := by
    intro addr outside
    rw [c]
    exact (event_store_frame e 16 (by decide) _ _ addr outside).trans (frameB addr outside)
  have ra : Replay s.rip (continuation s) s.regs.rsp u [.user (observe u idleSize)] [] (idleSized u) :=
    ordinary_step e ⟨77, by decide⟩ _ rfl live stable pc rfl
  have rb : Replay s.rip (continuation s) s.regs.rsp (idleSized u)
      [.user (observe (idleSized u) idleKind)] [] (idleKinded u) :=
    ordinary_step e ⟨78, by decide⟩ _ rfl (by simpa [a]) frameA (by rw [a]) rfl
  have rc : Replay s.rip (continuation s) s.regs.rsp (idleKinded u)
      [.user (observe (idleKinded u) idleError)] [] (idleWritten u) :=
    ordinary_step e ⟨79, by decide⟩ _ rfl (by simpa [b]) frameB (by rw [b]) rfl
  refine ⟨ra.append (rb.append rc), ?_⟩
  refine ⟨by rw [c], by simpa [c], by rw [c], by rw [c], by simp [c, b, a, idleMemory], frameC, ?_⟩
  intro obs listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact ⟨parent_fetch_within (length := 8) e pc (by decide),
      AccessWithin.writeOnly rfl (by simp [observe, idleSize, Ea.addr, Ea.offset, Regs.get, Size.bytes, output])
        (event_writes_span e 0 8 (by decide))⟩
  · have site : (idleSized u).rip = pcAt s.rip ⟨78, by decide⟩ := by rw [a]
    exact ⟨parent_fetch_within (length := 9) e site (by decide),
      AccessWithin.writeOnly rfl (by simp [observe, idleKind, Ea.addr, Ea.offset, Regs.get, Size.bytes, a, output])
        (event_writes_span e 8 8 (by decide))⟩
  · have site : (idleKinded u).rip = pcAt s.rip ⟨79, by decide⟩ := by rw [b]
    exact ⟨parent_fetch_within (length := 5) e site (by decide),
      AccessWithin.writeOnly rfl (by simp [observe, idleError, Ea.addr, Ea.offset, Regs.get, Size.bytes, b, output])
        (event_writes_span e 16 8 (by decide))⟩

end Discv5.ShellReceive.X86_64.Linux
