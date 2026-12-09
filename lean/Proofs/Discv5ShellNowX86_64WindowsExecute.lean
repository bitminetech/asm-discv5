import Std.Tactic.BVDecide
import Proofs.Discv5BucketX86_64Memory
import Proofs.Discv5ShellNowX86_64WindowsMemory
import Proofs.Discv5ShellNowX86_64WindowsFetch
import Proofs.Discv5BucketX86_64Execute

set_option maxRecDepth 4000

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline

theorem import_effect (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.mem.readSize .q (s.rip + 6 + 5298)) = true) :
    step importInstruction s = s.setRip (s.mem.readSize .q (s.rip + 6 + 5298)) := by
  simp [importInstruction, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem,
    Ea.addr, Ea.offset, Cpu.setRipChecked]
  split <;> simp_all [Cpu.setRip]


def reserved (s : Cpu) : Cpu :=
  (((s.setFlags (Flags.sub .q s.regs.rsp 40 s.flags)).setReg .q .rsp
    (s.regs.rsp - 40)).setRip (s.rip + 4))

theorem reserve_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ s = reserved s := by
  exact Discv5.Bucket.X86_64.immediate_sub s .rsp 40 4 live

theorem reserved_pc (s : Cpu) : (reserved s).rip = s.rip + 4 := by rfl

theorem reserved_sp (s : Cpu) : (reserved s).regs.rsp = s.regs.rsp - 40 := by
  simp [reserved, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, Value.writeView]

theorem reserved_live (s : Cpu) : (reserved s).ms = s.ms := by rfl


def called (s : Cpu) : Cpu :=
  ((reserved s).push .q (s.rip + 9)).setRip ((importCode s.rip).base)

theorem called_pc (s : Cpu) : (called s).rip = (importCode s.rip).base := by rfl

theorem called_sp (s : Cpu) : (called s).regs.rsp = s.regs.rsp - 48 := by
  simp [called, Cpu.setRip, Cpu.push, Cpu.writeMem, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView, reserved, Cpu.setFlags, Size.bytes]
  bv_decide

theorem called_live (s : Cpu) : (called s).ms = s.ms := by rfl

theorem call_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (importCode s.rip).base = true) :
    step ⟨.call (.rel 3831), 5⟩ (reserved s) = called s := by
  have live' : (reserved s).ms = none := by simpa [reserved_live] using live
  have target' : canonical ((reserved s).rip + 5 + 3831) = true := by
    simpa [reserved_pc, importCode, BitVec.add_assoc] using target
  rw [Discv5.Bucket.X86_64.call_effect _ _ live' target']
  simp [called, reserved_pc, importCode, BitVec.add_assoc]


theorem reserved_mem (s : Cpu) : (reserved s).mem = s.mem := by rfl

theorem call_frame {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (a : Val) (outside : ¬(frame s.regs.rsp).Contains a) :
    (called s).mem.read a = s.mem.read a := by
  change ((reserved s).mem.writeSize .q ((reserved s).regs.rsp - 8) (s.rip + 9)).read a = _
  rw [reserved_mem, reserved_sp]
  have address : s.regs.rsp - 40 - 8 = s.regs.rsp - 48 := by bv_decide
  rw [address]
  unfold Mem.writeSize
  apply Discv5.ENREndpoint.X86_64.writeN_frame
  intro j fit eq
  change j < 8 at fit
  apply outside
  rw [eq]
  exact Discv5.ENREndpoint.X86_64.region_offset _ e.frameValid j (by
    change j < 48
    omega)

theorem called_main_stable {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    CodeStable s (called s) := by
  intro a inside
  apply call_frame e a
  intro frame
  exact (e.frameSeparate a frame).1 inside

theorem called_import_stable {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    ImportStable s (called s) := by
  intro a inside
  apply call_frame e a
  intro frame
  exact (e.frameSeparate a frame).2.1 inside

theorem called_slot {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    (called s).mem.readSize .q (importSlot s.rip).base = api := by
  rw [← e.slotValue]
  apply Mem.readN_congr
  intro j fits
  apply call_frame e
  intro frame
  apply (e.frameSeparate _ frame).2.2.1
  exact Discv5.ENREndpoint.X86_64.region_offset _ e.slotValid j (by
    change j < 8 at fits
    exact fits)

theorem called_target {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    (called s).mem.readSize .q ((called s).rip + 6 + 5298) = api := by
  have addr : (called s).rip + 6 + 5298 = (importSlot s.rip).base := by
    simp [called_pc, importCode, importSlot, BitVec.add_assoc]
  rw [addr, called_slot e]

theorem jump_import {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    step importInstruction (called s) = (called s).setRip api := by
  have live : (called s).ms = none := by simpa [called_live] using e.live
  have canon : canonical ((called s).mem.readSize .q ((called s).rip + 6 + 5298)) = true := by
    rw [called_target e]
    exact e.apiExecutable.1
  rw [import_effect _ live canon, called_target e]

theorem called_return (s : Cpu) :
    (called s).mem.readSize .q (called s).regs.rsp = s.rip + 9 := by
  rw [called_sp]
  change ((reserved s).mem.writeSize .q ((reserved s).regs.rsp - 8) (s.rip + 9)).readSize .q (s.regs.rsp - 48) = _
  rw [reserved_mem, reserved_sp]
  have address : s.regs.rsp - 40 - 8 = s.regs.rsp - 48 := by bv_decide
  rw [address]
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

def returned (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  c.finish ((called s).setRip api)

theorem returned_pc (api : Val) (c : Completion) (s : Cpu) :
    (returned api c s).rip = s.rip + 9 := by
  rw [returned, Completion.finish_rip]
  exact called_return s

theorem returned_sp (api : Val) (c : Completion) (s : Cpu) :
    (returned api c s).regs.rsp = s.regs.rsp - 40 := by
  change (called s).regs.rsp + 8 = _
  rw [called_sp]
  bv_decide

theorem returned_rax (api : Val) (c : Completion) (s : Cpu) :
    (returned api c s).regs.rax = c.value := by rfl

theorem returned_live (api : Val) (c : Completion) (s : Cpu) :
    (returned api c s).ms = s.ms := by exact called_live s


theorem homeByte {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (j : Fin 32) :
    (frame s.regs.rsp).Contains (s.regs.rsp - 48 + 8 + BitVec.ofNat 64 j.val) := by
  rw [BitVec.add_assoc, show (8 : Val) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact Discv5.ENREndpoint.X86_64.region_offset _ e.frameValid _ (by
    change 8 + j.val < 48
    have := j.isLt
    omega)

theorem returned_frame {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (c : Completion) (a : Val) (outside : ¬(frame s.regs.rsp).Contains a) :
    (returned api c s).mem.read a = s.mem.read a := by
  change (c.writeHome (called s).regs.rsp (called s).mem).read a = _
  rw [called_sp, homeWrites_frame]
  · exact call_frame e a outside
  · intro j eq
    apply outside
    rw [eq]
    exact homeByte e j


def released (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  let t := returned api c s
  (((t.setFlags (Flags.add .q t.regs.rsp 40 t.flags)).setReg .q .rsp
    (t.regs.rsp + 40)).setRip (s.rip + 13))

theorem release_effect (api : Val) (c : Completion) (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ (returned api c s) = released api c s := by
  have active : (returned api c s).ms = none := by simpa [returned_live] using live
  rw [Discv5.Bucket.X86_64.immediate_add _ .rsp 40 4 active]
  simp [released, returned_pc, BitVec.add_assoc, Regs.get]

theorem released_pc (api : Val) (c : Completion) (s : Cpu) :
    (released api c s).rip = s.rip + 13 := by rfl

theorem released_sp (api : Val) (c : Completion) (s : Cpu) :
    (released api c s).regs.rsp = s.regs.rsp := by
  simp only [released, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, Value.writeView]
  rw [returned_sp]
  bv_decide

theorem released_rax (api : Val) (c : Completion) (s : Cpu) :
    (released api c s).regs.rax = c.value := by exact returned_rax api c s

theorem released_live (api : Val) (c : Completion) (s : Cpu) :
    (released api c s).ms = s.ms := by exact returned_live api c s


theorem released_return {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    continuation (released api c s) = continuation s := by
  unfold continuation
  rw [released_sp]
  apply Mem.readN_congr
  intro j fit
  change (returned api c s).mem.read _ = _
  apply returned_frame e
  intro frame
  apply (e.frameSeparate _ frame).2.2.2
  exact Discv5.ENREndpoint.X86_64.region_offset _ e.returnValid j (by
    change j < 8 at fit
    exact fit)

def finished (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  ((released api c s).setReg .q .rsp (s.regs.rsp + 8)).setRip (continuation s)

theorem ret_effect {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    step ⟨.ret, 1⟩ (released api c s) = finished api c s := by
  have active : (released api c s).ms = none := by simpa [released_live] using e.live
  have target : canonical (Discv5.Bucket.X86_64.continuation (released api c s)) = true := by
    change canonical (continuation (released api c s)) = true
    rw [released_return e]
    exact e.resume.1
  rw [Discv5.Bucket.X86_64.return_effect _ active target]
  simp [finished, released_sp, show Discv5.Bucket.X86_64.continuation (released api c s) = continuation s from released_return e c]


theorem main_member {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (off : Nat) (fits : off < image.length) :
    (text s.rip).Contains (s.rip + BitVec.ofNat 64 off) :=
  Discv5.ENREndpoint.X86_64.region_offset _ e.codeValid off fits

theorem main_running {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (off : Nat) (fits : off < image.length) :
    s.rip + BitVec.ofNat 64 off ≠ continuation s := by
  intro equal
  exact e.returnOutside.1 (equal ▸ main_member e off fits)

theorem main_outside {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (off : Nat) (fits : off < image.length) :
    s.rip + BitVec.ofNat 64 off ≠ api := by
  intro equal
  exact e.apiOutside.1 (equal ▸ main_member e off fits)

theorem import_member {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    (importCode s.rip).Contains (importCode s.rip).base := by
  have h := Discv5.ENREndpoint.X86_64.region_offset _ e.importValid 0 (by decide : 0 < importImage.length)
  simpa using h

theorem returned_main_stable {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (c : Completion) : CodeStable s (returned api c s) := by
  intro a inside
  apply returned_frame e c a
  intro frame
  exact (e.frameSeparate a frame).1 inside

theorem released_main_stable {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (c : Completion) : CodeStable s (released api c s) := by
  intro a inside
  change (returned api c s).mem.read a = s.mem.read a
  exact returned_main_stable e c a inside

end Discv5.ShellNow.X86_64.Windows
