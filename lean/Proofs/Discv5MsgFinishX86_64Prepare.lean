import Proofs.Discv5MsgFinishX86_64Scalar

namespace Discv5.MsgFinish.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spills spillAddress)

set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 3500000

def typeAddress (s : Cpu) : Address := destination s + 24#64
def headerAddress (s : Cpu) : Address := destination s + 25#64

def initialized (s : Cpu) : Mem :=
  ((((spills s 6).writeSize .q (destination s + 16#64) 0).writeSize .q (destination s) 1304).writeSize
    .q (destination s + 8#64) 24).writeSize .b (typeAddress s) (Value.trunc .b (kind s))

def prepareTrace (s : Cpu) : List Access :=
  prologueTrace s 6 ++ [
    event s.rip 6, event s.rip 7, event s.rip 8, event s.rip 9, event s.rip 10, event s.rip 11,
    event s.rip 12, writeEvent s.rip 13 (destination s + 16#64) 8,
    writeEvent s.rip 14 (destination s + 0#64) 8, writeEvent s.rip 15 (destination s + 8#64) 8,
    writeEvent s.rip 16 (typeAddress s) 1, event s.rip 17, event s.rip 18, event s.rip 19]

structure HeaderReady (initial s : Cpu) : Prop where
  cursor : Cursor initial 20 s
  sp : s.regs.rsp = spillAddress initial 7
  dst : s.regs.rdi = headerAddress initial
  len : s.regs.rsi = length initial
  tag : s.regs.rdx = 192#64
  scratchReg : s.regs.r15 = scratch initial
  messageReg : s.regs.r12 = destination initial
  lengthReg : s.regs.rbp = length initial
  memory : s.mem = initialized initial

private theorem before_setup {a : Authority} {s : Cpu} (entry : Entry a s) : Cursor s 6 (afterPush s 6) :=
  ⟨rfl, entry.running, StackFrame.initial entry, rfl⟩

private theorem move_mem (s : Cpu) (r : GPR) (x pc : Address) :
    (movePC s r x pc).mem = s.mem := rfl

private theorem sub_mem (s : Cpu) (r : GPR) (x pc : Address) :
    (arithmetic s .sub r x pc).mem = s.mem := rfl

private theorem write_mem (s : Cpu) (width : Size) (p x pc : Address) :
    (writeAt s width p x pc).mem = s.mem.writeSize width p x := rfl

theorem prepare {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∃ t, Replay s.rip (continuation s) s (prepareTrace s) t ∧ HeaderReady s t := by
  have c6 := before_setup entry
  obtain ⟨h6, c7⟩ := c6.arithmeticAt (j := 7) entry .sub (.inr rfl) .rsp 8 4 rfl rfl
  obtain ⟨h7, c8⟩ := c7.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  obtain ⟨h8, c9⟩ := c8.moveAt (j := 9) entry .rbx .rsi 3 rfl rfl
  obtain ⟨h9, c10⟩ := c9.leaAt (j := 10) entry .rax .r15 11016 7 rfl rfl
  obtain ⟨h10, c11⟩ := c10.moveAt (j := 11) entry .rbp .rdx 3 rfl rfl
  obtain ⟨h11, c12⟩ := c11.subAt (j := 12) entry .rbp .rax rfl rfl
  obtain ⟨h12, c13⟩ := c12.leaAt (j := 13) entry .r12 .r15 5472 7 rfl rfl
  have low : 25 ≤ (output s).size := by change 25 ≤ 24 + 1 + _ + _; omega
  obtain ⟨h13, c14⟩ := c13.storeImm (j := 14) entry 16 9 0 rfl (by omega) rfl rfl
  obtain ⟨h14, c15⟩ := c14.storeImm (j := 15) entry 0 8 1304 rfl (by omega) rfl rfl
  obtain ⟨h15, c16⟩ := c15.storeImm (j := 16) entry 8 9 24 rfl (by omega) rfl rfl
  obtain ⟨h16, c17⟩ := c16.storeReg (j := 17) entry .b .rbx 24 5 rfl low rfl rfl
  obtain ⟨h17, c18⟩ := c17.leaAt (j := 18) entry .rdi .r12 25 5 rfl rfl
  obtain ⟨h18, c19⟩ := c18.moveAt (j := 19) entry .rsi .rbp 3 rfl rfl
  obtain ⟨h19, c20⟩ := c19.moveTag entry
  let tail := h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append
    (h13.append (h14.append (h15.append (h16.append (h17.append (h18.append h19))))))))))))
  refine ⟨_, (pushes entry 6 (by decide)).append tail, ?_⟩
  refine ⟨c20, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · exact Discv5.Bucket.X86_64.spill_one_less s 6
  · simp only [move_mem, sub_mem, write_mem, initialized, BitVec.add_zero]
    rfl

end Discv5.MsgFinish.X86_64
