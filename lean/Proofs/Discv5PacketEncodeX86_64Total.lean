import Proofs.Discv5PacketEncodeX86_64Header

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

def messageSize (s : Cpu) (n : Val) : Cpu :=
  {s with regs := {s.regs with rdx := n}, rip := s.rip+4#64}
def withTag (s : Cpu) (n : Val) : Cpu :=
  let a := messageSize s n
  {a with regs := {a.regs with rdx := n+16#64}, flags := Flags.add .q n 16 a.flags, rip := a.rip+4#64}
def withMessage (s : Cpu) (n : Val) : Cpu :=
  let b := withTag s n
  {b with regs := {b.regs with rcx := s.regs.rcx+(n+16#64)}
          flags := Flags.add .q s.regs.rcx (n+16#64) b.flags
          rip := b.rip+3#64}

def totalState (s : Cpu) (n : Val) :=
  if s.regs.r15 = 1#64 then s else withMessage s n

def totalTrace (s : Cpu) (n : Val) : List (Cpu × Instr) :=
  if s.regs.r15 = 1#64 then [] else
    [(s,⟨.mov .q (.reg .rdx) (.mem (atReg .r13 16)),4⟩),
     (messageSize s n,⟨.bin .add .q (.reg .rdx) (.imm 16),4⟩),
     (withTag s n,⟨.bin .add .q (.reg .rcx) (.reg .rdx),3⟩)]

theorem total_path (rel : Relocations base p calls)
    (start : Cursor base calls (if s.regs.r15 = 1#64 then 32 else 29) s)
    {n : Val}
    (loaded : s.regs.r15 ≠ 1#64 → s.mem.readSize .q (s.regs.r13+16#64) = n) :
    Path base s (totalTrace s n) (totalState s n) ∧
    Cursor base calls 32 (totalState s n) := by
  by_cases ch : s.regs.r15 = 1#64
  · simp only [totalTrace,totalState,if_pos ch] at *
    exact ⟨.done _,start⟩
  simp only [totalTrace,totalState,if_neg ch] at *
  let a := messageSize s n
  let b := withTag s n
  have ca : Cursor base calls 30 a := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have cb : Cursor base calls 31 b := by
    refine ⟨start.live,?_,start.image⟩
    change a.rip + 4#64 = _
    rw [ca.pc,sitePC,BitVec.add_assoc]; rfl
  have first : step ⟨.mov .q (.reg .rdx) (.mem (atReg .r13 16)),4⟩ s = a := by
    rw [step_mov_reg_mem .q .rdx _ start.live rfl]
    have addr : (atReg .r13 16).addr s (s.rip+4#64) = s.regs.r13+16#64 := by
      simp [atReg,Ea.addr,Ea.offset,Regs.get]
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl,addr]
    simp [a,messageSize,Value.writeView_q,Regs.set,loaded ch]
  have second : step ⟨.bin .add .q (.reg .rdx) (.imm 16),4⟩ a = b := by
    rw [Discv5.Bucket.X86_64.immediate_add _ _ _ _ ca.live]
    simp [a,b,withTag,messageSize,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.set,Regs.get,Value.writeView_q]
  have last : step ⟨.bin .add .q (.reg .rcx) (.reg .rdx),3⟩ b = withMessage s n := by
    rw [step_add_reg_reg .q .rcx .rdx cb.live]
    simp [b,withMessage,withTag,messageSize,Cpu.getReg,Flags.addResult,Regs.set,Regs.get,Value.writeView_q]
  refine ⟨start.more rel rfl first (ca.more rel rfl second (cb.more rel rfl last (.done _))),
    start.live,?_,start.image⟩
  change b.rip + 3#64 = _
  rw [cb.pc,sitePC,BitVec.add_assoc]; rfl

theorem total_result (s : Cpu) (n : Val) :
    let t := totalState s n
    t.regs.rcx = wireTotal (s.regs.r15) (s.regs.rcx) n ∧
    t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem := by
  dsimp only [totalState,wireTotal]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.X86_64
