import Proofs.Discv5PacketEncodeX86_64Jump
import Proofs.Discv5PacketEncodeX86_64Sequence

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

private def seqEA : Ea := {base := some .rbx,disp := 88}

def sequenceMove (s : Cpu) : Cpu := {s with regs := {s.regs with rdi := s.regs.rax},rip := s.rip+3#64}
def sequenceRead (s : Cpu) (v : Val) : Cpu :=
  let a := sequenceMove s
  {a with regs := {a.regs with rsi := v},rip := a.rip+4#64}
def sequenceArgs (s : Cpu) (v : Val) : Cpu :=
  let b := sequenceRead s v
  {b with regs := {b.regs with rdx := 8#64},rip := b.rip+5#64}

theorem sequence_path (rel : Relocations base p calls) (start : Cursor base calls 90 s)
    {head v : Val} (header : s.regs.rbx = head) (value : s.mem.readSize .q (head+88#64) = v) :
    let t := sequenceArgs s v
    Path base s [(s,⟨.mov .q (.reg .rdi) (.reg .rax),3⟩),
      (sequenceMove s,⟨.mov .q (.reg .rsi) (.mem seqEA),4⟩),
      (sequenceRead s v,⟨.mov .d (.reg .rdx) (.imm 8),5⟩)] t ∧
    Cursor base calls 93 t ∧ t.regs.rdi = s.regs.rax ∧ t.regs.rsi = v ∧
    t.regs.rdx = 8#64 ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem := by
  let a := sequenceMove s
  let b := sequenceRead s v
  have ca : Cursor base calls 91 a := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip+3#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have cb : Cursor base calls 92 b := by
    refine ⟨start.live,?_,start.image⟩
    change a.rip+4#64 = _
    rw [ca.pc,sitePC,BitVec.add_assoc]; rfl
  have first : step ⟨.mov .q (.reg .rdi) (.reg .rax),3⟩ s = a := by
    rw [step_mov_reg_reg .q .rdi .rax start.live]
    simp [a,sequenceMove,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set]
  have second : step ⟨.mov .q (.reg .rsi) (.mem seqEA),4⟩ a = b := by
    rw [step_mov_reg_mem .q .rsi _ ca.live rfl]
    have addr : seqEA.addr a (a.rip+4#64) = head+88#64 := by
      simp [seqEA,Ea.addr,Ea.offset,a,sequenceMove,header,Regs.get]
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl,addr]
    simp [a,b,sequenceMove,sequenceRead,Value.writeView_q,value,Regs.set]
  have last : step ⟨.mov .d (.reg .rdx) (.imm 8),5⟩ b = sequenceArgs s v := by
    rw [step_mov_reg_imm .d .rdx 8 cb.live]; rfl
  refine ⟨start.more rel rfl first (ca.more rel rfl second (cb.more rel rfl last (.done _))),
    ⟨start.live,?_,start.image⟩,rfl,rfl,rfl,rfl,rfl⟩
  change b.rip+5#64 = _
  rw [cb.pc,sitePC,BitVec.add_assoc]; rfl

end Discv5.PacketEncode.X86_64
