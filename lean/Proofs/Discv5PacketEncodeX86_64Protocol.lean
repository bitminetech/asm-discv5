import Proofs.Discv5PacketEncodeX86_64Resume

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

private def protoEA : Ea := {ripRel := true, disp := 550}

def protocol1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rdi := s.regs.rax}, rip := u.rip + 3#64}
def protocol2 (s : Cpu) : Cpu :=
  let u := protocol1 s
  {u with regs := {u.regs with rsi := s.rip + 10#64 + 550#64}, rip := u.rip + 7#64}
def protocolArgs (s : Cpu) : Cpu :=
  let u := protocol2 s
  {u with regs := {u.regs with rdx := 6#64}, rip := u.rip + 5#64}

def protocolTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s, ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩),
   (protocol1 s, ⟨.lea .q .rsi (protoEA), 7⟩),
   (protocol2 s, ⟨.mov .d (.reg .rdx) (.imm 6), 5⟩)]

theorem protocol_path (rel : Relocations base p calls) (start : Cursor base calls 45 s) :
    let t := protocolArgs s
    Path base s (protocolTrace s) t ∧ Cursor base calls 48 t ∧
    t.regs.rdi = s.regs.rax ∧
    t.regs.rsi = base + BitVec.ofNat 64 protocolOffset ∧ t.regs.rdx = 6#64 ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  let u1 := protocol1 s
  have c1 : Cursor base calls 46 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 3#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : step ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ s = u1 := by
    rw [step_mov_reg_reg .q .rdi .rax start.live]
    simp [u1,protocol1,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set]
  let u2 := protocol2 s
  have c2 : Cursor base calls 47 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.rip + 7#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : step ⟨.lea .q .rsi (protoEA), 7⟩ u1 = u2 := by
    rw [step_lea .q .rsi (protoEA) c1.live rfl]
    have ea : (protoEA).offset u1 (u1.rip + 7#64) = s.rip + 10#64 + 550#64 := by
      simp [protoEA,Ea.offset,u1,protocol1,BitVec.add_assoc]
    rw [show BitVec.ofNat 64 7 = 7#64 from rfl,ea]
    simp [u2,protocol2,Value.writeView_q,Regs.set,u1]
  let u3 := protocolArgs s
  have c3 : Cursor base calls 48 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.rip + 5#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : step ⟨.mov .d (.reg .rdx) (.imm 6), 5⟩ u2 = u3 := by
    rw [step_mov_reg_imm .d .rdx 6 c2.live]; rfl
  have addr : (protocolArgs s).regs.rsi = base + BitVec.ofNat 64 protocolOffset := by
    change s.rip + 10#64 + 550#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (.done _))),c3,rfl,addr,rfl,rfl,rfl⟩

end Discv5.PacketEncode.X86_64
