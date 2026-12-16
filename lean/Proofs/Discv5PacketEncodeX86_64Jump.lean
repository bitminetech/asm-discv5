import Proofs.Discv5PacketEncodeX86_64Width

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

theorem skip_challenge (rel : Relocations base p calls) (start : Cursor base calls 86 s)
    (allowed : canonical (sitePC base 94) = true) :
    let t := s.setRip (sitePC base 94)
    Path base s [(s,⟨.jmp (.rel 31),2⟩)] t ∧ Cursor base calls 94 t := by
  have edge : s.rip + BitVec.ofNat 64 2 + 31 = sitePC base 94 := by
    rw [start.pc,sitePC,BitVec.add_assoc base,BitVec.add_assoc base]; rfl
  have effect : step ⟨.jmp (.rel 31),2⟩ s = s.setRip (sitePC base 94) := by
    rw [step_jmp_rel 31 start.live (by rw [edge]; exact allowed),edge]; rfl
  exact ⟨start.more rel rfl effect (.done _),start.live,rfl,start.image⟩

def successZero (s : Cpu) := step ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩ s

theorem success_path (rel : Relocations base p calls) (start : Cursor base calls 144 s)
    (allowed : canonical (sitePC base 147) = true) :
    let u := successZero s
    let t := u.setRip (sitePC base 147)
    Path base s [(s,⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),(u,⟨.jmp (.rel 5),2⟩)] t ∧
    Cursor base calls 147 t ∧ t.regs.rax = 0#64 ∧ t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  let u := successZero s
  have zero : Cursor base calls 145 u ∧ u.regs.rax = 0#64 ∧ u.mem = s.mem ∧ u.regs.rsp = s.regs.rsp := by
    unfold u successZero
    rw [step_xor_reg_reg .d .rax .rax start.live,BitVec.xor_self]
    refine ⟨⟨start.live,?_,start.image⟩,rfl,rfl,rfl⟩
    change s.rip + 2#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have edge : u.rip + BitVec.ofNat 64 2 + 5 = sitePC base 147 := by
    rw [zero.1.pc,sitePC,BitVec.add_assoc base,BitVec.add_assoc base]; rfl
  have effect : step ⟨.jmp (.rel 5),2⟩ u = u.setRip (sitePC base 147) := by
    rw [step_jmp_rel 5 zero.1.live (by rw [edge]; exact allowed),edge]; rfl
  exact ⟨start.more rel rfl rfl (zero.1.more rel rfl effect (.done _)),
    ⟨zero.1.live,rfl,zero.1.image⟩,zero.2⟩

end Discv5.PacketEncode.X86_64
