import Proofs.Discv5PacketEncodeX86_64Restore
import Proofs.Discv5PacketEncodeX86_64Verdict

namespace Discv5.PacketEncode.X86_64
open X86
open Discv5.NodeAdd.X86_64 (continuation spillAddress spillRegister Nonvolatile platformState)

set_option maxRecDepth 26000
set_option maxHeartbeats 2300000

variable {targets : Children} {calls : CallWords} {initial s : Cpu}

def invalidStatus (s : Cpu) : Cpu := {s with regs := {s.regs with rax := 6}, rip := s.rip+5#64}

theorem invalid_path (entry : SaveEntry targets calls initial)
    (cursor : Cursor initial.rip calls 146 s) :
    Path initial.rip s [(s,⟨.mov .d (.reg .rax) (.imm 6),5⟩)] (invalidStatus s) ∧
    Cursor initial.rip calls 147 (invalidStatus s) ∧ (invalidStatus s).regs.rax = 6#64 ∧
    (invalidStatus s).mem = s.mem ∧ (invalidStatus s).regs.rsp = s.regs.rsp := by
  have eff : step ⟨.mov .d (.reg .rax) (.imm 6),5⟩ s = invalidStatus s := by
    rw [step_mov_reg_imm .d .rax 6 cursor.live]; rfl
  refine ⟨cursor.more entry.relocations rfl eff (.done _),⟨cursor.live,?_,cursor.image⟩,rfl,rfl,rfl⟩
  change s.rip + 5#64 = _
  rw [cursor.pc,sitePC,BitVec.add_assoc]; rfl

theorem invalid_return (entry : SaveEntry targets calls initial)
    (cursor : Cursor initial.rip calls 146 s) (sp : s.regs.rsp = (stack initial).base)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (canonicalReturn : canonical (continuation initial) = true)
    (link : s.mem.readSize .q initial.regs.rsp = continuation initial) :
    let u := invalidStatus s
    let t := finishState initial (release initial u)
    Path initial.rip s ((s,⟨.mov .d (.reg .rax) (.imm 6),5⟩) :: finishTrace initial u) t ∧
      t.rip = continuation initial ∧ t.regs.rsp = initial.regs.rsp + 8#64 ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs.rax = 6#64 ∧ Nonvolatile initial t ∧
      platformState t = platformState s := by
  obtain ⟨run,next,code,_⟩ := invalid_path entry cursor
  obtain ⟨last,pc,ptr,live,mem,value,keep⟩ := finish entry next sp saved canonicalReturn link
  exact ⟨run.append last,pc,ptr,live,mem,value.trans code,keep⟩

end Discv5.PacketEncode.X86_64
