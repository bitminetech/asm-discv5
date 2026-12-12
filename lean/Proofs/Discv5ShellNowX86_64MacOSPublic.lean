import Proofs.Discv5ShellNowX86_64MacOSDeterminism

namespace Discv5.ShellNow.X86_64.MacOS
open X86 Discv5.Baseline
set_option maxRecDepth 4000

def publicTrace (api : Val) (s : Cpu) : List Observation :=
  [⟨s.rip,4,none,none,false⟩,
   ⟨s.rip+4,5,none,none,false⟩,
   ⟨s.rip+9,6,some (s.rip+0x8c40,8),some (s.regs.rsp-16,8),false⟩,
   ⟨api,0,none,none,true⟩,
   ⟨s.rip+15,2,none,none,false⟩,
   ⟨s.rip+17,5,none,none,false⟩,
   ⟨s.rip+22,3,none,none,false⟩,
   ⟨s.rip+25,4,none,none,false⟩,
   ⟨s.rip+29,1,some (s.regs.rsp,8),none,false⟩]

theorem trace_shape {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    runTrace api c s = publicTrace api s := by
  have bd := before_divide e c
  have di := divided_info e c
  simp [runTrace, publicTrace, observe, callInstruction, reserved_pc, arguments_pc, arguments_sp,
    returned_pc, bd, di, released_pc, released_sp e c, Ea.addr, Ea.offset, BitVec.add_assoc,
    BitVec.sub_eq_add_neg]

theorem trace_public {left right : Grants} {api otherAPI : Val} {s t : Cpu} {c d : Completion}
    (es : Entry left api s) (et : Entry right otherAPI t) (same : PublicEq api otherAPI s t c d) :
    runTrace api c s = runTrace otherAPI d t := by
  rw [trace_shape es c, trace_shape et d]
  simp [publicTrace, same.base, same.stack, same.api]

end Discv5.ShellNow.X86_64.MacOS
