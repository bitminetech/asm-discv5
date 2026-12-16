import Requirements.Discv5StoreBEX86_64

namespace Discv5.SendMessage.X86_64
open Discv5.Baseline
open X86
open Discv5.StoreBE.X86_64

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

/-- Only the low four bytes of the incremented session counter enter the nonce. -/
structure PrefixEffect (base : Val) (s t : Cpu) (trace : List Observation) : Prop where
  run : Call base s t trace
  live : t.ms = none
  length : trace.length = 36
  bytes : outputBytes t.mem (output s) = StoreBE.ethlibEncode s.regs.rsi 4
  keep : keptRegs t.regs = keptRegs s.regs
  platform : keptExtras t = keptExtras s
  sp : t.regs.rsp = s.regs.rsp + 8#64
  frame : ∀ a, ¬(output s).Contains a → t.mem.read a = s.mem.read a
  entry : Entry base s
  width : (output s).size = 4

theorem prefix_effect (proof : Equal StoreBE.X86_64.requirements)
    {base : Val} {s : Cpu}
    (entry : Entry base s) (width : (output s).size = 4) :
    ∃ t trace, PrefixEffect base s t trace := by
  have termination := proof.termination
  have reference := proof.reference
  have abi := proof.abi
  have safety := proof.memorySafety
  simp only [StoreBE.X86_64.requirements] at termination reference abi safety
  obtain ⟨t,tr,run,len⟩ := (termination base s entry).1
  have data := reference base s t tr entry run
  obtain ⟨keep,platform,sp,_⟩ := abi base s t tr entry run
  obtain ⟨_,_,_,frame⟩ := safety base s t tr entry run
  have live := ((termination base s entry).2 t tr run).2.2
  rw [width] at len data
  exact ⟨t,tr,run,live,len,data,keep,platform,sp,frame,entry,width⟩

end Discv5.SendMessage.X86_64
