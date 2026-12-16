import Requirements.Discv5StoreBERISCV64

namespace Discv5.PacketEncode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

/-- The sequence word follows the sixteen-byte WHOAREYOU identity nonce. -/
structure SequenceEffect (p : Placement) (base : Address) (s t : Machine) (trace : List Access) : Prop where
  run : Call base s t trace
  length : trace.length = 51
  bytes : ∀ j : Fin 8, virtualMemory p t (pointer s + BitVec.ofNat 64 j.val) =
    (StoreBE.ethlibEncode (inputValue s) 8)[j.val]'(by simp [j.isLt])
  keep : Kept s t
  sp : t.regs.get? .x2 = s.regs.get? .x2
  frame : ∀ a, ¬outputBacking p s a → t.mem[a]? = s.mem[a]?
  ram : RAMFrame p.ordinary s t
  entry : Entry p base s
  width : (output s).size = 8

theorem sequence_effect (proof : Equal StoreBE.RISCV64.requirements)
    {p : Placement} {base : Address} {s : Machine}
    (entry : Entry p base s) (width : (output s).size = 8) :
    ∃ t trace, SequenceEffect p base s t trace := by
  have termination := proof.termination
  have reference := proof.reference
  have abi := proof.abi
  have safety := proof.memorySafety
  simp only [StoreBE.RISCV64.requirements] at termination reference abi safety
  obtain ⟨t,tr,run,len⟩ := (termination p base s entry).1
  have data := reference p base s t tr entry run
  obtain ⟨keep,sp,_⟩ := abi p base s t tr entry run
  obtain ⟨_,_,frame,ram⟩ := safety p base s t tr entry run
  rw [width] at len
  simp only [width] at data
  refine ⟨t,tr,run,len,?_,keep,sp,frame,ram,entry,width⟩
  intro j
  exact data ⟨j.val,by rw [width]; exact j.isLt⟩

end Discv5.PacketEncode.RISCV64
