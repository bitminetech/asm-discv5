import Proofs.Discv5EmitFoundX86_64RecordCopy

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline

structure Copied (c w : Cpu) (events : List Discv5.Copy.X86_64.Observation) : Prop where
  completed : Discv5.Copy.X86_64.Completed c w events
  live : w.ms = none
  length : events.length = c.regs.rdx.toNat + 4
  kept : Discv5.Copy.X86_64.kept w = Discv5.Copy.X86_64.kept c
  stack : w.regs.rsp = c.regs.rsp + 8#64
  returned : w.rip = Discv5.Copy.X86_64.continuation c
  bytes : Discv5.Copy.X86_64.readBytes w.mem c.regs.rdi c.regs.rdx.toNat =
    Discv5.Copy.X86_64.readBytes c.mem c.regs.rsi c.regs.rdx.toNat
  outside : ∀ a, ¬(Discv5.Copy.X86_64.destination c).Contains a → w.mem.read a = c.mem.read a

theorem invoke_copy {g : Grants} {c : Cpu} (copy : CheckedCopy)
    (entry : Discv5.Copy.X86_64.Entry (copyGrants g) c) :
    ∃ w events, Copied c w events := by
  obtain ⟨w, events, run, live, length⟩ := (copy.termination (copyGrants g) c entry).1
  obtain ⟨kept, stack, returned⟩ := copy.abi (copyGrants g) c w events entry run
  have data := (copy.reference (copyGrants g) c w events entry run).1
  have outside := (copy.memorySafety (copyGrants g) c w events entry run).2
  exact ⟨w, events, ⟨run, live, length, kept, stack, returned, data, outside⟩⟩

end Discv5.EmitFound.X86_64
