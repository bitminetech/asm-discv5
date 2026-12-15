import ImportedProofs.Discv5OnAddNode.X86_64CopyTrace

namespace Discv5.Copy.X86_64
open X86 Discv5.Baseline

private theorem witness {g : Grants} {s : Cpu} (entry : Entry g s) :
    Completed s (afterCall s) (callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat) := by
  have sites : ∀ offset ∈ offsets, offset < Image.x86_64.length := by decide +kernel
  refine ⟨replay s entry.live entry.dfClear entry.loaded entry.canonicalReturn ?_ ?_ ?_ ?_, rfl⟩
  · intro offset member equal
    change continuation s = (code s).base + BitVec.ofNat 64 offset at equal
    exact entry.externalReturn (equal ▸ Bucket.X86_64.offset_in entry.codeValid (sites offset member))
  · intro i hi j hj equal
    exact entry.separateCode _ (Bucket.X86_64.offset_in entry.codeValid hj)
      (equal.symm ▸ Bucket.X86_64.offset_in entry.destinationValid hi)
  · intro i hi j hj equal
    exact entry.separateStack _ (Bucket.X86_64.offset_in entry.stackValid hj)
      (equal.symm ▸ Bucket.X86_64.offset_in entry.destinationValid hi)
  · intro i hi j hj equal
    exact entry.separate _ (Bucket.X86_64.offset_in entry.sourceValid hj)
      (equal.symm ▸ Bucket.X86_64.offset_in entry.destinationValid hi)

theorem copy_register_state {g : Grants} {s t : Cpu} {trace : List Observation}
    (entry : Entry g s) (completed : Completed s t trace) :
    t = afterCall s ∧ trace = callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat :=
  completed.1.unique (witness entry).1 completed.2 (witness entry).2

end Discv5.Copy.X86_64

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : Cpu} {mode : LinkLayout} {t : Cpu}
    {e : Entry l s mode} {f : Entry l t mode}
    {ba bb : List Copy.X86_64.Observation} {ea eb : List Observation} {u w : Cpu}

open Discv5.NodeAdd.X86_64 (spillAddress)

private theorem push_regs (a b : Cpu) (x y : Val) (h : a.regs = b.regs) :
    (a.push .q x).regs = (b.push .q y).regs := by
  simp only [Cpu.push,Cpu.setReg,Cpu.writeMem,h]

theorem decoder_regs (a : Front e ba ea u) (b : Front f bb eb w) (regs : s.regs = t.regs) :
    a.decoder.cpu.regs = b.decoder.cpu.regs := by
  have initial : a.a.regs = b.a.regs := by
    rw [a.setup,b.setup]
    unfold handoff Cpu.setRip
    apply push_regs
    simp only [beforeCall,checked,guarded,frameState,afterPush,spillAddress,Cpu.setRip,
      Cpu.setFlags,Cpu.setReg,regs]
  have after : a.b.regs = b.b.regs := by
    rw [(Copy.X86_64.copy_register_state a.copyEntry a.copied).1,
      (Copy.X86_64.copy_register_state b.copyEntry b.copied).1]
    simp only [Copy.X86_64.afterCall,initial]
  rw [a.cpuAt,b.cpuAt,a.activation,b.activation]
  unfold invoke Cpu.setRip
  apply push_regs
  simp only [after]

end Discv5.OnAddNode.X86_64
