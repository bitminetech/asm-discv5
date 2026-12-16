import ImportedProofs.Discv5OnAddNode.X86_64DecoderRegs
import ImportedProofs.Discv5NodesRecord.X86_64Front

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {t : Cpu}
    {e : FrontLoad d s mode} {f : FrontLoad d t mode}
    {ba bb : List Copy.X86_64.Observation} {ea eb : List Observation} {u w : Cpu}

open Discv5.NodeAdd.X86_64 (spillAddress)

private theorem push_regs (a b : Cpu) (x y : Val) (h : a.regs = b.regs) :
    (a.push .q x).regs = (b.push .q y).regs := by
  simp only [Cpu.push,Cpu.setReg,Cpu.writeMem,h]

theorem decoder_regs (a : Front e ba ea u) (b : Front f bb eb w) (regs : s.regs = t.regs) :
    a.decoder.cpu.regs = b.decoder.cpu.regs := by
  have initial : a.a.regs = b.a.regs := by
    obtain ⟨x,mx,hx⟩ := a.copySite.setup
    obtain ⟨y,my,hy⟩ := b.copySite.setup
    rw [hx,hy]
    unfold handoff Cpu.setRip
    apply push_regs
    simp only [movePC,addressed,headerState,mx.shape,my.shape,checked,guarded,frameState,afterPush,spillAddress,Cpu.setRip,
      Cpu.setFlags,Cpu.setReg,regs]
  have after : a.b.regs = b.b.regs := by
    rw [(Copy.X86_64.copy_register_state a.copyEntry a.copied).1,
      (Copy.X86_64.copy_register_state b.copyEntry b.copied).1]
    simp only [Copy.X86_64.afterCall,initial]
  rw [a.cpuAt,b.cpuAt,a.activation,b.activation]
  unfold invoke Cpu.setRip
  apply push_regs
  simp only [after]

end Discv5.NodesRecord.X86_64
