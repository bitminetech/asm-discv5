import ImportedProofs.Discv5OnAddNode.X86_64DecoderTrace
import ImportedProofs.Discv5NodesRecord.X86_64DecoderRegs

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

theorem copy_trace
    (a : Front e ba ea u) (b : Front f bb eb w) (pc : s.rip = t.rip) : ba = bb := by
  have left := a.copySite
  have right := b.copySite
  have same : Copy.X86_64.PublicEq a.a b.a := by
    exact ⟨by rw [left.pc,right.pc,pc],left.dst.trans right.dst.symm,left.src.trans right.src.symm,
      left.len.trans right.len.symm,left.sp.trans right.sp.symm,
      by rw [left.ret,right.ret,pc]⟩
  have trace := X86_64.discv5_copy.equal.publicTrace
  simp only [Copy.X86_64.requirements] at trace
  exact (trace _ _ _ _ _ _ _ _ a.copyEntry b.copyEntry same a.copied b.copied).1

theorem decoder_trace (a : Front e ba ea u) (b : Front f bb eb w)
    (regs : s.regs = t.regs) (pc : s.rip = t.rip)
    (caller : e.decoder.caller = f.decoder.caller) (point : e.decoder.point = f.decoder.point)
    (verify : e.decoder.verify = f.decoder.verify) :
    ∃ obs x y, a.decoder.Completed obs x ∧
      SerialResult (deployment l s mode).scope a.decoder.cpu x a.decoder.wire obs ∧
      b.decoder.Completed obs y ∧
      SerialResult (deployment l t mode).scope b.decoder.cpu y b.decoder.wire obs := by
  refine OnAddNode.X86_64.paired_decoder a.decoder b.decoder ?_ (decoder_regs a b regs) ?_ ?_ ?_
    (a.offset.trans b.offset.symm) (a.wire.trans b.wire.symm) (Nat.le_refl 10240)
  · simp only [deployment,pc]
  · rw [a.authorities.1,b.authorities.1,caller]
  · rw [a.authorities.2.1,b.authorities.2.1,point]
  · rw [a.authorities.2.2,b.authorities.2.2,verify]

end Discv5.NodesRecord.X86_64
