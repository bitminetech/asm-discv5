import ImportedProofs.Discv5NodesRecord.RISCV64DecoderRegs

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {p : Placement} {base : Address} {d : Descriptor l} {s : Machine} {linked : LinkedImage} {t : Machine}
    {e : FrontLoad d p base s linked} {f : FrontLoad d p base t linked}
    {ba bb : List Copy.RISCV64.Access} {ea eb : Trace} {u w : Machine}

theorem copy_trace
    (a : Front e ba ea u) (b : Front f bb eb w) : ba = bb := by
  have left := a.copySite
  have right := b.copySite
  have same : Copy.RISCV64.SamePublic a.a b.a := by
    refine ⟨?_,?_,?_,left.sp.trans right.sp.symm,?_⟩
    · simp [Copy.RISCV64.pointer,left.dst,right.dst]
    · simp [Copy.RISCV64.sourcePointer,left.src,right.src]
    · simp [Copy.RISCV64.count,left.len,right.len]
    · simp [Copy.RISCV64.link,left.ret,right.ret]
  have trace := RISCV64.discv5_copy.equal.publicTrace
  simp only [Copy.RISCV64.requirements] at trace
  exact (trace _ _ _ _ _ _ _ _ a.copyEntry b.copyEntry same a.copied b.copied).1

/-- A common first-return trace for the two actual Sail inputs. Both
    executions also carry the complete result and resource bound. -/
theorem decoder_trace (a : Front e ba ea u) (b : Front f bb eb w)
    (regs : ∀ i, Crypto.RISCV64.SailPort.readGpr s i = Crypto.RISCV64.SailPort.readGpr t i) :
    ∃ tr : Trace, ∃ left right x y, tr.steps ≤ decoderBound linked ∧
      a.lane.Scheduled 0 tr left x ∧ Finished a.lane left x ∧
      b.lane.Scheduled 0 tr right y ∧ Finished b.lane right y := by
  obtain ⟨ha⟩ := a.decodeEntry
  obtain ⟨hb⟩ := b.decodeEntry
  obtain ⟨tr,bound,⟨left,x,path,done⟩,⟨right,y,path',done'⟩⟩ :=
    ENRDecode.RISCV64.Both.complete ha.toLoader hb.toLoader (decoder_regs a b regs) 0 0
  exact ⟨tr,left,right,x,y,bound,done.scheduled ha path,done,done'.scheduled hb path',done'⟩

end Discv5.NodesRecord.RISCV64
