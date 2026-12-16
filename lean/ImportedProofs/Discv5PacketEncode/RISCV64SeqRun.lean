import ImportedProofs.Discv5PacketEncode.RISCV64DispatchKeep
import ImportedProofs.Discv5PacketEncode.RISCV64SeqRights
import ImportedProofs.Discv5PacketEncode.RISCV64FieldRun

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (view)
open Discv5.StoreBE.RISCV64 (pointer inputValue count)

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame}
    {text : Address → Prop} {xs : List UInt8}

theorem write_sequence (proof : Equal StoreBE.RISCV64.requirements)
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 96))
    (header : s.regs.get? .x9 = some l.head)
    (grant : WordRead p (put s .nextPC (fallPC linked base 96)) (l.head+88#64))
    (dst : s.regs.get? .x10 = some (l.head + 607#64)) (who : i.flag = 1)
    (w : Workspace l f i text)
    (unique : UniqueBacking p l f text)
    (sp : s.regs.get? .x2 = some f.workingSP)
    (rights : SequenceRights linked base p (sequenceArgs s base i.sequence.toBitVec) l text)
    (aligned : Sail.BitVec.access (sequencePC base) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run (put (sequenceArgs s base i.sequence.toBitVec) .nextPC (fallPC linked base 98)) =
      .ok true (put (sequenceArgs s base i.sequence.toBitVec) .nextPC (fallPC linked base 98)))
    (pos : 552 + xs.length = 607) (prior : ClearPrefix (ramView p s) l i xs) :
    let q := sequenceArgs s base i.sequence.toBitVec
    let u := sequenceStart linked base q
    BodyReplay linked base stop s ([(s,siteAt linked 96),(sequenceRead s base i.sequence.toBitVec,siteAt linked 97)] ++ [(q,siteAt linked 98)]) u ∧
    ∃ t trace, SequenceEffect (seqPlacement p) (base + (-3024 : Address)) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base 99) ∧ ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧
      Preserved s t ∧ BodyFrame l f text (ramView p s) (ramView p t) ∧
      ClearPrefix (ramView p t) l i (xs ++ (EthLibPacket.Base.ByteOrder.toBE 8 i.sequence.toNat).toList) := by
  let q := sequenceArgs s base i.sequence.toBitVec
  have bytes := prior.args.sequence who
  rw [view_word] at bytes
  obtain ⟨path,next,d,v,n,fill⟩ :=
    sequence_path region pc header grant bytes
  have stack := fill.stack
  have priorQ : ClearPrefix (ramView p q) l i xs := by
    have same : ramView p q = ramView p s := by unfold ramView view q; rw [fill.same]
    rw [same]
    exact prior
  have addr : pointer q = l.head + 607#64 := by unfold q; rw [pointer,d,dst]; rfl
  have val : inputValue q = i.sequence.toBitVec := by unfold q; rw [inputValue,v]; rfl
  obtain ⟨entry,sep⟩ := sequence_entry w unique rights (d.trans dst) v n (stack.trans sp)
  obtain ⟨jump,t,tr,effect,resume,img,saved,regs,body,after⟩ :=
    clear_sequence proof (region q fill) next n aligned zca entry sep w unique addr val pos priorQ
  have setup : Preserved s q := sequence_keep _
  have same : ramView p q = ramView p s := by unfold ramView view q; rw [fill.same]
  change BodyFrame l f text (ramView p q) (ramView p t) at body
  rw [same] at body
  exact ⟨path.append jump,t,tr,effect,resume,img,saved.trans stack,setup.trans regs,body,after⟩

end Discv5.PacketEncode.RISCV64
