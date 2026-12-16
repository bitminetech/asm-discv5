import ImportedProofs.Discv5PacketEncode.RISCV64DispatchKeep
import ImportedProofs.Discv5PacketEncode.Octet
import ImportedProofs.Discv5PacketEncode.RISCV64CopyFrame
import Proofs.Discv5PacketEncodeRISCV64SeqCall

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

theorem clear_sequence (proof : Equal StoreBE.RISCV64.requirements)
    (start : Ready linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 98))
    (width : s.regs.get? .x12 = some 8#64)
    (aligned : Sail.BitVec.access (base + (-3024 : Address)) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC linked base 98)) =
      .ok true (put s .nextPC (fallPC linked base 98)))
    (entry : StoreBE.RISCV64.Entry (seqPlacement p) (base + (-3024 : Address)) (sequenceStart linked base s))
    (separate : ∀ a, (callerCode base).Contains a → ∀ j < 8,
      (p.physical a).toNat ≠ (p.physical (pointer s + BitVec.ofNat 64 j)).toNat)
    (w : Workspace l f i text)
    (unique : UniqueBacking p l f text)
    (dest : pointer s = l.head + 607#64)
    (value : inputValue s = i.sequence.toBitVec)
    (pos : 552 + xs.length = 607) (prior : ClearPrefix (ramView p s) l i xs) :
    let u := sequenceStart linked base s
    BodyReplay linked base stop s [(s,siteAt linked 98)] u ∧
    ∃ t trace, SequenceEffect (seqPlacement p) (base + (-3024 : Address)) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base 99) ∧ ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧
      Preserved s t ∧ BodyFrame l f text (ramView p s) (ramView p t) ∧
      ClearPrefix (ramView p t) l i (xs ++ (EthLibPacket.Base.ByteOrder.toBE 8 i.sequence.toNat).toList) := by
  obtain ⟨path,t,tr,effect,resume,img,sp,bytes⟩ :=
    sequence_resume proof start pc width aligned zca entry separate
  have sub := Segment.slice (off := 607) (count := 8) w.valid.header.1 (by simp [Layout.header])
  have seq : sequenceAt (ramView p t) l i := by
    intro j
    rw [dest,value] at bytes
    exact bytes j
  have frame : WriteFrame l f text (ramView p s) (ramView p t) (clearWrite l 607 8) := by
    refine ⟨sub.1,?_⟩
    intro q h link away
    let u := sequenceStart linked base s
    have dst : pointer u = pointer s := by simp [pointer,u,sequenceStart,dispatchTo,read_put_other]
    have len : (StoreBE.RISCV64.output u).size = 8 := by
      simp [StoreBE.RISCV64.output,count,u,sequenceStart,dispatchTo,read_put_other,width]
    have outside : ¬StoreBE.RISCV64.outputBacking (seqPlacement p) u (p.physical q).toNat := by
      rintro ⟨j,hj,eq⟩
      rw [len] at hj
      rw [dst,dest] at eq
      have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ sub.1 j hj
      have own : (packetScope l f text).exclusive _ := .inr (.inl (sub.2 _ hit))
      exact away ((unique _ h _ own eq).symm ▸ hit)
    exact congrArg (fun v : Option (BitVec 8) => v.getD 0) (effect.frame _ outside)
  have jump : Preserved s (sequenceStart linked base s) := by
    unfold sequenceStart
    exact jump_keep _ _
  exact ⟨path,t,tr,effect,resume,img,sp,jump.trans (sequence_preserved effect),
    frame.clear_frame w (by decide) (by decide),
    prior.append w pos (by decide : 607 + 8 ≤ 1064) frame (sequence_content seq)⟩

end Discv5.PacketEncode.RISCV64
