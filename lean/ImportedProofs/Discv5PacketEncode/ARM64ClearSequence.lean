import ImportedProofs.Discv5PacketEncode.ARM64DispatchKeep
import ImportedProofs.Discv5PacketEncode.Octet
import ImportedProofs.Discv5PacketEncode.ARM64CopyFrame
import Proofs.Discv5PacketEncodeARM64SeqCall

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

open Discv5.Baseline

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame}
    {text : Address → Prop} {xs : List UInt8}

theorem clear_sequence (proof : Equal StoreBE.ARM64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls 91 s)
    (fit : Region.Valid ⟨base,624⟩) (width : s.readReg64 .x2 = 8#64)
    (entry : StoreBE.ARM64.Entry p.storeBE (sequenceStart base p s))
    (separate : Region.Disjoint ⟨base,624⟩ ⟨s.readReg64 .x0,8⟩)
    (w : Workspace l f i text)
    (dest : s.readReg64 .x0 = l.head + 607#64)
    (value : s.readReg64 .x1 = i.sequence.toBitVec)
    (pos : 552 + xs.length = 607) (prior : ClearPrefix s.mem l i xs) :
    let u := sequenceStart base p s
    Path base calls s [(s,.bl (Transfer.storeSequence.disp base p))] u ∧
    ∃ t trace, SequenceEffect p.storeBE u t trace ∧ Cursor base calls 92 t ∧
      t.sp = s.sp ∧
      Preserved s t ∧ BodyFrame l f text s.mem t.mem ∧
      ClearPrefix t.mem l i (xs ++ (EthLibPacket.Base.ByteOrder.toBE 8 i.sequence.toNat).toList) := by
  obtain ⟨path,t,tr,effect,resume,bytes,sp⟩ :=
    sequence_resume proof rel start fit width entry separate
  have sub := Segment.slice (off := 607) (count := 8) w.valid.header.1 (by simp [Layout.header])
  have seq : sequenceAt t.mem l i := by
    intro j
    rw [dest,value] at bytes
    have data := congrArg (fun bs : List (BitVec 8) => bs[j.val]!) bytes
    dsimp only at data
    rw [getElem!_pos (StoreBE.ethlibEncode i.sequence.toBitVec 8) j.val (by simp [j.isLt] : j.val < (StoreBE.ethlibEncode i.sequence.toBitVec 8).length)] at data
    refine Eq.trans ?_ data
    obtain ⟨j,hj⟩ := j
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Memory.readBytes,BitVec.add_assoc]
  have frame : WriteFrame l f text s.mem t.mem (clearWrite l 607 8) := by
    refine ⟨sub.1,?_⟩
    intro q h link away
    let u := sequenceStart base p s
    have outside : ¬(StoreBE.ARM64.output u).Contains q := by
      change ¬Region.Contains ⟨s.readReg64 .x0,(s.readReg64 .x2).toNat⟩ q
      rw [dest,width]
      exact away
    have same : t.mem.cells q = s.mem.cells q := effect.frame _ outside
    rw [Memory.read8,Memory.read8,same]
  have jump : Preserved s (sequenceStart base p s) := by
    unfold sequenceStart
    exact jump_keep _ _
  exact ⟨path,t,tr,effect,resume,sp,jump.trans (sequence_preserved effect),
    frame.clear_frame w (by decide) (by decide),
    prior.append w pos (by decide : 607 + 8 ≤ 1064) frame (sequence_content seq)⟩

end Discv5.PacketEncode.ARM64
