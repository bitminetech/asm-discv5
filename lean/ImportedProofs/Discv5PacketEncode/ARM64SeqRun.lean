import ImportedProofs.Discv5PacketEncode.ARM64DispatchKeep
import ImportedProofs.Discv5PacketEncode.ARM64SeqRights

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

open Discv5.Baseline

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame}
    {text : Address → Prop} {xs : List UInt8}

theorem write_sequence (proof : Equal StoreBE.ARM64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls 89 s) (header : s.readReg64 (.gpr 19) = l.head)
    (grant : s.mem.canRead (l.head+88#64) 8 = true)
    (dst : s.readReg64 .x0 = l.head + 607#64) (who : i.flag = 1)
    (w : Workspace l f i text)
    (sp : s.sp = f.workingSP) (rights : SequenceRights base p s l text)
    (pos : 552 + xs.length = 607) (prior : ClearPrefix s.mem l i xs) :
    let q := sequenceArgs s i.sequence.toBitVec
    let u := sequenceStart base p q
    Path base calls s ([(s,.ldr .W64 .X64 false .x1 (.Offset (.gpr 19) 88)),
      (sequenceRead s i.sequence.toBitVec,.moveWide .W64 .MOVZ .x2 8 0)] ++ [(q,.bl (Transfer.storeSequence.disp base p))]) u ∧
    ∃ t trace, SequenceEffect p.storeBE u t trace ∧ Cursor base calls 92 t ∧
      t.sp = s.sp ∧
      Preserved s t ∧ BodyFrame l f text s.mem t.mem ∧
      ClearPrefix t.mem l i (xs ++ (EthLibPacket.Base.ByteOrder.toBE 8 i.sequence.toNat).toList) := by
  let q := sequenceArgs s i.sequence.toBitVec
  have bytes := prior.args.sequence who
  obtain ⟨path,next,d,v,n,stack,mem⟩ :=
    sequence_path rel start header grant bytes
  have held : SequenceRights base p q l text :=
    ⟨rights.code,rights.parent,rights.image,rights.fit,rights.child,rights.outside,
      rights.write⟩
  obtain ⟨entry,sep⟩ := sequence_entry w next held (d.trans dst) n (stack.trans sp)
  obtain ⟨jump,t,tr,effect,resume,saved,regs,body,after⟩ :=
    clear_sequence proof rel next rights.code n entry sep w (d.trans dst) v pos prior
  have setup : Preserved s q := sequence_keep _
  exact ⟨path.append jump,t,tr,effect,resume,saved.trans stack,setup.trans regs,body,after⟩

end Discv5.PacketEncode.ARM64
