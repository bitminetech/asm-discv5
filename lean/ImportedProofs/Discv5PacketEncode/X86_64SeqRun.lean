import ImportedProofs.Discv5PacketEncode.X86_64DispatchKeep
import ImportedProofs.Discv5PacketEncode.X86_64SeqRights

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Discv5.Baseline
open Discv5.Bucket.X86_64 (writeN_outside read_write_word)

open Crypto.X86_64 (byteView)
variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame}
    {text : Address → Prop} {xs : List UInt8}

theorem write_sequence (proof : Equal StoreBE.X86_64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls 90 s) (header : s.regs.rbx = l.head)
    (dst : s.regs.rax = l.head + 607#64) (who : i.flag = 1)
    (w : Workspace l f i text)
    (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    (rights : SequenceRights base p s text)
    (pos : 552 + xs.length = 607) (prior : ClearPrefix (byteView s.mem) l i xs) :
    let q := sequenceArgs s i.sequence.toBitVec
    let u := sequenceStart base p q
    Path base s ([(s,⟨.mov .q (.reg .rdi) (.reg .rax),3⟩),
      (sequenceMove s,⟨.mov .q (.reg .rsi) (.mem {base := some .rbx,disp := 88}),4⟩),
      (sequenceRead s i.sequence.toBitVec,⟨.mov .d (.reg .rdx) (.imm 8),5⟩)] ++ [(q,⟨.call (.rel (Transfer.storeSequence.disp base p)),5⟩)]) u ∧
    ∃ t trace, SequenceEffect p.storeBE u t trace ∧ Cursor base calls 94 t ∧
      t.regs.rsp = s.regs.rsp ∧
      Preserved s t ∧ BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
      ClearPrefix (byteView t.mem) l i (xs ++ (EthLibPacket.Base.ByteOrder.toBE 8 i.sequence.toNat).toList) := by
  let q := sequenceArgs s i.sequence.toBitVec
  have bytes := prior.args.sequence who
  rw [← Crypto.X86_64.byteView_read64] at bytes
  obtain ⟨path,next,d,v,n,stack,mem⟩ :=
    sequence_path rel start header bytes
  have held : SequenceRights base p q text :=
    ⟨rights.code,rights.parent,rights.image,rights.fit,rights.child,rights.outside,
      rights.target,rights.loop,rights.exit,rights.continuation⟩
  obtain ⟨entry,sep,safe⟩ := sequence_entry w next held (d.trans dst) n arch (stack.trans sp)
  obtain ⟨jump,t,tr,effect,resume,saved,regs,body,after⟩ :=
    clear_sequence proof rel next rights.code n rights.target entry sep safe w arch (stack.trans sp) (d.trans dst) v pos prior
  have setup : Preserved s q := sequence_keep _
  exact ⟨path.append jump,t,tr,effect,resume,saved.trans stack,setup.trans regs,body,after⟩

end Discv5.PacketEncode.X86_64
