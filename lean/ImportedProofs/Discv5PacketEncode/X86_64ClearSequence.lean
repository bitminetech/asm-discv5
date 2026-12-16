import ImportedProofs.Discv5PacketEncode.Octet
import ImportedProofs.Discv5PacketEncode.X86_64CopyFrame
import Proofs.Discv5PacketEncodeX86_64SeqCall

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

theorem clear_sequence (proof : Equal StoreBE.X86_64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls 93 s)
    (fit : Region.Valid ⟨base,extent⟩) (width : s.regs.rdx = 8#64)
    (allowed : canonical p.storeBE = true)
    (entry : StoreBE.X86_64.Entry p.storeBE (sequenceStart base p s))
    (separate : Region.Disjoint ⟨base,extent⟩ ⟨s.regs.rdi,8⟩)
    (codeSafe : ∀ a, Region.Contains ⟨base,extent⟩ a → offLink s a)
    (w : Workspace l f i text)
    (arch : f.isa = .x86_64) (sp0 : s.regs.rsp = f.workingSP)
    (dest : s.regs.rdi = l.head + 607#64)
    (value : s.regs.rsi = i.sequence.toBitVec)
    (pos : 552 + xs.length = 607) (prior : ClearPrefix (byteView s.mem) l i xs) :
    let u := sequenceStart base p s
    Path base s [(s,⟨.call (.rel (Transfer.storeSequence.disp base p)),5⟩)] u ∧
    ∃ t trace, SequenceEffect p.storeBE u t trace ∧ Cursor base calls 94 t ∧
      t.regs.rsp = s.regs.rsp ∧
      ClearPrefix (byteView t.mem) l i (xs ++ (EthLibPacket.Base.ByteOrder.toBE 8 i.sequence.toNat).toList) := by
  obtain ⟨path,t,tr,effect,resume,bytes,sp⟩ :=
    sequence_resume proof rel start fit width allowed entry separate codeSafe
  have sub := Segment.slice (off := 607) (count := 8) w.valid.header.1 (by simp [Layout.header])
  have seq : sequenceAt (byteView t.mem) l i := by
    intro j
    rw [dest,value] at bytes
    have data := congrArg (fun bs : List (BitVec 8) => bs[j.val]!) bytes
    dsimp only at data
    rw [getElem!_pos (StoreBE.ethlibEncode i.sequence.toBitVec 8) j.val (by simp [j.isLt] : j.val < (StoreBE.ethlibEncode i.sequence.toBitVec 8).length)] at data
    refine Eq.trans ?_ data
    simp [StoreBE.X86_64.outputBytes,getElem!_pos,j.isLt]
  refine ⟨path,t,tr,effect,resume,sp,
    prior.append w pos (count := 8) (by decide) ⟨sub.1,?_⟩ (sequence_content seq)⟩
  intro q h link away
  let u := sequenceStart base p s
  have outside : ¬(StoreBE.X86_64.output u).Contains q := by
    change ¬Region.Contains ⟨s.regs.rdi,s.regs.rdx.toNat⟩ q
    rw [dest,width]
    exact away
  exact (effect.frame _ outside).trans
    (writeN_outside s.mem _ _ (sitePC base 94) 8 (away_link w.stack arch sp0 q link))

end Discv5.PacketEncode.X86_64
