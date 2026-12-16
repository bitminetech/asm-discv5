import Proofs.Discv5PacketEncodeX86_64SeqArgs

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Discv5.Baseline
open Discv5.Bucket.X86_64 (writeN_outside read_write_word)

def sequenceStart (base : Address) (p : Children) (s : Cpu) :=
  dispatchTo s p.storeBE (sitePC base 94)

theorem sequence_resume (proof : Equal StoreBE.X86_64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls 93 s)
    (fit : Region.Valid ⟨base,extent⟩) (width : s.regs.rdx = 8#64)
    (allowed : canonical p.storeBE = true)
    (entry : StoreBE.X86_64.Entry p.storeBE (sequenceStart base p s))
    (separate : Region.Disjoint ⟨base,extent⟩ ⟨s.regs.rdi,8⟩)
    (codeSafe : ∀ a, Region.Contains ⟨base,extent⟩ a → offLink s a) :
    let u := sequenceStart base p s
    Path base s [(s,⟨.call (.rel (Transfer.storeSequence.disp base p)),5⟩)] u ∧
    ∃ t trace, SequenceEffect p.storeBE u t trace ∧ Cursor base calls 94 t ∧
      StoreBE.X86_64.outputBytes t.mem ⟨s.regs.rdi,8⟩ = StoreBE.ethlibEncode s.regs.rsi 8 ∧
      t.regs.rsp = s.regs.rsp := by
  let u := sequenceStart base p s
  have shape : StoreBE.X86_64.output u = ⟨s.regs.rdi,8⟩ := by
    change (⟨s.regs.rdi,s.regs.rdx.toNat⟩ : Region) = _
    rw [width]; rfl
  obtain ⟨t,tr,post⟩ := sequence_effect proof entry (by rw [shape])
  have code (a) (inside : Region.Contains ⟨base,extent⟩ a) : t.mem.read a = s.mem.read a := by
    have outside : ¬(StoreBE.X86_64.output u).Contains a := by rw [shape]; exact separate a inside
    exact (post.frame _ outside).trans (writeN_outside s.mem _ _ (sitePC base 94) 8 (codeSafe a inside))
  have ptr : t.regs.rsp = s.regs.rsp-8#64+8#64 := post.sp
  rw [BitVec.sub_add_cancel] at ptr
  have link : u.mem.readSize .q u.regs.rsp = sitePC base 94 :=
    read_write_word s.mem _ _
  have data := post.bytes
  rw [shape] at data
  exact ⟨transfer_path .storeSequence rel start allowed,t,tr,post,
    ⟨post.live,post.run.returns.trans link,caller_preserved start.image fit code⟩,data,ptr⟩

end Discv5.PacketEncode.X86_64
