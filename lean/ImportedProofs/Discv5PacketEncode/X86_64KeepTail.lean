import ImportedProofs.Discv5PacketEncode.X86_64AfterMask
import ImportedProofs.Discv5PacketEncode.X86_64CipherBlock

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

private theorem stack_length_after_tail (base : Val) (lengths : Lengths s i a) :
    Lengths (tailSlotState base s) i a := by
  have away (n : Nat) (fit : n = 2344 ∨ n = 2352) :
      Apart (s.regs.rsp + BitVec.ofNat 64 n) (s.regs.rsp + 2360#64) := by
    intro j hj k hk eq
    rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_right_inj s.regs.rsp] at eq
    have values := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at values
    omega
  exact ⟨(word_outside (away 2344 (.inl rfl)) s.mem s.regs.rax).trans lengths.1,
    (word_outside (away 2352 (.inr rfl)) s.mem s.regs.rax).trans lengths.2⟩

theorem keep_tail (w : Workspace l f i text)
    (sizes : Buffers l i a) (arch : f.isa = .x86_64)
    (rel : Relocations base p calls)
    (start : AtBody base p calls g l f i a text 127 s)
    (ptr : s.regs.rax = Segment.sealedBody.dst l f i a)
    (packet : PacketPrefix (byteView s.mem) l i a) :
    let t := tailSlotState base s
    Path base s (tailSlotTrace s) t ∧
    AtBody base p calls g l f i a text 128 t ∧ TailPointer t l f i a ∧
    Ambient s t ∧ ReturnFrame l f text (byteView s.mem) (byteView t.mem) ∧
    PacketPrefix (byteView t.mem) l i a := by
  let t := tailSlotState base s
  have dest := ptr.trans (Segment.next l f sizes).1.symm
  obtain ⟨path,pc,regs,stack,tail,frame,packet'⟩ :=
    save_tail rel start.pc w sizes arch start.stack start.host.site.valid start.host.site.mapped dest packet
  have ambient : Ambient s t := rfl
  exact ⟨path,⟨start.host.via_return ambient frame,pc,start.regs.transport regs,stack,
    stack_length_after_tail base start.lengths⟩,tail,ambient,frame,packet'⟩

end Discv5.PacketEncode.X86_64
