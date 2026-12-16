import ImportedProofs.Discv5PacketEncode.X86_64Operands
import ImportedProofs.Discv5PacketEncode.X86_64PostHost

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

open Discv5.NodeAdd.X86_64 (spillAddress spillRegister continuation)
open Crypto.X86_64 (byteView_read64)

theorem exit_words {t : Cpu} (w : Workspace l f i text)
    (entry : SaveEntry p calls s) (arch : f.isa = .x86_64) (ptr : f.sp = s.regs.rsp)
    (frame : ReturnFrame l f text (byteView (checkedState l s i).mem) (byteView t.mem)) :
    (∀ k < 6, t.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (spillRegister k)) ∧
    t.mem.readSize .q s.regs.rsp = continuation s := by
  have fit := w.stack.upper
  rw [Frame.linkSize,arch,ptr] at fit
  obtain ⟨_,saved,link⟩ := saved_at_exit entry fit (checked_frame s l i)
  constructor
  · intro k hk
    have loc : f.saved.base + BitVec.ofNat 64 (8*(5-k)) = spillAddress s (k+1) := by
      simp only [Frame.saved,Frame.slot,Frame.low,Frame.depth,arch,ptr,spillAddress,
        BitVec.sub_eq_add_neg,BitVec.add_assoc]
      have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases cases with (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl
    have word := frame.saved.word (8*(5-k)) (by rw [Frame.saved,arch]; change 8*(5-k)+8 ≤ 48; omega)
    rw [loc,← byteView_read64,← byteView_read64] at word
    exact word.trans (saved k hk)
  · have loc : f.parentLink.base = s.regs.rsp := by
      simp only [Frame.parentLink,Frame.slot,Frame.low,BitVec.sub_add_cancel,ptr]
    have word := frame.link.first (by rw [Frame.parentLink,Frame.slot,Frame.linkSize,arch]; exact Nat.le_refl 8)
    rw [loc,← byteView_read64,← byteView_read64] at word
    exact word.trans link

end Discv5.PacketEncode.X86_64
