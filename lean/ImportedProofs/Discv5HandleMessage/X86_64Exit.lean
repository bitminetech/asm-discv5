import Proofs.Discv5HandleMessageX86_64Saved
import ImportedProofs.Discv5HandleMessage.X86_64ParserFrame

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 450000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode.X86_64 (fixedRegs)
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (spillAddress spillRegister)
variable {code : Address → Prop} {t : Cpu}

private theorem byte_held {m n : Mem} (h : Shield code (byteView m) (byteView n))
    (a : Address) (k : code a) : n.read a = m.read a := h.byte a k

theorem leave (entry : SaveEntry initial)
    (cursor : Cursor initial 71 t)
    (sp : t.regs.rsp = (stack initial).base) (fixed : fixedRegs t = fixedRegs initial)
    (held : Shield code (byteView (frameState initial).mem) (byteView t.mem))
    (cover : ∀ q, (stack initial).Contains q → code q)
    (linkCover : ∀ j < 8, code (initial.regs.rsp + BitVec.ofNat 64 j))
    (top : initial.regs.rsp.toNat + 8 ≤ 2^64)
    (back : canonical (continuation initial) = true) :
    ∃ v, Replay initial.rip (continuation initial) t (finishTrace initial) v ∧
      v.mem = t.mem ∧ OnPing.X86_64.Returned initial v := by
  obtain ⟨words,link⟩ := saved_after (m := t.mem) entry
    (fun a hit => byte_held held a (cover a hit))
    (fun j hj => byte_held held _ (linkCover j hj)) top
  obtain ⟨v,path,pc,sp',live,mem,_,regs,machine⟩ := finish entry cursor sp words back link
  have platform' := PacketEncode.X86_64.platform_of_kept machine
  exact ⟨v,path,mem,pc,sp',live,regs,platform'.trans fixed⟩

end Discv5.HandleMessage.X86_64
