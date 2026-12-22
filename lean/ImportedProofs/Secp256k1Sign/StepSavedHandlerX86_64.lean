import ImportedProofs.Secp256k1Sign.StepPacketResumeX86_64
import Equal.Discv5OnAddNodeX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}


open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

variable {buf : OnDatagram.Buffers} {size n : Nat} {c : Command}

theorem saved_handler
    (entered : Entered l base buf c size (invoke l base c s))
    (pc : t.rip = continuation (invoke l base c s))
    (sp : t.regs.rsp = (invoke l base c s).regs.rsp+8) (live : t.ms = none)
    (regs : Nonvolatile (invoke l base c s) t)
    (off : ∀ q, unread P s n q → ∀ k < 8, q ≠ s.regs.rsp-8 + BitVec.ofNat 64 k)
    (keep : ∀ q, unread P s n q → t.mem.read q = (invoke l base c s).mem.read q) :
    HandlerFrame P base c s t n := by
  have kept (q : Word) (hq : unread P s n q) : t.mem.read q = s.mem.read q := by
    refine (keep q hq).trans ?_
    exact Discv5.Bucket.X86_64.writeN_outside s.mem (s.regs.rsp-8) _
      (base + BitVec.ofNat 64 (afterHandler c)) 8 (off q hq)
  have stack : t.regs.rsp = s.regs.rsp := sp.trans (BitVec.sub_add_cancel _ _)
  refine ⟨pc.trans entered.link,regs.2.2.2.2.2,?_,regs.2.2.2.1,stack,live,
    fun j hj => kept _ (.inr (.inl ⟨j,hj,rfl⟩)),fun q hq => kept _ (.inl hq)⟩
  unfold limit
  rw [stack]
  exact same_word _ _ _ fun j hj => kept _ (.inr (.inr ⟨j,hj,rfl⟩))

end Discv5.Step.X86_64
