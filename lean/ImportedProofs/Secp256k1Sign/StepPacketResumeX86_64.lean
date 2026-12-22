import ImportedProofs.Secp256k1Sign.StepPacketRunX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}


variable {buf : OnDatagram.Buffers} {c : Command} {n size : Nat}

/-- Caller bytes and event suffix and the saved end pointer needed on returning from a handler. -/
def unread (P : Word → Prop) (s : Cpu) (n : Nat) (q : Word) :=
  P q ∨ (∃ j < n, q = position s + BitVec.ofNat 64 j) ∨
  (∃ j < 8, q = s.regs.rsp + BitVec.ofNat 64 j)

theorem resume_handler
    (entry : Entered l base buf c size (invoke l base c s))
    {body : Cpu} (ret : IDVerify.X86_64.CallerABI.Returned (invoke l base c s) body t)
    (off : ∀ q, unread P s n q → ∀ k < 8, q ≠ s.regs.rsp-8 + BitVec.ofNat 64 k)
    (keep : ∀ q, unread P s n q → t.mem.read q = (invoke l base c s).mem.read q) :
    HandlerFrame P base c s t n := by
  have same (q : Word) (hq : unread P s n q) : t.mem.read q = s.mem.read q := by
    refine (keep q hq).trans ?_
    exact Discv5.Bucket.X86_64.writeN_outside s.mem (s.regs.rsp-8) _
      (base + BitVec.ofNat 64 (afterHandler c)) 8 (off q hq)
  have stack : t.regs.rsp = s.regs.rsp := by
    have st : t.regs.rsp = s.regs.rsp-8+8 := ret.stack
    exact st.trans (BitVec.sub_add_cancel _ _)
  refine ⟨ret.pc.trans entry.link,ret.registers 5,?_,ret.registers 3,stack,ret.live,
    fun j hj => same _ (.inr (.inl ⟨j,hj,rfl⟩)),fun q hq => same _ (.inl hq)⟩
  unfold limit
  rw [stack]
  exact same_word _ _ _ fun j hj => same _ (.inr (.inr ⟨j,hj,rfl⟩))

end Discv5.Step.X86_64
