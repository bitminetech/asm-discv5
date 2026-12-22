import ImportedProofs.Secp256k1Sign.StepPacketRunARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}


variable {buf : OnDatagram.Buffers} {c : Command} {n size : Nat}

/-- Caller bytes and event suffix needed on returning from a handler. -/
def unread (P : Word → Prop) (s : State) (n : Nat) (q : Word) :=
  P q ∨ (∃ j < n, q = position s + BitVec.ofNat 64 j)

theorem resume_handler
    (entry : Entered l base buf c size (invoke l base c s))
    (ret : RecordBuild.ARM64.Returned (invoke l base c s) t)
    (keep : ∀ q, unread P s n q → t.mem.read8 q = (invoke l base c s).mem.read8 q) :
    HandlerFrame P base c s t n := by
  exact ⟨ret.pc.trans entry.link, ret.registers 7, ret.registers 8, ret.registers 5,
    ret.stack, ret.live, fun j hj => keep _ (.inr ⟨j,hj,rfl⟩),
    fun q hq => keep _ (.inl hq)⟩

end Discv5.Step.ARM64
