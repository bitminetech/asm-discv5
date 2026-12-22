import ImportedProofs.Secp256k1Sign.StepPacketRunRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}


variable {buf : OnDatagram.Buffers} {c : Command} {n size : Nat}

/-- Caller bytes and event suffix needed on returning from a handler. -/
def unread (P : Word → Prop) (s : CPU) (n : Nat) (q : Word) :=
  P q ∨ (∃ j < n, q = s.reg 22 + BitVec.ofNat 64 j)

theorem resume_handler
    (entry : Entered l base buf c size (invoke l base c s))
    (ret : RecordChange.RISCV64.WrapperReturnABI (invoke l base c s) t)
    (keep : ∀ q, unread P s n q → t.mem.read8 q = (invoke l base c s).mem.read8 q) :
    HandlerFrame P base c s t n := by
  refine ⟨ret.continuation.trans entry.link,?_,?_,?_,?_,fun j hj => keep _ (.inr ⟨j,hj,rfl⟩),
    fun q hq => keep _ (.inl hq)⟩
  · simpa [invoke,entryState,CPU.reg,CPU.put] using ret.saves (22,56) (by decide +kernel)
  · simpa [invoke,entryState,CPU.reg,CPU.put] using ret.saves (23,64) (by decide +kernel)
  · simpa [invoke,entryState,CPU.reg,CPU.put] using ret.saves (20,40) (by decide +kernel)
  · simpa [invoke,entryState,CPU.reg,CPU.put] using ret.stack

end Discv5.Step.RISCV64
