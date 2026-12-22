import ImportedProofs.Secp256k1Sign.StepPacketCallRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open LeanRV64D
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RecordChange.RISCV64 (projection)
open OnDatagram.RISCV64

variable {buf : OnDatagram.Buffers} {size n : Nat} {m : RegisterMachine}

variable {input : OnDatagram.Input}

/-- Permissions for the precise packet and call state selected by the event loop. -/
def PacketAccess (P : Word → Prop) (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU) (m : RegisterMachine)
    (input : OnDatagram.Input) (size n : Nat) : Prop :=
  ∃ p : Parameters, p.buffers = buf ∧
    ∃ r : Runtime p.layout p.ordinary, r.link = l ∧ r.entered = m ∧
      r.initial = (invoke l base (.datagram input) s) ∧
      ∃ h : StepHost r p.moves p.decoder p.place buf input,
        ∀ e : Entered r.link base buf (.datagram input) size r.initial,
          StepLoan (h.ticket e) (unread P s n)

def PacketRun (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU) (m : RegisterMachine)
    (input : OnDatagram.Input) (t : CPU) : Prop :=
  ∃ p : Parameters, p.buffers = buf ∧
    ∃ a : Invocation p, a.input = input ∧
      a.runtime.link = l ∧ a.runtime.entered = m ∧ a.runtime.initial = (invoke l base (.datagram input) s) ∧
      ∃ z rest, Verified a z rest ∧ t = z.final

theorem PacketAccess.run (g : PacketAccess P l base buf s m input size n)
    (entered : Entered l base buf (.datagram input) size (invoke l base (.datagram input) s)) :
    ∃ t, PacketRun l base buf s m input t ∧ HandlerFrame P base (.datagram input) s t n := by
  obtain ⟨p,rfl,r,rfl,rfl,start,h,loan⟩ := g
  rw [← start] at entered
  obtain ⟨z,rest,done,frame⟩ := h.call (params := p) entered start (loan entered)
  exact ⟨_,⟨p,rfl,h.invocation (params := p) entered,rfl,rfl,rfl,start,z,rest,done,rfl⟩,frame⟩

end Discv5.Step.RISCV64
