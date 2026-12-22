import ImportedProofs.Secp256k1Sign.StepPacketCallX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open OnDatagram.X86_64

variable {buf : OnDatagram.Buffers} {size n : Nat} {A : Crypto.Baseline.Authority}

variable {input : OnDatagram.Input}

/-- Permissions for the precise packet and call state selected by the event loop. -/
def PacketAccess (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (buf : OnDatagram.Buffers) (s : Cpu)
    (input : OnDatagram.Input) (size n : Nat) : Prop :=
  ∃ p : Parameters, p.buffers = buf ∧ p.link = l ∧
    ∃ scope, FrameRights scope (invoke l base (.datagram input) s) buf ∧
      ∃ f g, ∃ h : StepHost A l p.decoder buf input f g (invoke l base (.datagram input) s),
        ∀ e : Entered l base buf (.datagram input) size (invoke l base (.datagram input) s),
          StepLoan (h.ticket e) (unread P s n)

def PacketRun (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (buf : OnDatagram.Buffers) (s : Cpu)
    (input : OnDatagram.Input) (t : Cpu) : Prop :=
  ∃ p : Parameters, p.buffers = buf ∧ p.link = l ∧
    ∃ a : Invocation p, a.input = input ∧
      a.authority = A ∧ a.cpu = (invoke l base (.datagram input) s) ∧
      ∃ z rest, Verified a z rest ∧ t = z.final

theorem PacketAccess.run (g : PacketAccess P l A base buf s input size n)
    (off : ∀ q, unread P s n q → ∀ k < 8, q ≠ s.regs.rsp-8 + BitVec.ofNat 64 k)
    (entered : Entered l base buf (.datagram input) size (invoke l base (.datagram input) s)) :
    ∃ t, PacketRun l A base buf s input t ∧ HandlerFrame P base (.datagram input) s t n := by
  obtain ⟨p,rfl,rfl,scope,rights,f,g,h,loan⟩ := g
  obtain ⟨z,rest,done,frame⟩ := h.call (params := p) entered scope rights (s₀ := s) rfl off (loan entered)
  exact ⟨_,⟨p,rfl,rfl,h.invocation (params := p) entered scope rights,rfl,rfl,rfl,z,rest,done,rfl⟩,frame⟩

end Discv5.Step.X86_64
