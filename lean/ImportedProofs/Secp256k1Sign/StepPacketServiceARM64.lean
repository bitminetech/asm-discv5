import ImportedProofs.Secp256k1Sign.StepPacketCallARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open OnDatagram.ARM64

variable {buf : OnDatagram.Buffers} {size n : Nat}

variable {input : OnDatagram.Input}

/-- Permissions for the precise packet and call state selected by the event loop. -/
def PacketAccess (P : Word → Prop) (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : State)
    (input : OnDatagram.Input) (size n : Nat) : Prop :=
  ∃ p : Parameters, p.buffers = buf ∧ p.link = l ∧
    ∃ scope, FrameRights scope (invoke l base (.datagram input) s) buf ∧
      ∃ h : StepHost l p.decoder buf input (invoke l base (.datagram input) s),
        ∀ e : Entered l base buf (.datagram input) size (invoke l base (.datagram input) s),
          StepLoan (h.ticket e) (unread P s n)

def PacketRun (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : State)
    (input : OnDatagram.Input) (t : State) : Prop :=
  ∃ p : Parameters, p.buffers = buf ∧ p.link = l ∧
    ∃ a : Invocation p, a.input = input ∧
      a.cpu = (invoke l base (.datagram input) s) ∧
      ∃ z rest, Verified a z rest ∧ t = z.final

theorem PacketAccess.run (g : PacketAccess P l base buf s input size n)
    (entered : Entered l base buf (.datagram input) size (invoke l base (.datagram input) s)) :
    ∃ t, PacketRun l base buf s input t ∧ HandlerFrame P base (.datagram input) s t n := by
  obtain ⟨p,rfl,rfl,scope,rights,h,loan⟩ := g
  obtain ⟨z,rest,done,frame⟩ := h.call (params := p) entered scope rights (s₀ := s) rfl (loan entered)
  exact ⟨_,⟨p,rfl,rfl,h.invocation (params := p) entered scope rights,rfl,rfl,z,rest,done,rfl⟩,frame⟩

end Discv5.Step.ARM64
