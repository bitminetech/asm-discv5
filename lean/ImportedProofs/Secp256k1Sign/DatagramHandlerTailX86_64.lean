import ImportedProofs.Secp256k1Sign.DatagramCallerFrameX86_64
import ImportedProofs.Secp256k1Sign.DatagramMessageFrameX86_64
import ImportedProofs.Secp256k1Sign.DatagramHandshakeFrameX86_64

namespace Discv5
open SendMessage (Layout Word)
open OnDatagram.X86_64 (Entered ParentByte ParentFrame Tail ExitAccess)

set_option maxRecDepth 48000
set_option maxHeartbeats 4000000

variable {auth : MsgFinish.X86_64.Authority} {A : Crypto.Baseline.Authority}
  {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {s x y : X86.Cpu}
  {addr : OnDatagram.X86_64.LinkLayout} {buf : OnDatagram.Buffers}
  {packet : OnDatagram.Input} {msg : OnDatagram.Delivery}

namespace OnMessagePacket.X86_64

theorem DatagramCall.tail {i : Input} {c : Driver auth l code d b x} {es : List Event}
    (call : DatagramCall c i es y)
    (site : Entered addr s.rip (s.regs.rsp-56) buf packet msg x)
    (frame : ParentFrame A addr s x)
    (apart : ∀ a more u, Reached c i (a :: more) u →
      ∀ q, ParentByte addr s q → CallerFree i c a u q)
    (perm : ExitAccess A addr s msg.destination y) : Tail A addr s msg.destination y := by
  obtain ⟨pc,sp,_⟩ := site.returned call.returned perm.exit
  exact frame.tail pc call.returned.running sp perm
    (fun q hit => call.keep (fun a more u atSite => apart a more u atSite q hit))

end OnMessagePacket.X86_64

namespace OnHandshake.X86_64

theorem DatagramCall.tail {i : Input} {c : Driver auth l code d b x} {es : List Event}
    (call : DatagramCall c i es y)
    (site : Entered addr s.rip (s.regs.rsp-56) buf packet msg x)
    (frame : ParentFrame A addr s x)
    (apart : ∀ a more u, Prefix c i (a :: more) u →
      ∀ q, ParentByte addr s q → CallerFree c a u q)
    (perm : ExitAccess A addr s msg.destination y) : Tail A addr s msg.destination y := by
  obtain ⟨pc,sp,_⟩ := site.returned call.returned perm.exit
  exact frame.tail pc call.returned.running sp perm
    (fun q hit => call.keep (fun a more u atSite => apart a more u atSite q hit))

end OnHandshake.X86_64

end Discv5
