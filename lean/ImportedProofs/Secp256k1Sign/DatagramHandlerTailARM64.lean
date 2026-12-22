import ImportedProofs.Secp256k1Sign.DatagramCallerFrameARM64
import ImportedProofs.Secp256k1Sign.DatagramMessageFrameARM64
import ImportedProofs.Secp256k1Sign.DatagramHandshakeFrameARM64

namespace Discv5
open SendMessage (Layout Word)
open OnDatagram.ARM64 (Entered ParentByte ParentFrame Tail ExitAccess)

set_option maxRecDepth 48000
set_option maxHeartbeats 4000000

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {s x y : Arm64.State}
  {addr : OnDatagram.ARM64.LinkLayout} {buf : OnDatagram.Buffers}
  {packet : OnDatagram.Input} {msg : OnDatagram.Delivery}

namespace OnMessagePacket.ARM64

theorem DatagramCall.tail {i : Input} {c : Driver l code d b x} {es : List Event}
    (call : DatagramCall c i es y)
    (site : Entered addr s.pc (s.sp-96) buf packet msg x)
    (frame : ParentFrame addr s x)
    (apart : ∀ a more u, Reached c i (a :: more) u →
      ∀ q, ParentByte addr s q → CallerFree c a u q)
    (perm : ExitAccess addr s y) : Tail addr s msg.destination y := by
  obtain ⟨pc,sp,_⟩ := site.returned call.returned
  exact frame.tail pc call.returned.running sp perm
    (fun q hit => call.keep (fun a more u atSite => apart a more u atSite q hit))

end OnMessagePacket.ARM64

namespace OnHandshake.ARM64

theorem DatagramCall.tail {i : Input} {c : Driver l code d b x} {es : List Event}
    (call : DatagramCall c i es y)
    (site : Entered addr s.pc (s.sp-96) buf packet msg x)
    (frame : ParentFrame addr s x)
    (apart : ∀ a more u, Prefix c i (a :: more) u →
      ∀ q, ParentByte addr s q → CallerFree c a u q)
    (perm : ExitAccess addr s y) : Tail addr s msg.destination y := by
  obtain ⟨pc,sp,_⟩ := site.returned call.returned
  exact frame.tail pc call.returned.running sp perm
    (fun q hit => call.keep (fun a more u atSite => apart a more u atSite q hit))

end OnHandshake.ARM64

end Discv5
