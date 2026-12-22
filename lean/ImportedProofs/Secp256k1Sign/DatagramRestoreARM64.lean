import ImportedProofs.Secp256k1Sign.DatagramMessageARM64
import ImportedProofs.Secp256k1Sign.RecordChangeFinishARM64

namespace Discv5.OnDatagram.ARM64

set_option maxRecDepth 48000

open Arm64 Crypto.ARM64.Imported

theorem exit_decoded (l : LinkLayout) : block l .exit = RecordChange.ARM64.leave := rfl

variable {s t v : State}

theorem restore (l : LinkLayout) (opened : Opened s t)
    (saved : ∀ i < 96, v.mem.read8 (t.sp + BitVec.ofNat 64 i) =
      t.mem.read8 (t.sp + BitVec.ofNat 64 i))
    (top : v.sp = t.sp) (live : v.status = .Running) (aligned : v.sp &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let z := runDecoded (block l .exit) v
    RecordBuild.ARM64.Returned s z ∧ z.mem = v.mem := by
  rw [exit_decoded]
  rw [opened.stack,opened.memory] at saved
  exact RecordChange.ARM64.finish_frame saved (top.trans opened.stack) live aligned readable

end Discv5.OnDatagram.ARM64
