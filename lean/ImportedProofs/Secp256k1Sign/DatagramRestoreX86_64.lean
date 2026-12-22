import ImportedProofs.Secp256k1Sign.DatagramMessageX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeFinishX86_64

namespace Discv5.OnDatagram.X86_64

set_option maxRecDepth 48000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)

theorem exit_decoded (l : LinkLayout) : block l .exit = RecordChange.X86_64.leave := rfl

variable {s t v : Cpu}

theorem restore (l : LinkLayout) (opened : Opened s t)
    (saved : ∀ i < 56, v.mem.read (savedBase s + BitVec.ofNat 64 i) =
      t.mem.read (savedBase s + BitVec.ofNat 64 i))
    (top : v.regs.get .rsp = t.regs.get .rsp) (live : s.ms = none)
    (active : v.ms = none) (target : canonical (returnPC s) = true) :
    let z := execute (block l .exit) v
    Returned s v z ∧ z.mem = v.mem := by
  rw [exit_decoded]
  rw [opened.memory] at saved
  exact RecordChange.X86_64.finish_frame saved live active target (top.trans opened.stack)

end Discv5.OnDatagram.X86_64
