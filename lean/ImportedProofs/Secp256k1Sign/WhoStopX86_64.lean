import ImportedProofs.Secp256k1Sign.WhoSampledX86_64
import ImportedProofs.Secp256k1Sign.WhoStop

namespace Discv5.OnWhoareyou.X86_64

set_option maxRecDepth 48000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)

variable {s t u v : Cpu}

open Crypto.X86_64 (byteView)

variable {i : Input} {idx : Fin 32} {out : PacketEncode.Output} {l : LinkLayout}
    {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {code : Crypto.Baseline.Address → Prop} {buf : Arm64.Memory}

theorem Active.stop {r} (h : Active s i idx.val v) (opened : Opened s t)
    (valid : i.layout.Valid i.send) (w : waiting i = some idx.val)
    (bad : Rejected i idx r) (used : Consumed i (byteView v.mem))
    (queue : PacketEncode.SameBytes i.mem (byteView v.mem) i.layout.actions)
    (saved : ∀ i < 56, v.mem.read (savedBase s + BitVec.ofNat 64 i) =
      t.mem.read (savedBase s + BitVec.ofNat 64 i))
    (live : s.ms = none)
    (target : canonical (returnPC s) = true) :
    let z := execute (block l .exit) v
    route i = r ∧ Correct i code (byteView z.mem) ∧ Returned s v z ∧ z.mem = v.mem := by
  have top : v.regs.rsp = t.regs.rsp := h.stack.trans opened.stack.symm
  obtain ⟨abi,mem⟩ := restore l opened saved top live h.live target
  obtain ⟨path,ref⟩ := bad.effects w
  refine ⟨path,?_,abi,mem⟩
  dsimp only
  rw [mem]
  exact used.correct valid w queue ref

end Discv5.OnWhoareyou.X86_64
