import ImportedProofs.Secp256k1Sign.WhoSampledARM64
import ImportedProofs.Secp256k1Sign.WhoStop

namespace Discv5.OnWhoareyou.ARM64

set_option maxRecDepth 48000

open Arm64 Crypto.ARM64.Imported

variable {s t u v : State}


variable {i : Input} {idx : Fin 32} {out : PacketEncode.Output} {l : LinkLayout}
    {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {code : Crypto.Baseline.Address → Prop} {buf : Arm64.Memory}

theorem Active.stop {r} (h : Active s i idx.val v) (opened : Opened s t)
    (valid : i.layout.Valid i.send) (w : waiting i = some idx.val)
    (bad : Rejected i idx r) (used : Consumed i v.mem)
    (queue : PacketEncode.SameBytes i.mem v.mem i.layout.actions)
    (saved : ∀ i < 96, v.mem.read8 (t.sp + BitVec.ofNat 64 i) =
      t.mem.read8 (t.sp + BitVec.ofNat 64 i))
    (aligned : v.sp &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let z := runDecoded (block l .exit) v
    route i = r ∧ Correct i code z.mem ∧ RecordBuild.ARM64.Returned s z ∧ z.mem = v.mem := by
  have top : v.sp = t.sp := h.stack.trans opened.stack.symm
  obtain ⟨abi,mem⟩ := restore l opened saved top h.live aligned readable
  obtain ⟨path,ref⟩ := bad.effects w
  refine ⟨path,?_,abi,mem⟩
  dsimp only
  rw [mem]
  exact used.correct valid w queue ref

end Discv5.OnWhoareyou.ARM64
