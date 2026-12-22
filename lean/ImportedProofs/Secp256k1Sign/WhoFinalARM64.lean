import ImportedProofs.Secp256k1Sign.WhoDeadlineARM64
import ImportedProofs.Secp256k1Sign.WhoRestoreARM64

namespace Discv5.OnWhoareyou.ARM64

set_option maxRecDepth 48000

open Arm64 Crypto.ARM64.Imported

variable {s t u v : State}


variable {i : Input} {idx : Fin 32} {out : PacketEncode.Output} {l : LinkLayout}
    {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {code : Crypto.Baseline.Address → Prop} {buf : Arm64.Memory}

theorem ResendCall.deliver (h : ResendCall l s i idx.val u) (opened : Opened s t)
    (posted : Posted i idx keys out buf u.mem)
    (valid : i.layout.Valid i.send) (counts : RequestsResend.Counts i.layout i.mem)
    (result : RequestsResend.ARM64.ResultState i.layout (forwarded i keys out) idx code u v)
    (saved : ∀ i < 96, v.mem.read8 (t.sp + BitVec.ofNat 64 i) =
      t.mem.read8 (t.sp + BitVec.ofNat 64 i))
    (aligned : v.sp &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let z := runDecoded (block l .exit) v
    v.pc = s.pc + 556 ∧ RecordBuild.ARM64.Returned s z ∧ z.mem = v.mem ∧
    Delivered i idx keys out code u.mem v.mem := by
  have top := result.abi.sp.trans (h.stack.trans opened.stack.symm)
  obtain ⟨abi,mem⟩ := restore l opened saved top result.abi.running aligned readable
  exact ⟨result.abi.pc.trans h.back,abi,mem,posted.deliver valid counts result.effect⟩

end Discv5.OnWhoareyou.ARM64
