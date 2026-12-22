import ImportedProofs.Secp256k1Sign.WhoDeadlineX86_64
import ImportedProofs.Secp256k1Sign.WhoRestoreX86_64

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

theorem ResendCall.deliver (h : ResendCall l s i idx.val u) (opened : Opened s t)
    (posted : Posted i idx keys out buf (byteView u.mem))
    (valid : i.layout.Valid i.send) (counts : RequestsResend.Counts i.layout i.mem)
    (result : RequestsResend.X86_64.ResultState i.layout (forwarded i keys out) idx code u v)
    (saved : ∀ i < 56, v.mem.read (savedBase s + BitVec.ofNat 64 i) =
      t.mem.read (savedBase s + BitVec.ofNat 64 i))
    (live : s.ms = none)
    (target : canonical (returnPC s) = true) :
    let z := execute (block l .exit) v
    v.rip = s.rip + 593 ∧ Returned s v z ∧ z.mem = v.mem ∧
    Delivered i idx keys out code (byteView u.mem) (byteView v.mem) := by
  have top : v.regs.rsp = t.regs.rsp := by
    have frame : t.regs.rsp = s.regs.rsp - 56 := opened.stack
    rw [result.abi.sp,h.stack,frame]
    rw [show (64 : BitVec 64) = 56 + 8#64 by decide,← BitVec.sub_sub,BitVec.sub_add_cancel]
  obtain ⟨abi,mem⟩ := restore l opened saved top live result.abi.running target
  exact ⟨result.abi.pc.trans h.back,abi,mem,posted.deliver valid counts result.effect⟩

end Discv5.OnWhoareyou.X86_64
