import ImportedProofs.Secp256k1Sign.WhoDeadlineRISCV64
import ImportedProofs.Secp256k1Sign.WhoRestoreRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.PacketEncode.RISCV64 (ramView)
open Discv5.Bucket.RISCV64 (Placement)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64
open PacketEncode.RISCV64 (translation)
open Reseed.RISCV64 (VirtualState)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : CPU} {i : Input} {j : Fin 32} {l : LinkLayout}
    {p : Placement} {m n : RegisterMachine}

variable {out : PacketEncode.Output} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}

variable {code seen owned : Crypto.Baseline.Address → Prop} {buf : Arm64.Memory}

theorem ResendCall.deliver (h : ResendCall l s i j.val u) (opened : Opened s t)
    (posted : Posted i j keys out buf u.mem)
    (valid : i.layout.Valid i.send) (input : i.Valid) (w : waiting i = some j.val)
    (counts : RequestsResend.Counts i.layout i.mem)
    (start : VirtualState (translation p seen owned) m u)
    (visible : ∀ q, held i q ∨ i.layout.actions.Contains q → seen q)
    (stop : RegistersAgree n v)
    (result : RequestsResend.RISCV64.ResultState i.layout (forwarded i keys out) j code p m n)
    (saved : ∀ b < 104, v.mem.read8 (t.reg 2 + BitVec.ofNat 64 b) =
      t.mem.read8 (t.reg 2 + BitVec.ofNat 64 b))
    (gp : v.reg 3 = s.reg 3) (tp : v.reg 4 = s.reg 4)
    (even : s.reg 1 &&& ~~~(1#64) = s.reg 1) :
    let z := RecordChange.RISCV64.exitState v
    v.pc = s.pc + 510 ∧ RecordChange.RISCV64.WrapperReturnABI s z ∧ z.mem = v.mem ∧
    Delivered i j keys out code (ramView p m) (ramView p n) := by
  have before := posted.keep (t := ramView p m) valid input w counts
    (fun q hit => start.ram q (visible q hit))
  have back : m.regs.get? .x1 = some (u.reg 1) := reg_eq (start.regs.gprs 1)
  have pc := result.abi.pc
  rw [LogDistance.RISCV64.link,back,Option.getD_some] at pc
  have a2 : m.regs.get? .x2 = some (u.reg 2) := reg_eq (start.regs.gprs 2)
  have b2 : n.regs.get? .x2 = some (v.reg 2) := reg_eq (stop.gprs 2)
  have top := (Option.some.inj (b2.symm.trans (result.abi.sp.trans a2))).trans
    (h.stack.trans opened.stack.symm)
  obtain ⟨abi,mem⟩ := restore opened saved top gp tp even
  exact ⟨(Option.some.inj (stop.pc.symm.trans pc)).trans h.back,abi,mem,
    before.deliver valid counts result.effect⟩

end Discv5.OnWhoareyou.RISCV64
