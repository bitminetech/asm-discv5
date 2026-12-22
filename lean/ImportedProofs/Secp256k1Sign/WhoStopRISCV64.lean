import ImportedProofs.Secp256k1Sign.WhoSampledRISCV64
import ImportedProofs.Secp256k1Sign.WhoStop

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

theorem Active.stop {r} (h : Active s i j.val v) (opened : Opened s t)
    (valid : i.layout.Valid i.send) (w : waiting i = some j.val)
    (bad : Rejected i j r) (used : Consumed i v.mem)
    (queue : PacketEncode.SameBytes i.mem v.mem i.layout.actions)
    (saved : ∀ b < 104, v.mem.read8 (t.reg 2 + BitVec.ofNat 64 b) =
      t.mem.read8 (t.reg 2 + BitVec.ofNat 64 b))
    (gp : v.reg 3 = s.reg 3) (tp : v.reg 4 = s.reg 4)
    (even : s.reg 1 &&& ~~~(1#64) = s.reg 1) :
    let z := RecordChange.RISCV64.exitState v
    route i = r ∧ Correct i code z.mem ∧ RecordChange.RISCV64.WrapperReturnABI s z ∧ z.mem = v.mem := by
  have top : v.reg 2 = t.reg 2 := h.stack.trans opened.stack.symm
  obtain ⟨abi,mem⟩ := restore opened saved top gp tp even
  obtain ⟨path,ref⟩ := bad.effects w
  refine ⟨path,?_,abi,mem⟩
  dsimp only
  rw [mem]
  exact used.correct valid w queue ref

end Discv5.OnWhoareyou.RISCV64
