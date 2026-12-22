import ImportedProofs.Secp256k1Sign.WhoGenerated
import ImportedProofs.Secp256k1Sign.WhoPointRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Init.RISCV64.KeyCall (CallIn Return fullStack outputArea)
open Discv5.SendMessage (Within)

set_option maxRecDepth 32000
set_option maxHeartbeats 2100000
attribute [local irreducible] keyContext publicKey ephemeral

variable {s : CPU} {i : Input} {j : Nat} {l : LinkLayout}

theorem PointCall.generated {policy} {c : CallIn (target l s.pc .publicKey) policy}
    {env out events} (h : PointCall l s i j c.cpu)
    (r : Return c env (keyContext i) out events)
    (valid : i.layout.Valid i.send) (stack : Within (fullStack c.cpu) i.layout.stack) :
    keyTest.step out.1 = {out.1 with pc := s.pc + (if (publicKey (ephemeral i)).isSome then 110 else 510)} ∧
    Active s i j out.1 ∧ Generated i c.cpu.mem out.1.mem (out.1.reg 10) := by
  have outcome := key_return s.pc h.back r
  have area : outputArea c.cpu = pointArea i := by rw [outputArea,h.output]; rfl
  have generated : Generated i c.cpu.mem out.1.mem (out.1.reg 10) := by
    apply Generated.of_call outcome.1 h.output
    intro p seen off
    exact Crypto.ARM64.Imported.read8_of_cell p (r.post.frame p (off_stack valid stack seen)
      (fun hit => off (area ▸ hit)))
  exact ⟨outcome.2,⟨r.post.sp.trans h.stack,(r.post.saved 2).trans h.slot,
    (r.post.saved 3).trans h.state,(r.post.saved 6).trans h.challenge,
    (r.post.saved 11).trans h.work⟩,generated⟩

end Discv5.OnWhoareyou.RISCV64
