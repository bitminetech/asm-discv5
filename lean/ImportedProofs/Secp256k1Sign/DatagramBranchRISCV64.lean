import ImportedProofs.Secp256k1Sign.DatagramDecision
import ImportedProofs.Secp256k1Sign.DatagramSelectRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

attribute [local irreducible] routed Arm64.Memory.read64

def decideRoute (s : CPU) :=
  let t := statusTest.step s
  if s.reg 10#5 = 0#64 then routed t else t

theorem branch_effect {b : Buffers} {i : Input} (l : LinkLayout) (base : Word) (s : CPU)
    (pc : s.pc = base+130) (ctx : s.reg 26 = b.scratch)
    (code : s.reg 10#5 = status i)
    (header : Flag (decodeSite l base b (s.reg 2)) i s.mem) :
    let t := decideRoute s
    t.pc = base + BitVec.ofNat 64 (offset (nextBlock i)) ∧
    t.mem = afterStatus i s.mem b.scratch ∧ t.reg 2 = s.reg 2 ∧
    t.reg 26 = b.scratch ∧ (∀ d, reference i = some d → t.reg 10#5 = b.scratch) := by
  have checked := status_check s base pc
  dsimp only [decideRoute]
  cases result : reference i with
  | none =>
    have bad : s.reg 10#5 ≠ 0#64 := code ▸ (drop_status i).mpr result
    rw [if_neg bad,checked,if_neg bad,nextBlock,afterStatus,result]
    exact ⟨rfl,rfl,rfl,ctx,fun _ h => by cases h⟩
  | some d =>
    have good : s.reg 10#5 = 0#64 := code.trans (success_status result)
    rw [if_pos good] at checked
    have atReset : (statusTest.step s).pc = base+132 := by rw [checked]
    obtain ⟨ip,mem,sp,root,arg⟩ := route_effect _ base atReset
    have pick := block_success result (show Flag (b.decoder _ _ _) i s.mem from header)
    rw [checked] at ip mem sp root arg
    change (routed ({s with pc := base+132})).pc =
      base + BitVec.ofNat 64 (site (fromFlag (s.mem.read64 (s.reg 26+168))).edge) at ip
    rw [ctx] at ip
    rw [if_pos good,checked,pick,afterStatus,result]
    exact ⟨ip,by rw [← ctx]; exact mem,sp,root.trans ctx,fun _ _ => arg.trans ctx⟩

end Discv5.OnDatagram.RISCV64
