import ImportedProofs.Secp256k1Sign.WhoDescriptor
import ImportedProofs.Secp256k1Sign.WhoFlowRISCV64
import ImportedProofs.Secp256k1Sign.WhoAttachRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 3200000
set_option maxRecDepth 40000

variable {s t u v : CPU} {i : Input} {j : Nat} {l : LinkLayout}
    {pt : Vector UInt8 33} {k : SessionKeys} {sig : ByteArray}

def checkRecord (v : CPU) := sequenceTest.step (attachArgs.foldl (fun q i => i.step q) v)

theorem Sending.compare (h : Sending s i j v) (ip : v.pc = s.pc + 336)
    (valid : i.layout.Valid i.send) (ready : ReadyAttach i pt k sig v.mem)
 :
    let t := checkRecord v
    Sending s i j t ∧ Comparing i pt k sig t.mem ∧
    t.pc = s.pc + (if older i then 370 else 390) := by
  obtain ⟨pc,mem,sp,ctx,slot,state,_,header,chosen,a,b⟩ :=
    prepare_attach v
  unfold checkRecord
  generalize attachArgs.foldl (fun q i => i.step q) v = z at *
  have pos : z.pc = s.pc + 366 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have data : Comparing i pt k sig z.mem := by
    apply ready.compare valid
    rw [h.header] at mem
    exact mem
  rw [h.work,data.remote] at a
  rw [h.state,data.localSeq] at b
  dsimp only
  rw [sequence_check z s.pc pos,a,b]
  refine ⟨⟨sp.trans h.stack,slot.trans h.slot,state.trans h.state,ctx.trans h.work,
    header.trans h.header,chosen.trans h.chosen⟩,data,?_⟩
  simp only [older,decide_eq_true_eq]

end Discv5.OnWhoareyou.RISCV64
