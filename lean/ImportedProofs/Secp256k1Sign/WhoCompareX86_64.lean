import ImportedProofs.Secp256k1Sign.WhoDescriptor
import ImportedProofs.Secp256k1Sign.WhoFlowX86_64
import ImportedProofs.Secp256k1Sign.WhoAttachX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 3200000
set_option maxRecDepth 40000

variable {s t u v : Cpu} {i : Input} {j : Nat} {l : LinkLayout}
    {pt : Vector UInt8 33} {k : SessionKeys} {sig : ByteArray}

def checkRecord (v : Cpu) := execute sequenceTest (execute attachArgs v)

theorem Sending.compare (h : Sending s i j v) (ip : v.rip = s.rip + 376)
    (valid : i.layout.Valid i.send) (ready : ReadyAttach i pt k sig (byteView v.mem))
    (canonicalExit : canonical (s.rip + 455) = true) :
    let t := checkRecord v
    Sending s i j t ∧ Comparing i pt k sig (byteView t.mem) ∧
    t.rip = s.rip + (if older i then 420 else 455) := by
  obtain ⟨pc,live,_,mem,sp,ctx,slot,state,_,header,chosen,a⟩ :=
    prepare_attach v h.live
  unfold checkRecord
  generalize execute attachArgs v = z at *
  have pos : z.rip = s.rip + 414 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have data : Comparing i pt k sig (byteView z.mem) := by
    apply ready.compare valid
    rw [mem,byteView_write64,byteView_write64,byteView_write64,show v.regs.get .r12 = _ from h.header]
  have remote : z.regs.rax = remoteSequence i := by
    apply a.trans
    rw [show v.regs.get .r15 = _ from h.work,byteView_read64]
    exact data.remote
  have seq : z.mem.readSize .q (z.regs.rbp + 104) = sequence i := by
    rw [show z.regs.rbp = _ from state.trans h.state,byteView_read64]
    exact data.localSeq
  obtain ⟨result,rest,active,regs,_⟩ := sequence_check z s.rip live pos canonicalExit
  rw [remote,seq] at result
  refine ⟨⟨?_,active,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [regs]; exact sp.trans h.stack
  · rw [regs]; exact slot.trans h.slot
  · rw [regs]; exact state.trans h.state
  · rw [regs]; exact ctx.trans h.work
  · rw [regs]; exact header.trans h.header
  · rw [regs]; exact chosen.trans h.chosen
  · rw [rest]; exact data
  · simpa only [older,decide_eq_true_eq] using result

end Discv5.OnWhoareyou.X86_64
