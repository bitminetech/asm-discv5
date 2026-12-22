import ImportedProofs.Secp256k1Sign.WhoDescriptor
import ImportedProofs.Secp256k1Sign.WhoFlowARM64
import ImportedProofs.Secp256k1Sign.WhoAttachARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 3200000
set_option maxRecDepth 40000

variable {s t u v : State} {i : Input} {j : Nat} {l : LinkLayout}
    {pt : Vector UInt8 33} {k : SessionKeys} {sig : ByteArray}

def checkRecord (v : State) := runDecoded sequenceTest (runDecoded attachArgs v)

theorem Sending.compare (h : Sending s i j v) (ip : v.pc = s.pc + 360)
    (valid : i.layout.Valid i.send) (ready : ReadyAttach i pt k sig v.mem)
    (access0 : v.mem.canWrite (v.readReg64 .x21 + 216) 8 = true)
    (access1 : (v.mem.write64 (v.readReg64 .x21 + 216) 0).canWrite (v.readReg64 .x21 + 200) 8 = true)
    (access2 : ((v.mem.write64 (v.readReg64 .x21 + 216) 0).write64 (v.readReg64 .x21 + 200) 324).canWrite (v.readReg64 .x21 + 208) 8 = true)
    (access3 : (((v.mem.write64 (v.readReg64 .x21 + 216) 0).write64 (v.readReg64 .x21 + 200) 324).write64 (v.readReg64 .x21 + 208) 24).canRead (v.readReg64 (.gpr 28) + 224) 8 = true)
    (access4 : (((v.mem.write64 (v.readReg64 .x21 + 216) 0).write64 (v.readReg64 .x21 + 200) 324).write64 (v.readReg64 .x21 + 208) 24).canRead (v.readReg64 .x20 + 104) 8 = true) :
    let t := checkRecord v
    Sending s i j t ∧ Comparing i pt k sig t.mem ∧
    t.pc = s.pc + (if older i then 400 else 420) := by
  obtain ⟨pc,live,mem,sp,ctx,slot,state,_,header,chosen,a,b⟩ :=
    prepare_attach v access0 access1 access2 access3 access4
  unfold checkRecord
  generalize runDecoded attachArgs v = z at *
  have pos : z.pc = s.pc + 392 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have data : Comparing i pt k sig z.mem := by
    apply ready.compare valid
    rw [h.header] at mem
    exact mem
  rw [h.work,data.remote] at a
  rw [h.state,data.localSeq] at b
  obtain ⟨result,regs,stack,rest,active⟩ := sequence_check z s.pc pos
  rw [a,b] at result
  have keep (r : BitVec 5) : (runDecoded sequenceTest z).readReg64 (.gpr r) = z.readReg64 (.gpr r) :=
    by simp only [State.readReg64,regs]
  refine ⟨⟨stack.trans (sp.trans h.stack),active.trans (live.trans h.live),
    (keep 19).trans (slot.trans h.slot),(keep 20).trans (state.trans h.state),
    (keep 28).trans (ctx.trans h.work),(keep 21).trans (header.trans h.header),
    (keep 22).trans (chosen.trans h.chosen)⟩,?_,?_⟩
  · rw [rest]; exact data
  · simpa only [older,decide_eq_true_eq] using result

end Discv5.OnWhoareyou.ARM64
