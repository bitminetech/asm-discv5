import ImportedProofs.Secp256k1Sign.WhoPayload
import ImportedProofs.Secp256k1Sign.WhoBodyARM64
import ImportedProofs.Secp256k1Sign.WhoEncodeARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.SendMessage.ARM64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}


structure EncodeCall (l : LinkLayout) (s : State) (i : Input) (j : Nat) (u : State) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .encode
  back : u.readReg64 .lr = s.pc + 492
  head : u.readReg64 .x0 = (encoder i j).head
  dest : u.readReg64 .x1 = (encoder i j).dest
  key : u.readReg64 .x2 = (encoder i j).key
  msg : u.readReg64 .x3 = (encoder i j).message.base
  packet : u.readReg64 .x4 = (encoder i j).packet.base

theorem Sending.encode (h : Sending s i j v) (ip : v.pc = s.pc + 432)
    (access0 : v.mem.canWrite (v.readReg64 (.gpr 28) + 6776 + 16) 8 = true)
    (access1 : (v.mem.write64 (v.readReg64 (.gpr 28) + 6776 + 16) 0).canWrite (v.readReg64 (.gpr 28) + 6776 + 0) 8 = true)
    (access2 : ((v.mem.write64 (v.readReg64 (.gpr 28) + 6776 + 16) 0).write64 (v.readReg64 (.gpr 28) + 6776 + 0) 1304).canWrite (v.readReg64 (.gpr 28) + 6776 + 8) 8 = true)
    (l : LinkLayout) :
    EncodeCall l s i j (invokeSite l .encode v) ∧
    ∀ p, held i p → (invokeSite l .encode v).mem.read8 p = (initialise v.mem i.layout.output.base 1304).read8 p := by
  obtain ⟨pc,live,mem,sp,work,slot,state,_,header,ch,a,b,c,d,e⟩ := prepare_encode v access0 access1 access2
  rw [h.chosen,selected_key i j] at c
  rw [h.work] at mem d e
  rw [output_stores i] at mem
  have pos : (runDecoded encodeArgs v).pc = s.pc + 488 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : runDecoded (block l (.call .encode)) (runDecoded encodeArgs v) =
      ((runDecoded encodeArgs v).writeReg64 .lr ((runDecoded encodeArgs v).pc + 4)).setPC
        (target l s.pc .encode) :=
    call_effect l .encode s.pc _ pos
  rw [invokeSite,encode_decoded,call]
  generalize runDecoded encodeArgs v = z at *
  refine ⟨⟨⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,
    work.trans h.work,header.trans h.header,ch.trans h.chosen⟩,
    rfl,?_,a.trans h.header,b.trans h.slot,c,d,e⟩,?_⟩
  · change z.pc + 4 = s.pc + 492
    rw [pos,BitVec.add_assoc]; rfl
  · intro p _
    exact congrArg (fun m : Memory => m.read8 p) mem

end Discv5.OnWhoareyou.ARM64
