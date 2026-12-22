import ImportedProofs.Secp256k1Sign.WhoEncoderPublic
import ImportedProofs.Secp256k1Sign.WhoMessagePairARM64
import ImportedProofs.Secp256k1Sign.WhoMarkFrame
import ImportedProofs.Secp256k1Sign.WhoPlainARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}



open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SendMessage (Within offset_within)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
  {x y : State} {xs : List Observation}
attribute [local irreducible] IDSign.reference DeriveKeys.reference publicKey ephemeral invokeSite



variable {tr : List RequestMessage.ARM64.Access}

structure AtEncoder (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (v : State) : Prop where
  call : EncodeCall l s i j v
  data : PreparedPacket i j pt keys sig v.mem
  kept : Intact s i v

structure EncodeAccess (s : State) : Prop where
  access0 : s.mem.canWrite (s.readReg64 (.gpr 28) + 6776 + 16) 8 = true
  access1 : (s.mem.write64 (s.readReg64 (.gpr 28) + 6776 + 16) 0).canWrite (s.readReg64 (.gpr 28) + 6776 + 0) 8 = true
  access2 : ((s.mem.write64 (s.readReg64 (.gpr 28) + 6776 + 16) 0).write64 (s.readReg64 (.gpr 28) + 6776 + 0) 1304).canWrite (s.readReg64 (.gpr 28) + 6776 + 8) 8 = true

theorem AfterMessage.issue (h : AfterMessage l s i j pt keys sig u v tr)
    (input : i.Valid) (w : waiting i = some j)
    (g : EncodeAccess v) :
    AtEncoder l s i j pt keys sig (invokeSite l .encode v) := by
  obtain ⟨site,same⟩ := h.active.encode h.pc g.access0 g.access1 g.access2 l
  refine ⟨site,h.data.prepare h.kept.valid input w h.msg h.frame same,?_⟩
  obtain ⟨pc,live,mem,sp,work,slot,state,_,header,ch,a,b,c,d,e⟩ := prepare_encode v g.access0 g.access1 g.access2
  rw [h.active.work] at mem
  rw [output_stores i] at mem
  have pos : (runDecoded encodeArgs v).pc = s.pc + 488 := by rw [pc,h.pc,BitVec.add_assoc]; rfl
  have call : runDecoded (block l (.call .encode)) (runDecoded encodeArgs v) =
      ((runDecoded encodeArgs v).writeReg64 .lr ((runDecoded encodeArgs v).pc + 4)).setPC
        (target l s.pc .encode) :=
    call_effect l .encode s.pc _ pos
  rw [invokeSite,encode_decoded,call]
  generalize runDecoded encodeArgs v = z at *
  apply h.kept.local_write
  intro q off
  change z.mem.cells q = _
  rw [mem]
  exact output_frame (m := v.mem) h.kept.valid off

end Discv5.OnWhoareyou.ARM64
