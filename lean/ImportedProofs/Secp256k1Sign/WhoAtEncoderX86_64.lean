import ImportedProofs.Secp256k1Sign.WhoEncoderPublic
import ImportedProofs.Secp256k1Sign.WhoMessagePairX86_64
import ImportedProofs.Secp256k1Sign.WhoMarkFrame
import ImportedProofs.Secp256k1Sign.WhoPlainX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}



open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SendMessage (Within offset_within)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (savedBase)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
  {x y : Cpu} {xs : List Observation} {g f : Grants}
attribute [local irreducible] IDSign.reference DeriveKeys.reference publicKey ephemeral invokeSite



variable {tr : List RequestMessage.X86_64.Access}

structure AtEncoder (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (v : Cpu) : Prop where
  call : EncodeCall l s i j v
  data : PreparedPacket i j pt keys sig (byteView v.mem)
  kept : Intact s i v

open Crypto.X86_64 (byteView_write64)

theorem AfterMessage.issue (h : AfterMessage l s i j pt keys sig u v tr)
    (input : i.Valid) (w : waiting i = some j)
    (ok : canonical (target l s.rip .encode) = true) (apart : PushClear s i) :
    AtEncoder l s i j pt keys sig (invokeSite l .encode v) := by
  obtain ⟨site,same⟩ := h.active.encode h.pc ok apart
  refine ⟨site,h.data.prepare h.kept.valid input w h.msg h.frame same,?_⟩
  obtain ⟨pc,live,_,mem,sp,work,slot,state,_,header,ch,a,b,c,d,e⟩ := prepare_encode v h.active.live
  rw [show v.regs.get .r15 = _ from h.active.work] at mem
  have pos : (execute encodeArgs v).rip = s.rip + 520 := by rw [pc,h.pc,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .encode)) (execute encodeArgs v) =
      enter l .encode s.rip (execute encodeArgs v) :=
    call_effect l .encode s.rip _ live pos ok
  rw [invokeSite,encode_decoded,call]
  generalize execute encodeArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.active.stack,BitVec.sub_sub]; rfl
  have written : Intact s i z := by
    apply h.kept.local_write
    intro q off
    rw [mem,byteView_write64,byteView_write64,byteView_write64,output_stores]
    exact Crypto.ARM64.Imported.read8_of_cell q (output_frame (m := byteView v.mem) h.kept.valid off)
  apply written.push (back := s.rip + BitVec.ofNat 64 (Discv5.OnWhoareyou.X86_64.site .encode + 5))
  simp only [enter,st]

end Discv5.OnWhoareyou.X86_64
