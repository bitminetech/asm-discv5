import ImportedProofs.Secp256k1Sign.WhoSequenceTraceX86_64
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


structure AtMessage (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (v : Cpu) : Prop where
  kept : Intact s i v
  active : Sending s i j v
  pc : v.rip = s.rip + 455
  data : ForMessage i pt keys sig (byteView v.mem)

theorem RecordChoice.skip (h : RecordChoice s i j pt keys sig v) (no : older i = false) :
    AtMessage s i j pt keys sig v := by
  obtain ⟨active,ip,data⟩ := h.active.skip_record h.data h.pc no
  exact ⟨h.kept,active,ip,data⟩

theorem RecordChoice.older_pc (h : RecordChoice s i j pt keys sig v) (yes : older i = true) :
    v.rip = s.rip + 420 := by rw [h.pc,yes,if_pos rfl]

open Crypto.X86_64 (byteView_write64 byteView_read64)

theorem RecordChoice.mark (h : RecordChoice s i j pt keys sig v) (yes : older i = true)
    (ok : canonical (target l s.rip .copyRecord) = true) :
    Intact s i (invokeSite l .copyRecord v) := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,_,header,ch,a,b,c⟩ := prepare_copy_record v h.active.live
  have pos : (execute copyRecordArgs v).rip = s.rip + 450 := by rw [pc,h.older_pc yes,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .copyRecord)) (execute copyRecordArgs v) =
      enter l .copyRecord s.rip (execute copyRecordArgs v) :=
    call_effect l .copyRecord s.rip _ live pos ok
  rw [invokeSite,copy_record_decoded,call]
  generalize execute copyRecordArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.active.stack,BitVec.sub_sub]; rfl
  have written : Intact s i z := by
    apply h.kept.local_write
    intro q off
    rw [mem,show v.regs.get .r12 = _ from h.active.header,show v.regs.get .rbp = _ from h.active.state,
      byteView_write64,byteView_read64]
    exact Crypto.ARM64.Imported.read8_of_cell q (marked_frame (m := byteView v.mem) h.kept.valid off)
  apply written.push (back := s.rip + BitVec.ofNat 64 (site .copyRecord + 5))
  simp only [enter,st]

theorem Intact.record (h : Intact s i u) (site : RecordCopy l s i j u) (input : i.Valid)
    (entry : Entry g u) (run : Completed u v xs) : Intact s i v := by
  apply h.local_write
  intro q off
  have moved := (site.leave entry run).2.2
  exact moved.frame q (record_away h.valid input off)

end Discv5.OnWhoareyou.X86_64
