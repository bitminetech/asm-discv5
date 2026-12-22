import ImportedProofs.Secp256k1Sign.WhoSequenceTraceARM64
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


structure AtMessage (s : State) (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (v : State) : Prop where
  kept : Intact s i v
  active : Sending s i j v
  pc : v.pc = s.pc + 420
  data : ForMessage i pt keys sig v.mem

theorem RecordChoice.skip (h : RecordChoice s i j pt keys sig v) (no : older i = false) :
    AtMessage s i j pt keys sig v := by
  obtain ⟨active,ip,data⟩ := h.active.skip_record h.data h.pc no
  exact ⟨h.kept,active,ip,data⟩

theorem RecordChoice.older_pc (h : RecordChoice s i j pt keys sig v) (yes : older i = true) :
    v.pc = s.pc + 400 := by rw [h.pc,yes,if_pos rfl]


theorem RecordChoice.mark (h : RecordChoice s i j pt keys sig v) (yes : older i = true)
    (read : v.mem.canRead (v.readReg64 .x20 + 184) 8 = true)
    (write : v.mem.canWrite (v.readReg64 .x21 + 216) 8 = true) (l : LinkLayout) :
    Intact s i (invokeSite l .copyRecord v) := by
  obtain ⟨pc,live,mem,sp,work,slot,state,_,header,ch,a,b,c⟩ := prepare_copy_record v read write
  have pos : (runDecoded copyRecordArgs v).pc = s.pc + 416 := by rw [pc,h.older_pc yes,BitVec.add_assoc]; rfl
  have call : runDecoded (block l (.call .copyRecord)) (runDecoded copyRecordArgs v) =
      ((runDecoded copyRecordArgs v).writeReg64 .lr ((runDecoded copyRecordArgs v).pc + 4)).setPC
        (target l s.pc .copyRecord) :=
    call_effect l .copyRecord s.pc _ pos
  rw [invokeSite,copy_record_decoded,call]
  generalize runDecoded copyRecordArgs v = z at *
  apply h.kept.local_write
  intro q off
  change z.mem.cells q = _
  rw [mem,h.active.header,h.active.state]
  exact marked_frame (m := v.mem) h.kept.valid off

theorem Intact.record (h : Intact s i u) (site : RecordCopy l s i j u) (input : i.Valid)
    (entry : Entry u) (run : Completed u v xs) : Intact s i v := by
  apply h.local_write
  intro q off
  apply (_root_.ARM64.discv5_copy.equal.memorySafety u v xs entry run).2.1
  rintro ⟨n,hn,eq⟩
  rw [site.len] at hn
  rw [site.dst] at eq
  exact record_away h.valid input off n hn eq

end Discv5.OnWhoareyou.ARM64
