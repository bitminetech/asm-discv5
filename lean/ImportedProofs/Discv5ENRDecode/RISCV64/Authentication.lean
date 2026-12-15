import ImportedProofs.Discv5ENRDecode.RISCV64.VerdictPath

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell entry_read64_cells caller_region_read)
open Rlp.Reference (Record recordAt)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}
  {peers : List (Option (PeerWrite layout ram))} {groups : List (List Access)}

open AES128GHASH.RV64 (octets)
open EthLib.Networking.Enr (Enr)
open Portable (wireRowBytes acceptedPrefix)
open Discv5.Copy.RISCV64 (codeRegion)
open Crypto.ARM64.Imported (allPerm_true_iff)
variable {j n slotIndex site : Nat} {src dst : Addr} {before out : RegisterMachine}
  {placement : CopyLayout} {record : Enr} {key : ByteArray}

open EthLib.Serialization.Rlp (encode)
open Discv5.Imported.Secp256k1Verify.RISCV64 (nativeInput NativeResult)
variable {a w : CPU} {initial : Memory} {data : ByteArray} {d : Decision}

structure AuthPublication (s a v : CPU) (record : Enr) (checked : CheckedRecord) : Prop where
  node : octets v.mem (s.reg 12) 32 = checked.nodeId.toList
  tail : Held s (counted s a.mem record) v.mem 32 3176

structure AuthOutcome (linked : LinkedImage) (s a v : CPU) (input : ByteList) (size : Nat)
    (rows : Array Record) (record : Enr) (key : ByteArray) : Prop where
  state : ScanState linked s input rows v
  branch :
    (v.pc = linkedAddress linked + 1004#64 ∧ reference size input.bytes = .invalidRecord) ∨
    (v.pc = linkedAddress linked + 1006#64 ∧ v.reg 10#5 = 0#64 ∧
      ∃ bytes, reference size input.bytes = .checked (checkedRecord record key bytes) ∧
        AuthPublication s a v record (checkedRecord record key bytes))

theorem Digested.finish (h : Digested linked s t u input rows record)
    (id : HashCall.Identified linked s a t input rows record key)
    (result : ScanResult s a input rows initial record key)
    (b : Buffers s input size) (enough : 10240 ≤ size) (entry : Resident linked s)
    (inputEq : nativeInput (verifyEntry linked u) = verifyInput key data record)
    (encoded : encode record.content = .ok data)
    (path : Verifier.Path (verifyEntry linked u) groups w)
    (res : NativeResult (verifyEntry linked u) w) (perm : SamePermission s w) :
    ∃ d : Decision, ∃ v, Follows linked w (d.plan linked s) v ∧
      (d = .error ↔ w.reg 10#5 ≠ 0#64) ∧
      (d = .accepted ↔ validSignature key data record = true) ∧
      AuthOutcome linked s a v input size rows record key := by
  obtain ⟨_, state, mem, args⟩ := h.enter
  have restored := path.restore args b enough state entry perm res
  have pc : w.pc = linkedAddress linked + 990#64 := by
    rw [res.pc, args.link, resumePC, callPC, BitVec.add_assoc]; rfl
  obtain ⟨choice, final, localRun, last, same, endPC, yes, err⟩ := restored.verdict b enough pc
  have accepts := yes.trans (args.verdict res inputEq).symm
  obtain ⟨bytes, point, digest⟩ := id.result
  have refEq := result.required.authenticate enough point encoded
  refine ⟨choice, final, localRun, err, accepts, last, ?_⟩
  by_cases ok : choice = .accepted
  · subst choice
    rw [if_pos (accepts.mp rfl)] at refEq
    change final.pc = _ ∧ final.reg 10#5 = 0#64 at endPC
    refine .inr ⟨endPC.1, endPC.2, bytes, refEq, ?_, ?_⟩
    · rw [same, path.id args b enough, mem, h.id]
      exact digest
    · have through : AuthFrame s u (verifyEntry linked u) := by intro x _ _ _; rw [mem]
      have fields := (((id.frame.trans h.frame).trans through).trans (path.auth args b enough)).fields b enough
      rw [same, ← id.count]; exact fields
  · rw [if_neg (mt accepts.mpr ok)] at refEq
    exact .inl ⟨by cases choice <;> first | exact endPC | contradiction, refEq⟩

end Discv5.ENRDecode.RISCV64
