import ImportedProofs.Discv5ENRDecode.RISCV64.Verdict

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

open EthLib.Cryptography.Hash.Keccak (keccak256)
variable {wire data : ByteArray} {capacity : Nat} {bytes : List UInt8}
open EthLib.Networking.Enr (readAddress readPort KEY_IP KEY_UDP KEY_IP6 KEY_UDP6)
open EthLib.Serialization.Rlp (encode)

def checkedRecord (record : Enr) (key : ByteArray) (bytes : List UInt8) : CheckedRecord :=
  ⟨record, key, keccak256 ⟨bytes.toArray⟩, optionalField (readAddress record KEY_IP 4),
    optionalField (readPort record KEY_UDP), optionalField (readAddress record KEY_IP6 16),
    optionalField (readPort record KEY_UDP6)⟩

theorem RequiredRecord.authenticate (required : RequiredRecord wire rows record key)
    (enough : 10240 ≤ capacity) (point : decompressKey key.data.toList = some bytes)
    (encoding : encode record.content = .ok data) :
    reference capacity wire =
      if validSignature key data record then .checked (checkedRecord record key bytes) else .invalidRecord := by
  have small : ¬record.pairs.length > 128 := Nat.not_lt.mpr required.count
  unfold reference referenceUsing
  rw [if_neg (Nat.not_lt.mpr enough), required.decoded]
  change (match checkV4 record with
    | none => Outcome.invalidRecord | some r => Outcome.checked r) = _
  simp only [checkV4, checkV4Using, required.size, small, required.identity, required.publicKey,
    required.length, ne_eq, not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true,
    if_false, bind, Option.bind, point, encoding, Except.toOption]
  unfold validSignature
  rw [show (keccak256 data).toArray.toList = (keccak256 data).toList from rfl]
  cases verifySignature key.data.toList (keccak256 data).toList record.signature.data.toList <;> rfl


inductive Decision where
  | error
  | rejected
  | accepted
  deriving DecidableEq

def Decision.plan (linked : LinkedImage) (s : CPU) : Decision → Plan
  | .error => plan990 linked
  | .rejected => plan990 linked +++ plan992 linked s
  | .accepted => (plan990 linked +++ plan992 linked s) +++ plan1000 linked

def Decision.atExit (linked : LinkedImage) (v : CPU) : Decision → Prop
  | .error | .rejected => v.pc = linkedAddress linked + 1004#64
  | .accepted => v.pc = linkedAddress linked + 1006#64 ∧ v.reg 10#5 = 0#64

theorem ScanState.verdict (st : ScanState linked s input rows u) (b : Buffers s input size)
    (enough : 10240 ≤ size) (pc : u.pc = linkedAddress linked + 990#64) :
    ∃ d : Decision, ∃ v, Follows linked u (d.plan linked s) v ∧ ScanState linked s input rows v ∧
      v.mem = u.mem ∧ d.atExit linked v ∧
      (d = .accepted ↔ u.reg 10#5 = 0#64 ∧ u.mem.read64 (scratchPtr s 472) ≠ 0#64) ∧
      (d = .error ↔ u.reg 10#5 ≠ 0#64) := by
  obtain ⟨first, step, mem, next⟩ := st.test_status pc
  by_cases ok : u.reg 10#5 = 0#64
  · rw [if_pos ok] at next
    obtain ⟨test, mid, same, jump⟩ := step.test_bit b enough next
    rw [mem] at jump
    by_cases bad : u.mem.read64 (scratchPtr s 472) = 0#64
    · rw [if_pos bad] at jump
      exact ⟨.rejected, _, first.thenPath test, mid, same.trans mem, jump, by simp [bad], by simp [ok]⟩
    · rw [if_neg bad] at jump
      obtain ⟨last, final, kept, accept, status⟩ := mid.accept jump
      exact ⟨.accepted, _, (first.thenPath test).thenPath last, final, kept.trans (same.trans mem),
        ⟨accept, status⟩, by simp [ok, bad], by simp [ok]⟩
  · rw [if_neg ok] at next
    exact ⟨.error, _, first, step, mem, next, by simp [ok], by simp [ok]⟩

end Discv5.ENRDecode.RISCV64
