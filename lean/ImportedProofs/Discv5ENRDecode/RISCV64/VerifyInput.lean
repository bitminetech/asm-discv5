import ImportedProofs.Discv5ENRDecode.RISCV64.VerifyEntry
import ImportedProofs.Discv5ENRDecode.VerifyReference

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

open Discv5.IDVerify.Supplier (RawInput rawInput rawResult raw_memory raw_same)
open Discv5.IDVerify.Supplier.RISCV64 (NativeResult SamePublic value)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Serialization.Rlp (encode)
variable {data : ByteArray}

def nativeInput (s : CPU) := rawInput s.mem (s.reg 10) (s.reg 11) (s.reg 12)

def verifyInput (key data : ByteArray) (record : Enr) : RawInput :=
  (key.data.toList, (keccak256 data).toList, record.signature.data.toList)

theorem native_value (s : CPU) : value s = rawResult (nativeInput s) := by
  rw [value,Crypto.Secp256k1.Verify.RISCV64.expected]
  exact raw_memory _ _ _ _

theorem Digested.input_bytes {a : CPU} {initial : Memory}
    (h : Digested linked s t u input rows record)
    (id : HashCall.Identified linked s a t input rows record key)
    (result : ScanResult s a input rows initial record key)
    (b : Buffers s input size) (enough : 10240 ≤ size) :
    ∃ data, encode record.content = .ok data ∧
      nativeInput (verifyEntry linked u) = verifyInput key data record := by
  obtain ⟨_, _, mem, args⟩ := h.enter
  obtain ⟨data, encoded, digest⟩ := h.digest
  have held := ((id.frame.trans h.frame).fields b enough).sub (k := 32) (width := 33)
    (by decide) (by decide)
  have before := b.hold_word (j := 32) (len := 33) (k := 128) (by decide) (by decide) (by decide)
    a.mem (BitVec.ofNat 64 record.pairs.length)
  have keyBytes : octets u.mem (fieldPtr s 32) 33 = key.data.toList := by
    apply held.bytes.trans
    rw [id.count]
    exact before.bytes.trans result.key
  refine ⟨data, encoded, ?_⟩
  rw [nativeInput, rawInput, args.key, args.digest, args.sig, mem, keyBytes,
    digest, h.signature]; rfl

theorem Verifier.Arguments.public (a : Verifier.Arguments linked s u) (b : Verifier.Arguments linked s v)
    (same : nativeInput u = nativeInput v) : SamePublic u v := by
  obtain ⟨k,d,x,y⟩ := raw_same same
  exact ⟨a.pc.trans b.pc.symm, a.sp.trans b.sp.symm, a.key.trans b.key.symm,
    a.result.trans b.result.symm, a.link.trans b.link.symm, k,d,x,y,
    a.digest.trans b.digest.symm, a.sig.trans b.sig.symm⟩

attribute [local irreducible] value nativeInput Discv5.Imported.Secp256k1Verify.reference

def validSignature (key data : ByteArray) (record : Enr) :=
  verifySignature key.data.toList (keccak256 data).toList record.signature.data.toList

theorem Verifier.Arguments.verdict (a : Verifier.Arguments linked s u) (res : NativeResult u v)
    (args : nativeInput u = verifyInput key data record) :
    validSignature key data record = true ↔
      v.reg 10#5 = 0#64 ∧ v.mem.read64 (scratchPtr s 472) ≠ 0#64 := by
  have result := res.result
  rw [native_value, args] at result
  change _ ↔ v.reg 10 = 0#64 ∧ _
  rw [res.status, native_value, args]
  change decide (rawResult (verifyInput key data record) = .checked true) = true ↔ _
  cases answer : rawResult (verifyInput key data record) with
  | invalidKey => simp [Discv5.Imported.Secp256k1Verify.Result.status]
  | checked valid =>
    rw [answer] at result
    change v.mem.read64 (u.reg 13) = (if valid then 1#64 else 0#64) at result
    rw [a.result] at result
    rw [result]
    cases valid <;> decide

end Discv5.ENRDecode.RISCV64
