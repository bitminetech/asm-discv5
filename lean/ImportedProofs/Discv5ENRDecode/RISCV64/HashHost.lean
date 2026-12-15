import ImportedProofs.Discv5ENRDecode.RISCV64.HashSite

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


namespace HashCall

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Discv5.Hash.RISCV64
  (NativeEntry HashSchedule HashNativeRun HashReturn wrapperStack wrapperFrame hashReference hashMessage
    wrappedAddress hashObservations digestArgsBlock restoreBlock prefixBlock)
open Discv5.IDVerify.RISCV64
  (hashLayout hashPeer hashCallView hashCallMemory hashSetupSteps peerWindow peerWindow_length)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Discv5.Copy.RISCV64 (Placement)
open AES128GHASH.RV64 (octets)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Rlp.Reference.Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {kind : Discv5.Hash.RISCV64.LinkedImage} {place : Placement}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}

open Discv5.Hash.RISCV64 (SameHashPublic KeccakAccess RawDigestLoans loanBefore loan_regs loan_memory
  OuterRaw keccakFootprintFor keccak_table_address message_valid saveLocations wrapperText)
open Crypto.Keccak256.RISCV64 (callMemory codeBytes instructions)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Authority)
open Discv5.IDVerify.RISCV64 (HashCopyLoader hashCallMemory_octet hashCallMemory_exec hashCallMemory_read
  hashCallMemory_write hashCallView_project hash_call_platform)
variable {authority : Authority}


open Discv5.Hash.RISCV64 (DigestReady physicalWritable stackExtent PlatformCopy)
open Crypto.ARM64.Imported (allPerm_true_iff)

structure Image (linked : LinkedImage) (s : CPU) : Prop where
  loaded : Discv5.Hash.RISCV64.WrapperLoaded (binding linked) (hashAddress linked) s.mem
  exec : s.mem.canExec (hashAddress linked) 104 = true
  fixed : ∀ j < 0x620, s.mem.canWrite (keccak (binding linked) + BitVec.ofNat 64 j) 1 ≠ true

structure Mapping (layout : TranslatedMemory) (ram : Addr → Prop) (place : Placement)
    (linked : LinkedImage) (start : RegisterMachine) (s : CPU) (which : Purpose) (n : Nat) : Prop where
  copy : let t := template linked s which n
    HashCopyLoader (hashLayout layout t) ram place (binding linked) start t
  observed : ∀ i : Fin 32, layout.observed (which.dst s + BitVec.ofNat 64 i.val)
  keccakMap : let t := template linked s which n
    let kind := binding linked
    ∃ authority, KeccakAccess (keccak kind) t (loanBefore kind .keccak t) authority ∧
      OuterRaw kind t (keccakFootprintFor (keccak kind) (loanBefore kind .keccak t)) ∧
      ∀ u child native, At linked s which n u → ∀ ready : DigestReady kind u child,
        VirtualState (hashLayout layout u) native child →
        SystemRegistersAgree start native → RAMFrame ram start native →
        ∀ actual : KeccakAccess (keccak kind) u child authority,
          PeerPlatform (hashLayout layout u) ram native (actual.caller ready.message).view

variable {which : Purpose} {n : Nat} {placement : CopyLayout}

theorem Image.hash (h : Image linked s) (layout : TranslatedMemory) (f : Frozen s u) :
    Discv5.Hash.RISCV64.WrapperLoaded (binding linked) (wrappedAddress (binding linked))
      (hashCallView layout u u).mem := by
  rw [← bound_hash]
  intro i hi
  have small : (Discv5.Hash.RISCV64.image (binding linked)).length ≤ 104 := by
    cases linked <;> decide +kernel
  have exec := (allPerm_true_iff _ (·.x) _ _).mp h.exec i (hi.trans_le small)
  exact (hashCallMemory_octet _ _ _ _).trans ((f.executable _ exec).trans (h.loaded _ hi))

theorem Image.table (h : Image linked s) (layout : TranslatedMemory) (f : Frozen s u) :
    KeccakBytes (binding linked) (template linked s which n) (hashCallView layout u u) :=
  fun j hj => (hashCallMemory_octet _ _ _ _).trans (read8_of_cell _ (f _ (h.fixed j hj)))

theorem Mapping.copy_ready (map : Mapping layout ram place linked start s which n)
    (host : ScanHost layout ram linked start s input size placement)
    (a : At linked s which n u) (f : Frozen s u) (here : Live layout ram start s m u) :
    PlatformCopy (hashLayout layout u) ram place (binding linked) (hashCallView layout u u) m := by
  have t := template_at linked s a.valid
  have same := t.same a
  have scope : hashLayout layout (template linked s which n) = hashLayout layout u := by
    unfold hashLayout physicalWritable stackExtent
    rw [same.stack, same.output, t.mode, a.mode]
  have original : HashCopyLoader (hashLayout layout u) ram place (binding linked) start
      (template linked s which n) := scope ▸ map.copy
  apply HashCopyLoader.admit _ here.system here.frame
  apply original.rebase (t := hashCallView layout u u) same.stack same.source same.count
  intro i
  rw [← bound_copy]
  have exec := (allPerm_true_iff _ (·.x) _ _).mp host.moveExec i.val i.isLt
  exact (hashCallMemory_octet _ _ _ _).trans (f.executable _ exec)

end HashCall

end Discv5.ENRDecode.RISCV64
