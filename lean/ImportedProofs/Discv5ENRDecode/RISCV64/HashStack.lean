import ImportedProofs.Discv5ENRDecode.RISCV64.HashKeccak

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


open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Discv5.Hash.RISCV64 (PrefixGeometry stackExtent physicalWritable KeepWrite)

theorem frame_inside (_b : Buffers s input size) (sp : u.reg 2 = frameBase s) :
    wrapperStack u = regionSlice (childSpace s) 1488 448 ∧
      innerStack u = regionSlice (childSpace s) 1056 432 := by
  change u.reg 2#5 = frameBase s at sp
  simp [wrapperStack, innerStack, wrapperFrame, sp, childSpace, stackBuffer, regionSlice,
    Crypto.HMACSHA256.stackRegion, frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem capacity_ok (b : Buffers s input size) (sp : u.reg 2 = frameBase s) :
    880 ≤ (u.reg 2).toNat := by
  have n := b.available
  rw [sp, frameBase, BitVec.toNat_sub_of_le (show (128#64).toNat ≤ (s.reg 2).toNat from Nat.le_trans (by decide) n)]
  change 880 ≤ (s.reg 2).toNat - 128
  omega

theorem wrapper_inside (b : Buffers s input size) (sp : u.reg 2 = frameBase s) :
    ∀ a, (wrapperStack u).Contains a → (childSpace s).Contains a := by
  rw [(frame_inside b sp).1]
  exact regionSlice_inside _ 1488 448 b.child_valid (by change _ ≤ 1936; decide)

theorem inner_inside (b : Buffers s input size) (sp : u.reg 2 = frameBase s) :
    ∀ a, (innerStack u).Contains a → (childSpace s).Contains a := by
  rw [(frame_inside b sp).2]
  exact regionSlice_inside _ 1056 432 b.child_valid (by change _ ≤ 1936; decide)

theorem geometry (layout : TranslatedMemory) (b : Buffers s input size)
    (sp : u.reg 2 = frameBase s) (mode : u.reg 13 = 1#64) (perm : SamePermission s u) :
    Discv5.Hash.RISCV64.PrefixGeometry (hashCallView layout u u) := by
  have fit := capacity_ok b sp
  have valid : (wrapperStack u).Valid := by
    rw [(frame_inside b sp).1]
    exact regionSlice_valid _ _ _ b.child_valid (by change _ ≤ 1936; decide)
  have grant := caller_region_write _ _ valid
    (fun p hit => b.stack.writes _ (b.children _ (wrapper_inside b sp p hit))) 0 448
    (by change 0 + 448 ≤ 448; decide)
  rw [BitVec.add_zero] at grant
  refine ⟨show 448 ≤ (u.reg 2).toNat from by omega, show (u.reg 2).toNat % 16 = 0 from
    by rw [sp]; exact b.frame_aligned, ?_⟩
  change (hashCallMemory layout u u.mem).canWrite (wrapperFrame u) 448 = true
  apply hashCallMemory_write.mpr
  refine ⟨KeepWrite perm _ _ grant, ?_⟩
  intro i hi
  have extent : stackExtent u = 880 := by rw [stackExtent, mode, if_neg (by decide)]
  left
  rw [extent]
  refine ⟨432 + i, by omega, ?_⟩
  simp [wrapperFrame, BitVec.ofNat_add, BitVec.sub_eq_add_neg, ← BitVec.add_assoc]
  rw [BitVec.add_assoc _ _ (432#64)]; rfl

theorem slots (layout : TranslatedMemory) (b : Buffers s input size)
    (sp : u.reg 2 = frameBase s) (reads : KeepsReads s u) :
    ∀ item ∈ Discv5.Hash.RISCV64.saveLocations, (hashCallView layout u u).mem.canRead
      (wrapperFrame (hashCallView layout u u) + BitVec.ofNat 64 item.2) 8 = true := by
  intro item present
  change (hashCallMemory layout u u.mem).canRead (wrapperFrame u + BitVec.ofNat 64 item.2) 8 = true
  rw [hashCallMemory_read]
  have valid : (wrapperStack u).Valid := by
    rw [(frame_inside b sp).1]
    exact regionSlice_valid _ _ _ b.child_valid (by change _ ≤ 1936; decide)
  have all : ∀ x ∈ Discv5.Hash.RISCV64.saveLocations, x.2 + 8 ≤ 448 := by decide +kernel
  exact caller_region_read _ _ valid
    (fun p hit => reads _ (b.stack.reads _ (b.children _ (wrapper_inside b sp p hit)))) item.2 8 (all _ present)

end HashCall

end Discv5.ENRDecode.RISCV64
