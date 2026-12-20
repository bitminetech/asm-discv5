import ImportedProofs.Secp256k1Sign.RecordKeccakRegionsRISCV64
import Proofs.Discv5IDVerifyRISCV64HashCopyLoader

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region Authority)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint)
open Crypto.Keccak256.RISCV64 (callMemory frameBase)
open Discv5.Hash.RISCV64 (LinkedImage wrapperStack wrapperFrame wrappedAddress wrapperText
  destination loanBefore loan_regs hashMessage message_valid keccakFootprintFor OuterRaw KeccakAccess)
open Discv5.IDSign.RISCV64 (hashImage)
open Discv5.IDVerify.RISCV64 (hashLayout hashCallView hashCallMemory_octet)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform VirtualState)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxHeartbeats 3800000
set_option maxRecDepth 46000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m : RegisterMachine} {x : Input} {a : Authority}

open Crypto.Keccak256.RISCV64 (codeBytes loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)
open Discv5.Hash.RISCV64 (resumePC)

structure KeccakAssets (l : LinkLayout) (work : Addr) (s : CPU) (a : Authority)
    : Prop extends KeccakRegions l work a where
  exec : ∀ j < codeBytes, a.executable (destination (hashImage l) .keccak + BitVec.ofNat 64 j)
  aligned : (destination (hashImage l) .keccak).toNat % 8 = 0
  codeLoaded : loaded (destination (hashImage l) .keccak) s
  constants : ∀ j : Fin ROUNDS, s.mem.read64
    (Crypto.Keccak256.wordAddress (destination (hashImage l) .keccak + 0x560#64) j.val) = RC[j].toBitVec

theorem DigestPosition.project (pos : DigestPosition l work x s) (layout : TranslatedMemory) :
    DigestPosition l work x (hashCallView layout s s) :=
  ⟨pos.fits,pos.atPC,pos.top,pos.src,pos.size,pos.dst,pos.select,pos.link⟩

theorem KeccakAssets.port (assets : KeccakAssets l work initial a)
    (kept : RecordBuild.Stable work 2224 0 initial.mem s.mem) (layout : TranslatedMemory) :
    KeccakAssets l work (hashCallView layout s s) a := by
  have octet (j : Nat) (bound : j < 0x620) :
      (hashCallView layout s s).mem.read8 (destination (hashImage l) .keccak + BitVec.ofNat 64 j) =
      initial.mem.read8 (destination (hashImage l) .keccak + BitVec.ofNat 64 j) :=
    (hashCallMemory_octet layout s s.mem _).trans
      (Crypto.ARM64.Imported.read8_of_cell _ (kept.outside _
        (assets.clear _ (caller_region_contains_offset _ assets.valid j bound))))
  refine ⟨assets.toKeccakRegions,assets.exec,assets.aligned,?_,?_⟩
  · intro j hj
    have fits : Crypto.Keccak256.byteLength Crypto.Keccak256.RISCV64.instructions ≤ 0x620 := by decide +kernel
    exact (congrArg UInt8.ofBitVec (octet j (Nat.lt_of_lt_of_le hj fits))).trans (assets.codeLoaded j hj)
  · intro j
    rw [← assets.constants j]
    have byte (k : Nat) (hk : k < 8) :
        let p := Crypto.Keccak256.wordAddress (destination (hashImage l) .keccak + 0x560#64) j.val
        (hashCallView layout s s).mem.read8 (p + BitVec.ofNat 64 k) =
        initial.mem.read8 (p + BitVec.ofNat 64 k) := by
      have h := octet (0x560 + 8 * j.val + k) (by have h : j.val < 24 := j.isLt;omega)
      simpa only [Crypto.Keccak256.wordAddress,BitVec.ofNat_add,BitVec.add_assoc] using h
    unfold Arm64.Memory.read64
    rw [byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide),byte 4 (by decide),
      byte 5 (by decide),byte 6 (by decide),byte 7 (by decide)]

theorem KeccakAssets.access (assets : KeccakAssets l work s a)
    (pos : DigestPosition l work x s) (room : SignSpace state work 2224) :
    KeccakAccess (destination (hashImage l) .keccak) s (loanBefore (hashImage l) .keccak s) a := by
  obtain ⟨sp,_,_,link,pc⟩ := loan_regs (hashImage l) .keccak s
  have enough := room.available
  have align := stackRegion_aligned work 992 room.aligned (by decide) (by omega)
  refine ⟨?_,assets.exec,assets.aligned,?_,?_,?_,?_,pc,?_⟩
  · rw [pos.memory]
    exact assets.toKeccakRegions.valid_call room pos
  · exact assets.codeLoaded
  · exact assets.constants
  · have eq : frameBase (loanBefore (hashImage l) .keccak s) = (stackRegion work 992).base := by
      change (loanBefore (hashImage l) .keccak s).reg 2 + 0xfffffffffffffe50#64 = _
      rw [sp,pos.frame,stackRegion]
      bv_omega
    rw [eq];exact align
  · change 432 ≤ ((loanBefore (hashImage l) .keccak s).reg 2).toNat
    rw [sp,pos.frame];bv_omega
  · change ((loanBefore (hashImage l) .keccak s).reg 1).toNat % 2 = 0
    rw [link]
    cases l <;> decide +kernel

end Discv5.RecordBuild.RISCV64
