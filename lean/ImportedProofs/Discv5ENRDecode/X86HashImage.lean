import ImportedProofs.Discv5ENRDecode.X86PointTest
import Equal.Discv5HashX86_64

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {p : Val} {extent : Nat}

open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.Baseline (CallAccess)

open Discv5.Hash.X86_64 (wrapperBytes shaBytes keccakBytes originalInput writableStack digestOutput callerLink)
variable {sha keccak ptr dst : Val} {sw kw : UInt32} {n : Nat} {child : Authority} {trace : List Event}

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (wordAddress)
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)
open Discv5.Hash.X86_64 (imageLoaded readImage CallRelocation)

structure HashResident (base sha keccak : Val) (shaWord keccakWord : UInt32) (s : Cpu) : Prop where
  wrapper : imageLoaded base s.mem shaWord keccakWord
  shaCode : Crypto.X86_64.ImageLoaded sha s.mem
  keccakCode : Crypto.Keccak256.X86_64.loaded keccak s
  keccakTable : ∀ i : Fin ROUNDS,
    s.mem.readSize .q (wordAddress (keccak + 0x700#64) i.val) = RC[i].toBitVec

def hashResidentByte (base sha keccak p : Val) : Prop :=
  (wrapperBytes base).Contains p ∨ (shaBytes sha).Contains p ∨ (keccakBytes keccak).Contains p

theorem HashResident.transport {base sha keccak : Val} {shaWord keccakWord : UInt32} {initial out : Cpu}
    (source : HashResident base sha keccak shaWord keccakWord initial)
    (wrapperValid : (wrapperBytes base).Valid) (shaValid : (shaBytes sha).Valid)
    (keccakValid : (keccakBytes keccak).Valid)
    (same : ∀ p, hashResidentByte base sha keccak p → out.mem.read p = initial.mem.read p) :
    HashResident base sha keccak shaWord keccakWord out := by
  have wrapper {i : Nat} (hi : i < Discv5.Hash.X86_64.extent) : (wrapperBytes base).Contains (base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ wrapperValid _ hi
  have shaImage {i : Nat} (hi : i < Crypto.X86_64.image.size) : (shaBytes sha).Contains (sha + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ shaValid _ hi
  have keccakImage {i : Nat} (hi : i < 1984) : (keccakBytes keccak).Contains (keccak + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ keccakValid _ hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · change readImage base out.mem = _
    rw [← source.wrapper]
    unfold readImage
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [same _ (.inl (wrapper hi))]
  · intro i hi
    rw [same _ (.inr (.inl (shaImage hi)))]
    exact source.shaCode i hi
  · intro i hi
    change UInt8.ofBitVec (out.mem.read (keccak + BitVec.ofNat 64 i)) = _
    have bound : Crypto.Keccak256.byteLength Crypto.Keccak256.X86_64.instructions ≤ 1984 := by decide +kernel
    rw [same _ (.inr (.inr (keccakImage (by omega))))]
    exact source.keccakCode i hi
  · intro i
    rw [← source.keccakTable i]
    apply Mem.readN_congr
    intro j hj
    change j < 8 at hj
    have rounds : i.val < 24 := i.isLt
    apply same
    apply Or.inr
    apply Or.inr
    rw [wordAddress, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← show BitVec.ofNat 64 1792 = 0x700#64 from rfl, ← BitVec.ofNat_add]
    apply keccakImage
    omega


end Discv5.ENRDecode.X86_64
