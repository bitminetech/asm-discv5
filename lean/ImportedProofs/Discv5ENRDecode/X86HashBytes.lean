import ImportedProofs.Discv5ENRDecode.X86HashCall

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

open Crypto.X86_64 (byteView byteView_read)
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.Copy.X86_64 (readBytes)
open Discv5.Imported.Secp256k1Decompress (coordinateAt)
open AES128GHASH.RV64 (octets)
open EthLib.Cryptography.Hash.Keccak (keccak256)

def readOctets (m : Mem) (ptr : Val) (n : Nat) := (readBytes m ptr n).map UInt8.ofBitVec

theorem coordinate_octets (m : Mem) (ptr : Val) :
    coordinateAt (byteView m) ptr = octets (byteView m) ptr 32 := by
  apply List.ext_getElem
  · simp [coordinateAt, octets]
  · intro i hi hj
    simp only [coordinateAt, octets, List.getElem_ofFn, List.getElem_map, List.getElem_range]

theorem point_octets (m : Mem) (ptr : Val) :
    coordinateAt (byteView m) ptr ++ coordinateAt (byteView m) (ptr + 32#64) =
    readOctets m ptr 64 := by
  rw [coordinate_octets, coordinate_octets, readOctets, copied_octets]
  unfold octets
  rw [show List.range 64 = _ from List.range_add (n := 32) (m := 32), List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]

theorem HashBoundary.message {sp : Val} (b : HashBoundary p sp ptr dst n t) :
    (Discv5.Hash.X86_64.messageAt t n).bytes.data.toList = readOctets t.mem ptr n := by
  rw [readOctets, copied_octets]
  simp [Discv5.Hash.X86_64.messageAt, octets, b.src, byteView_read]

theorem HashRun.keccak_result {sp : Val} {data : ByteArray} (run : HashRun p sha keccak sw kw a t u n trace)
    (b : HashBoundary p sp ptr dst n t) (src : readOctets t.mem ptr n = data.data.toList) :
    memoryBytes32 (byteView u.mem) dst = (keccak256 data).map UInt8.toBitVec := by
  have eq := run.matchesReference.2
  rw [b.selector, b.out, Discv5.Hash.X86_64.reference, if_neg (by decide)] at eq
  have same : (Discv5.Hash.X86_64.messageAt t n).bytes = data := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    exact b.message.trans src
  rw [eq, Crypto.Reference.keccak256, same]
  rfl

end Discv5.ENRDecode.X86_64
