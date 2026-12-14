import ImportedProofs.Discv5ENRDecode.X86AuthPath
import ImportedProofs.Discv5ENRDecode.LockedPairGeometry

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

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

open Discv5.Bucket.X86_64 (offset_in read_written_byte read_write_word)
open Discv5.Copy.X86_64 (readBytes)
open Portable (PairOutputRows pairRowWords SpanWords rowValueFields truncateWord)
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (Item)

variable {m m' last : Mem} {j k width : Nat} {ptr : Val} {pairs : List (ByteArray × Item)}

theorem octets_at (m : Mem) (ptr : Val) (n : Nat) :
    readOctets m ptr n = (List.range n).map (fun i =>
      UInt8.ofBitVec (m.read (ptr + BitVec.ofNat 64 i))) := by
  rw [readOctets, copied_octets]
  rfl

theorem octets_size (m : Mem) (ptr : Val) (n : Nat) : (readOctets m ptr n).length = n := by
  simp [octets_at]

theorem octets_write (m : Mem) (ptr v : Val) (small : n ≤ 8) :
    readOctets (m.writeN ptr v n) ptr n = littleEndian n v.toNat := by
  rw [octets_at, littleEndian]
  apply List.map_congr_left
  intro i hi
  rw [read_written_byte m ptr v n i (List.mem_range.mp hi) small]
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change ((v >>> (8 * i)).setWidth 8).toNat = (BitVec.ofNat 8 (v.toNat / 256 ^ i)).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_mul,
    BitVec.toNat_ofNat]

theorem octets_read (m : Mem) (ptr : Val) (small : n ≤ 8) :
    readOctets m ptr n = littleEndian n (m.readN ptr n).toNat := by
  rw [← octets_write m ptr (m.readN ptr n) small]
  symm
  apply Unchanged.octets
  intro i hi
  rw [read_written_byte _ _ _ _ _ hi small]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    Discv5.Bucket.X86_64.readN_bit _ _ _ _ _ hi hj (by omega)]
  simp [hj]

theorem field_octets (m : Mem) (p d v : Val) :
    readOctets (putField m p d v) (p + d) 4 = littleEndian 4 (v.truncate 32).toNat := by
  have mask : (Value.trunc .d v).toNat = (v.truncate 32).toNat := by
    rw [Value.trunc, BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod v.toNat 32
  exact (octets_write m (p + d) (Value.trunc .d v) (by decide : 4 ≤ 8)).trans
    (congrArg (littleEndian 4) mask)

theorem four_le (n : Nat) : littleEndian 4 (BitVec.ofNat 32 n).toNat = littleEndian 4 n := by
  unfold littleEndian
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  apply UInt8.toNat_inj.mp
  change ((BitVec.ofNat 32 n).toNat / 256 ^ i) % 256 = (n / 256 ^ i) % 256
  rw [BitVec.toNat_ofNat]
  have options : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases options with rfl | rfl | rfl | rfl <;> omega

end Discv5.ENRDecode.X86_64
