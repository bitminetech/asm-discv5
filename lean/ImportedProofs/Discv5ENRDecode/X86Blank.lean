import ImportedProofs.Discv5ENRDecode.X86SlotRows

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

variable {base : Val} {layout : LinkLayout} {a : Authority} {mask : Val}

def Blank (s : Cpu) (m : Mem) : Prop :=
  ∀ i < 3208, (i < 72 ∨ 80 ≤ i) → m.read (outputBase s + BitVec.ofNat 64 i) = 0#8

theorem Blank.slice (empty : Blank s m) (bound : k + width ≤ 3208)
    (skip : k + width ≤ 72 ∨ 80 ≤ k) :
    readOctets m (outputBase s + BitVec.ofNat 64 k) width = List.replicate width 0 := by
  rw [octets_at]
  apply List.ext_getElem
  · simp
  · intro i hi _
    have inside : i < width := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_replicate, BitVec.add_assoc, ← BitVec.ofNat_add,
      empty _ (by omega) (by omega)]
    rfl

variable {record : Enr} {point : ByteArray} {bytes : List UInt8}

theorem AuthPublication.unchanged {checked : CheckedRecord} (done : AuthPublication s t u checked)
    (bound : k + width ≤ 3208) (start : 32 ≤ k) (skip : k + width ≤ 128 ∨ 136 ≤ k) :
    Unchanged t.mem u.mem (outputBase s + BitVec.ofNat 64 k) width := by
  have save := word_range s t.mem 128 (localRead s t.mem 16) (by decide) bound skip
  have hold := done.tail.subrange (j := k - 32) (len := width) (by omega)
  rw [compressedPtr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le start] at hold
  exact save.trans hold

theorem AuthPublication.zeros
    (done : AuthPublication s t u (checkedRecord record point bytes))
    (res : ScanResult s t off wire rows m record point)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire) (empty : Blank s m)
    (bound : k + width ≤ 3208) (skip : (65 ≤ k ∧ k + width ≤ 72) ∨ 136 ≤ k)
    (apart : ∀ j, j < record.pairs.length → k + width ≤ pairOffset j ∨ pairOffset j + 20 ≤ k) :
    readOctets u.mem (outputBase s + BitVec.ofNat 64 k) width = List.replicate width 0 := by
  have held := res.output.away h o bound (by omega) (by intro j _ hi; exact apart j (by omega))
  rw [(done.unchanged bound (by omega) (by omega)).octets, held.octets, empty.slice bound (by omega)]

theorem AuthPublication.reserved
    (done : AuthPublication s t u (checkedRecord record point bytes))
    (res : ScanResult s t off wire rows m record point)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire) (empty : Blank s m)
    (index : n < 128) :
    readOctets u.mem (pairPtr s n + 20#64) 4 = List.replicate 4 0 := by
  rw [pairPtr, BitVec.add_assoc, show 20#64 = BitVec.ofNat 64 20 from rfl, ← BitVec.ofNat_add]
  apply done.zeros res h o empty <;> unfold pairOffset <;> omega

end Discv5.ENRDecode.X86_64
