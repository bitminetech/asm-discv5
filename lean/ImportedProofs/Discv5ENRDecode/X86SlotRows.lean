import ImportedProofs.Discv5ENRDecode.X86SlotRange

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

open Rlp.Reference (childIndices)

theorem Iteration.slot (run : Iteration s off wire rows i n m last)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire) (room : n < 128) :
    pairRowWords (slotView last) (pairPtr s n) (recordAt rows i) (recordAt rows (i+1)) := by
  obtain ⟨start, mid, _, _, eff, final⟩ := run
  have bound : pairOffset n + 20 ≤ 3208 := by unfold pairOffset; omega
  have hold := field_away h o eff bound (by right; unfold pairOffset; omega)
  exact (hold.trans (final.subrange bound)).slot (pair_written s start n _ _)

theorem Emitted.slots (em : Emitted s off wire rows i n m last pairs)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (wf : WellFormed rows wire)
    (keep : ∀ j < 128, Unchanged last m' (pairPtr s j) 20) :
    PairOutputRows (outputBase s) (slotView m') rows n (childIndices rows i rows.size) pairs.length := by
  induction em with
  | @done i n m finish _ =>
    rw [childIndices, if_neg (Nat.not_lt.mpr finish)]
    exact .done n
  | @step i n m mid last pairs inside present kind room accepted writes tail ih =>
    have items := (wf.record i inside).2.2
    rw [kind] at items
    rw [childIndices, if_pos inside, items.1, Nat.max_self, childIndices, if_pos present,
      Nat.max_eq_right (wf.record _ present).1, List.length_cons]
    have previous : Unchanged mid last (pairPtr s n) 20 :=
      tail.away h o (by unfold pairOffset; omega) (by right; unfold pairOffset; omega)
        (by intro j lo _; left; unfold pairOffset; omega)
    exact .next ((previous.trans (keep n room)).slot (writes.slot h o room)) (ih keep)

theorem AuthPublication.slots {record : Enr} {point : ByteArray} {initial : Mem} {bytes : List UInt8}
    (endState : AuthPublication s t u (checkedRecord record point bytes))
    (res : ScanResult s t off wire rows initial record point)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (wf : WellFormed rows wire) :
    PairOutputRows (outputBase s) (slotView u.mem) rows 0 (childIndices rows 3 rows.size)
      record.pairs.length := by
  apply res.output.slots h o wf
  intro j room
  have save := word_range s t.mem 128 (localRead s t.mem 16) (by decide)
    (by unfold pairOffset; omega : pairOffset j + 20 ≤ 3208) (by right; unfold pairOffset; omega)
  apply save.trans
  have hold := endState.tail.subrange (j := pairOffset j - 32) (len := 20) (by unfold pairOffset; omega)
  rw [compressedPtr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by unfold pairOffset; omega :
    32 ≤ pairOffset j)] at hold
  exact hold

end Discv5.ENRDecode.X86_64
