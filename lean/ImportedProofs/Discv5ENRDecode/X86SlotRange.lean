import ImportedProofs.Discv5ENRDecode.X86FieldAway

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

theorem stored_field_range (s : Cpu) (m : Mem) (j : Nat) (v : Val) (room : n < 128)
    (fit : j + 4 ≤ 20) (bound : k + width ≤ 3208)
    (apart : k + width ≤ pairOffset n ∨ pairOffset n + 20 ≤ k) :
    Unchanged m (putField m (pairPtr s n) (BitVec.ofNat 64 j) v)
      (outputBase s + BitVec.ofNat 64 k) width := by
  have c : ChangesOnly m (putField m (pairPtr s n) (BitVec.ofNat 64 j) v)
      (outputBase s + BitVec.ofNat 64 (pairOffset n + j)) 4 := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact putField_only _ _ _ _
  exact c.subrange (by unfold pairOffset; omega) bound (by omega)

theorem stored_range (s : Cpu) (m : Mem) (key value : Record) (room : n < 128)
    (bound : k + width ≤ 3208) (apart : k + width ≤ pairOffset n ∨ pairOffset n + 20 ≤ k) :
    Unchanged m (pairMemory s m n key value) (outputBase s + BitVec.ofNat 64 k) width := by
  have slot (m : Mem) (j : Nat) (v : Val) (fit : j + 4 ≤ 20) := stored_field_range s m j v room fit bound apart
  have head : Unchanged m (headFields m (pairPtr s n) key value) (outputBase s + BitVec.ofNat 64 k) width :=
    ((slot m 0 _ (by decide)).trans (slot _ 4 _ (by decide))).trans (slot _ 16 _ (by decide))
  have tail (x y : Val) := head.trans ((slot _ 8 x (by decide)).trans (slot _ 12 y (by decide)))
  unfold pairMemory
  split <;> exact tail _ _


theorem Iteration.away (run : Iteration s off wire rows i n m last)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (room : n < 128) (bound : k + width ≤ 3208)
    (skip : k + width ≤ pairOffset n ∨ pairOffset n + 20 ≤ k)
    (apart : (65 ≤ k ∧ k + width ≤ 80) ∨ 128 ≤ k) :
    Unchanged m last (outputBase s + BitVec.ofNat 64 k) width := by
  obtain ⟨start, mid, first, _, eff, final⟩ := run
  have pair := stored_range s start (recordAt rows i) (recordAt rows (i+1)) room bound skip
  exact ((first.subrange bound).trans pair).trans
    ((field_away h o eff bound apart).trans (final.subrange bound))

theorem Emitted.away (em : Emitted s off wire rows i n m last pairs)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (bound : k + width ≤ 3208) (apart : (65 ≤ k ∧ k + width ≤ 80) ∨ 128 ≤ k)
    (skip : ∀ j, n ≤ j → j < n + pairs.length →
      k + width ≤ pairOffset j ∨ pairOffset j + 20 ≤ k) :
    Unchanged m last (outputBase s + BitVec.ofNat 64 k) width := by
  induction em with
  | done => exact fun _ _ => rfl
  | @step i n m mid last pairs inside present kind room accepted writes tail ih =>
    rw [List.length_cons] at skip
    exact (writes.away h o room bound (skip n (by omega) (by omega)) apart).trans
      (ih fun j lo hi => skip j (by omega) (by omega))

theorem Unchanged.slot (keep : Unchanged m m' ptr 20) :
    pairRowWords (slotView m) ptr key value → pairRowWords (slotView m') ptr key value := by
  simp only [pairRowWords, slotView]
  rw [(keep.subrange (by decide : 0 + 4 ≤ 20)).octets,
      (keep.subrange (by decide : 4 + 4 ≤ 20)).octets,
      (keep.subrange (by decide : 8 + 4 ≤ 20)).octets,
      (keep.subrange (by decide : 12 + 4 ≤ 20)).octets,
      (keep.subrange (by decide : 16 + 4 ≤ 20)).octets]
  exact id

end Discv5.ENRDecode.X86_64
