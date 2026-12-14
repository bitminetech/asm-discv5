import ImportedProofs.Discv5ENRDecode.X86HeldKey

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

open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

variable {wire : ByteArray} {rows : Array Record} {i n : Nat} {key value : Record} {s t : Cpu}
  {m last : Mem} {off : Nat} {flags : Val} {prev : Option Record} {result : Bool}

variable {m' : Mem} {j k len width : Nat} {pairs : List (ByteArray × Item)}
  {base : Val} {layout : LinkLayout} {a : Authority}

open Discv5.Copy.X86_64 (readBytes)

def publishedKey (s : Cpu) (m : Mem) : List UInt8 :=
  (readBytes m (compressedPtr s) 33).map UInt8.ofBitVec

theorem sameKey (eq : Unchanged m m' (compressedPtr s) 33) :
    publishedKey s m' = publishedKey s m := congrArg (List.map UInt8.ofBitVec) eq.bytes

theorem publishes_iff (wf : WellFormed rows wire) (inside : i < rows.size) (key : Record) (xs : List UInt8) :
    publishPairKey xs (wireRowBytes wire key) (itemAt rows wire i) =
      if action wire key (recordAt rows i) = .secp then rowBytes wire (recordAt rows i) else xs := by
  cases kind : (recordAt rows i).kind with
  | list =>
    rw [itemAt.eq_def, dif_pos inside]
    dsimp only
    simp [kind, action, publishPairKey]
  | bytes =>
    have fields := (wf.record _ inside).2.2
    rw [kind] at fields
    have fit : (recordAt rows i).offset + (recordAt rows i).length ≤ wire.size := fields.2
    rw [wireRowBytes_item inside kind, publishPairKey, bytes_len fit, row_bytes fit]
    by_cases secp : wireRowBytes wire key = keySecp256k1
    · rw [action_secp kind secp]
      by_cases len : (recordAt rows i).length = 33 <;> simp [secp, len]
    · by_cases id : wireRowBytes wire key = KEY_ID
      · rw [action_id kind fit id]
        simp only [secp, false_and, ↓reduceIte]
        split <;> simp
      · rw [if_neg (fun h => secp h.1), if_neg (action_other id secp _).2.2]

theorem Iteration.published (w : Iteration s off wire rows i n m last)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (wf : WellFormed rows wire) (present : i+1 < rows.size) (room : n < 128) :
    publishedKey s last = publishPairKey (publishedKey s m)
      (rowPair wire rows i).1 (rowPair wire rows i).2 := by
  obtain ⟨start, mid, first, _, effect, final⟩ := w
  have held := (first.subrange (by decide : 32 + 33 ≤ 3208)).trans
    (pair_untouched s start (recordAt rows i) (recordAt rows (i+1)) room (by decide)
      (by left; unfold pairOffset; omega))
  rw [sameKey (s := s) (final.subrange (by decide : 32 + 33 ≤ 3208))]
  unfold rowPair
  dsimp only
  rw [publishes_iff wf present]
  unfold pairAction at effect
  split
  next yes =>
    rw [yes] at effect
    obtain ⟨z, _, _, _, _, bytes, rfl⟩ := effect
    have out := local_output o h.outputValid (m := z) (j := 24) (v := localRead s z 24 ||| 2) (by decide)
    rw [sameKey (s := s) (out.subrange (by decide : 32 + 33 ≤ 3208)), publishedKey, bytes]
    rw [List.map_map, show UInt8.ofBitVec ∘ UInt8.toBitVec = id from rfl, List.map_id]
  next no =>
    exact sameKey (held.trans (key_held h o effect no))

theorem Emitted.published (run : Emitted s off wire rows i n m last pairs)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (wf : WellFormed rows wire) :
    publishedKey s last = recordPublishedKey (publishedKey s m) pairs := by
  induction run with
  | done => rfl
  | step _ present _ room _ writes _ ih =>
    rw [ih, writes.published h o wf present room]; rfl

end Discv5.ENRDecode.X86_64
