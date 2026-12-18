import Proofs.Discv5BucketARM64Memory
import ImportedProofs.Discv5HandleMessage.Ranges

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}

open PacketEncode (SameBytes)
open Crypto.Baseline (Address Region)
open SendMessage (Within)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Bucket.ARM64 (write64_outside read64_write64)
open Copy.ARM64 (writeBytes_outside read_written)
open RequestDispatch (Copied)

variable {q w dst src : Word} {len : Nat} {n t : Memory} {code : Address → Prop}

theorem unpack_read (m : Memory) (q : Word) :
    Bucket.ARM64.wordBytes (m.read64 q) = readBytes m q 8 := by
  rw [Bucket.ARM64.read64_bytes]
  simp only [Bucket.ARM64.wordBytes,Bucket.ARM64.packed,readBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.cons.injEq]
  simp
  generalize m.read8 q = b0
  generalize m.read8 (q+1#64) = b1
  generalize m.read8 (q+2#64) = b2
  generalize m.read8 (q+3#64) = b3
  generalize m.read8 (q+4#64) = b4
  generalize m.read8 (q+5#64) = b5
  generalize m.read8 (q+6#64) = b6
  generalize m.read8 (q+7#64) = b7
  bv_decide

/-- The physical store and the ideal word update agree throughout scratch.
    No equality of permissions or of unrelated physical bytes is needed. -/
structure Put (l : Layout) (q w : Word) (n t : Memory) : Prop where
  word : t.read64 q = w
  frame : ∀ z, l.scratch.Contains z → ¬ Zero.ARM64.Within q 8 z → t.read8 z = n.read8 z

theorem Put.agrees (h : Put l q w n t) (prior : SameBytes m n l.scratch) :
    SameBytes (m.write64 q w) t l.scratch := by
  refine ⟨prior.valid,?_⟩
  intro z area
  by_cases hit : Zero.ARM64.Within q 8 z
  · obtain ⟨k,hk,rfl⟩ := hit
    have eq := congrArg Bucket.ARM64.wordBytes (h.word.trans (read64_write64 m q w).symm)
    rw [unpack_read,unpack_read] at eq
    rw [← Reply.read_index _ _ _ _ hk,← Reply.read_index (m.write64 q w) q 8 k hk]
    exact List.getElem_of_eq eq (by rwa [readBytes_length])
  · rw [h.frame z area hit,prior.byte z area]
    unfold Memory.read8
    rw [write64_outside m q z w hit]

theorem transfer_agrees (ranges : Ranges l dst src len) (prior : SameBytes m n l.scratch)
    (step : Copied l code dst src len n t) :
    SameBytes (m.writeBytes dst (readBytes m src len)) t l.scratch := by
  have valid : dst.toNat + len ≤ 2^64 := ranges.output.1
  have written := read_written m dst (readBytes m src len) (by rw [readBytes_length]; omega)
  rw [readBytes_length] at written
  refine ⟨prior.valid,?_⟩
  intro z area
  by_cases hit : (⟨dst,len⟩ : Region).Contains z
  · have low : dst.toNat ≤ z.toNat := hit.1
    have high : z.toNat < dst.toNat+len := hit.2
    let k := z.toNat-dst.toNat
    have hk : k < len := by unfold k; omega
    have loc : z = dst + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
        Nat.mod_eq_of_lt (show dst.toNat+k < 2^64 by omega)]
      unfold k
      omega
    rw [loc,step.byte k hk,prior.byte _ (ranges.input.2 _ (caller_region_contains_offset _ ranges.input.1 k hk))]
    symm
    rw [← Reply.read_index _ _ _ _ hk,← Reply.read_index m src len k hk]
    exact List.getElem_of_eq written (by rwa [readBytes_length])
  · have held : Reply.footprint l code z := .inr (.inr (.inr (.inr (.inl area))))
    rw [step.stable z held hit,prior.byte z area]
    have away : ¬Zero.ARM64.Within dst (readBytes m src len).length z := by
      rw [readBytes_length]
      rintro ⟨k,hk,rfl⟩
      exact hit (caller_region_contains_offset _ ranges.output.1 k hk)
    unfold Memory.read8
    rw [writeBytes_outside m dst z _ away]

end Discv5.HandleMessage
