import ImportedProofs.Discv5SendMessage.Workspace
import ImportedProofs.Discv5PacketEncode.Memory

namespace Discv5.SendMessage
open Crypto.Baseline (Address)
open Arm64 (Memory)
open PacketEncode (Bytes)
open Crypto.HMACSHA256 (EncodedByteList)

variable {l : Layout} {i : Input} {m : Memory} {ptr counter : Address} {j size : Nat}

/-- Readback of a single RNG invocation, including partial SHA blocks. -/
theorem draw_bytes
    (data : ∀ k < size, m.read8 (ptr + BitVec.ofNat 64 k) =
      (Random.Reference.outputByte i.seed counter k).toBitVec) :
    Bytes m ptr (draw i counter size).toList := by
  intro k hk
  have fit : k < size := by simpa using hk
  simpa [draw,fit] using data k fit

theorem session_nonce
    (front : ∀ k < 4, m.read8 (ptr + BitVec.ofNat 64 k) =
      StoreBE.byteAt ((i.sessions j).counter+1) (4-1-k))
    (tail : Bytes m (ptr+4) (draw i (i.start+1) 8).toList) :
    Bytes m ptr (session i j).nonce.toList := by
  let xs := (session i j).nonce.toList
  have len : (xs.take 4).length = 4 := by simp [xs]
  have pre : Bytes m ptr (xs.take 4) := by
    intro k hk
    have fit : k < 4 := len ▸ hk
    rw [front k fit]
    have eq := session_prefix i j
    have h := congrArg (fun ys => ys[k]?) eq
    have good : k < ((xs.take 4).map UInt8.toBitVec).length := by simpa using hk
    have ok : k < (StoreBE.encode ((i.sessions j).counter+1) 4).length := by simpa using fit
    dsimp only at h
    rw [List.getElem?_eq_getElem good,List.getElem?_eq_getElem ok,
      List.getElem_map,StoreBE.encode_get _ _ _ fit] at h
    exact Option.some.inj h.symm
  have post : Bytes m (ptr + BitVec.ofNat 64 (xs.take 4).length) (xs.drop 4) := by
    rw [len,session_tail]
    exact tail
  simpa only [List.take_append_drop] using pre.append post

structure ProbeWords (m : Memory) (l : Layout) : Prop where
  capacity : m.read64 l.probeData.base = 48
  offset : m.read64 (l.probeData.base + 8) = 24
  count : m.read64 (l.probeData.base + 16) = 4

theorem probe_list (words : ProbeWords m l)
    (body : Bytes m (l.probeData.base+24) (draw i (i.start+3) 4).toList) :
    EncodedByteList m l.probeData.base ⟨48,24,(probe i).message⟩ := by
  apply Bytes.encode
  · change Bytes m _ (probe i).message.data.toList
    rw [(probe_material i).2.2]
    exact body
  · exact words.capacity
  · exact words.offset
  · change m.read64 _ = BitVec.ofNat 64 (probe i).message.size
    rw [probe_size]
    exact words.count

end Discv5.SendMessage
