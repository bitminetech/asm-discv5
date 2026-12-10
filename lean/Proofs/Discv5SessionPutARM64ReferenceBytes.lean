import Proofs.Discv5SessionPutARM64SlotBytes
import Reference.Discv5SessionPut
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem scalar_word_bytes (x : BitVec 64) :
    Discv5.Bucket.ARM64.wordBytes x = (List.range 8).map (Discv5.SessionPut.scalarByte x) := by
  simp [Discv5.Bucket.ARM64.wordBytes,Discv5.SessionPut.scalarByte,List.range_succ]
  rw [BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64)]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb, and_self]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem payload_bytes_list (p : Discv5.SessionPut.Payload) :
    (List.range 112).map (Discv5.SessionPut.payloadByte p) =
      (List.range 32).map p.identifier ++ (List.range 32).map p.endpoint ++
      Discv5.Bucket.ARM64.wordBytes p.marker ++ (List.range 16).map p.writeKey ++
      (List.range 16).map p.readKey ++ Discv5.Bucket.ARM64.wordBytes p.counter := by
  rw [scalar_word_bytes,scalar_word_bytes]
  simp [List.range_succ,Discv5.SessionPut.payloadByte]

theorem read_bytes_range (m : Memory) (base : Address) (n : Nat) :
    Discv5.Copy.ARM64.readBytes m base n = (List.range n).map (fun i => m.read8 (base+BitVec.ofNat 64 i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1 = n+1 from rfl, Discv5.Copy.ARM64.readBytes_append, List.range_succ, List.map_append, ih]
    simp [Discv5.Copy.ARM64.readBytes]

theorem slot_matches_reference (m copied keys : Memory) (slot idAddr epAddr writeAddr readAddr now : Address)
    (id : Discv5.Copy.ARM64.readBytes m slot 32 = Discv5.Copy.ARM64.readBytes copied idAddr 32)
    (ep : Discv5.Copy.ARM64.readBytes m (slot+32#64) 32 = Discv5.Copy.ARM64.readBytes copied epAddr 32)
    (wr : Discv5.Copy.ARM64.readBytes m (slot+72#64) 16 = Discv5.Copy.ARM64.readBytes keys writeAddr 16)
    (rd : Discv5.Copy.ARM64.readBytes m (slot+88#64) 16 = Discv5.Copy.ARM64.readBytes keys readAddr 16)
    (mark : m.read64 (slot+64#64) = Discv5.SessionPut.saturatedMarker now)
    (count : m.read64 (slot+104#64) = 0#64) :
    Discv5.Copy.ARM64.readBytes m slot 112 =
      (List.range 112).map (Discv5.SessionPut.payloadByte (Discv5.SessionPut.inserted
        (fun i => copied.read8 (idAddr+BitVec.ofNat 64 i))
        (fun i => copied.read8 (epAddr+BitVec.ofNat 64 i))
        (fun i => keys.read8 (writeAddr+BitVec.ofNat 64 i))
        (fun i => keys.read8 (readAddr+BitVec.ofNat 64 i)) now)) := by
  rw [payload_bytes_list]
  simpa [Discv5.SessionPut.inserted,←read_bytes_range] using
    slot_fields_assemble m slot (Discv5.SessionPut.saturatedMarker now)
      (Discv5.Copy.ARM64.readBytes copied idAddr 32) (Discv5.Copy.ARM64.readBytes copied epAddr 32)
      (Discv5.Copy.ARM64.readBytes keys writeAddr 16) (Discv5.Copy.ARM64.readBytes keys readAddr 16)
      id ep wr rd mark count
end Discv5.SessionPut.ARM64
