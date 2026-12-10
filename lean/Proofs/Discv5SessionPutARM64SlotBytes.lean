import Proofs.Discv5SessionPutARM64WordBytes
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem slot_bytes_partition (m : Memory) (slot : Address) :
    Discv5.Copy.ARM64.readBytes m slot 112 =
      Discv5.Copy.ARM64.readBytes m slot 32 ++
      Discv5.Copy.ARM64.readBytes m (slot+32#64) 32 ++
      Discv5.Copy.ARM64.readBytes m (slot+64#64) 8 ++
      Discv5.Copy.ARM64.readBytes m (slot+72#64) 16 ++
      Discv5.Copy.ARM64.readBytes m (slot+88#64) 16 ++
      Discv5.Copy.ARM64.readBytes m (slot+104#64) 8 := by
  rw [show 112 = 32+80 by decide, Discv5.Copy.ARM64.readBytes_append]
  rw [show 80 = 32+48 by decide, Discv5.Copy.ARM64.readBytes_append]
  rw [show 48 = 8+40 by decide, Discv5.Copy.ARM64.readBytes_append]
  rw [show 40 = 16+24 by decide, Discv5.Copy.ARM64.readBytes_append]
  rw [show 24 = 16+8 by decide, Discv5.Copy.ARM64.readBytes_append]
  simp [BitVec.add_assoc]

theorem slot_fields_assemble (m : Memory) (slot marker : Address)
    (identifier endpoint writeKey readKey : List (BitVec 8))
    (id : Discv5.Copy.ARM64.readBytes m slot 32 = identifier)
    (ep : Discv5.Copy.ARM64.readBytes m (slot+32#64) 32 = endpoint)
    (wr : Discv5.Copy.ARM64.readBytes m (slot+72#64) 16 = writeKey)
    (rd : Discv5.Copy.ARM64.readBytes m (slot+88#64) 16 = readKey)
    (mark : m.read64 (slot+64#64) = marker)
    (count : m.read64 (slot+104#64) = 0#64) :
    Discv5.Copy.ARM64.readBytes m slot 112 = identifier ++ endpoint ++
      Discv5.Bucket.ARM64.wordBytes marker ++ writeKey ++ readKey ++ Discv5.Bucket.ARM64.wordBytes 0#64 := by
  rw [slot_bytes_partition,id,ep,wr,rd,←word_bytes_read64,←word_bytes_read64,mark,count]
end Discv5.SessionPut.ARM64
