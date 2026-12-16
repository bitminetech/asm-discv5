import ImportedProofs.Discv5PacketEncode.Admission
import Models.Discv5PacketEncodeCheck

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

def checkedTotal (flag message capacity : Word64) : Option Word64 → Choice
  | none => .invalid
  | some n =>
    let header := n + 39#64
    let total := wireTotal flag header message
    if 1280#64 < total then .invalid else if capacity < 24#64 then .short
    else if capacity - 24#64 < total then .short else .write header.toNat total.toNat

theorem checkedTotal_native (flag n message capacity : Word64) :
    checkedTotal flag message capacity (authWord flag n) = nativeCheck flag n message capacity := by
  unfold nativeCheck
  change checkedTotal _ _ _ (authWord flag n) =
    match authWord flag n with
    | none => .invalid
    | some a =>
      let header := a+39#64
      let total := wireTotal flag header message
      if 1280#64 < total then .invalid else if capacity < 24#64 then .short
      else if capacity - 24#64 < total then .short else .write header.toNat total.toNat
  cases authWord flag n <;> rfl

theorem checkedTotal_correct {l : Layout} {i : Input} (v : l.Valid i) :
    l.Correct i (checkedTotal i.flag.toBitVec (BitVec.ofNat 64 i.message.size)
      (BitVec.ofNat 64 l.packet.bytes) (authWord i.flag.toBitVec l.recordCount)) := by
  rw [checkedTotal_native]
  exact v.check

theorem auth_rejected {l : Layout} {i : Input} (v : l.Valid i)
    (reject : authWord i.flag.toBitVec l.recordCount = none) :
    l.expected i = .error .invalidPacket := by
  have result := checkedTotal_correct v
  rw [reject] at result
  exact result

end Discv5.PacketEncode
