import ImportedProofs.Discv5PacketDecode.X86_64.VersionPath

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

theorem ProtocolChecked.version_policy {p : Program} {initial s : Cpu}
    {packet : ByteList} {node : NodeId} {iv : Block} (ready : ProtocolChecked p initial s packet node iv)
    (size : WellSized packet) :
    versionLanes s = 0#64 ↔ ((clearBytes packet node iv).drop 6).take 2 = [0, 0] := by
  let bytes := clearBytes packet node iv
  have within : 8 ≤ bytes.length := by
    change 8 ≤ (clearBytes packet node iv).length
    rw [clear_bytes_length, Nat.le_min]
    exact ⟨by decide, by have := size.1; omega⟩
  have lanes : ((bytes.drop 6).take 2).length = 2 := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  rw [version_lanes_zero, ready.source]
  have first := ready.plaintext 6 (by omega : 6 < bytes.length)
  have second := ready.plaintext 7 (by omega : 7 < bytes.length)
  change s.mem.read (plaintextBase initial + 6#64) = bytes[6].toBitVec at first
  change s.mem.read (plaintextBase initial + 7#64) = bytes[7].toBitVec at second
  rw [first, second]
  constructor
  · rintro ⟨high, low⟩
    apply List.ext_getElem (lanes.trans (by rfl))
    intro i il ir
    rw [List.getElem_take, List.getElem_drop]
    have short : i < 2 := by simpa only [lanes] using il
    interval_cases i
    · exact UInt8.toBitVec_inj.mp high
    · exact UInt8.toBitVec_inj.mp low
  · intro version
    change ((bytes.drop 6).take 2) = [0, 0] at version
    have high := congrArg UInt8.toBitVec (List.getElem_of_eq version (i := 0) (by omega))
    have low := congrArg UInt8.toBitVec (List.getElem_of_eq version (i := 1) (by omega))
    rw [List.getElem_take, List.getElem_drop] at high low
    exact ⟨high, low⟩

end Discv5.PacketDecode.X86_64
