import Proofs.Discv5ShellReceiveARM64WindowsReceive
import Proofs.Discv5ShellReceiveARM64LinuxPayload

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellSockaddr.ARM64 (Within)

theorem received_payload {api table socket deadline owner call}
    (entry : Entry api table socket deadline owner) (c : ReceiveCompletion socket) (d : Datagram)
    (transferred : c.reply = .transferred d)
    (buffer : (receiveCall call).payload = (event owner).base + 56)
    (sender : (receiveCall call).sender = localBase owner)
    (length : (receiveCall call).senderLength = localBase owner + 128)
    (i : Fin d.bytes.length) :
    (receiveMemory c call).read8 ((event owner).base + 56 + BitVec.ofNat 64 i.val) = d.bytes[i].toBitVec := by
  let addr := (event owner).base + 56 + BitVec.ofNat 64 i.val
  have cap : d.bytes.length ≤ packetCapacity := by
    have fit := c.valid
    rw [transferred] at fit
    exact fit rfl
  have inside : (event owner).Contains addr :=
    event_contains entry 56 packetCapacity (by decide) (Nat.lt_of_lt_of_le i.isLt cap)
  have apart (off width : Nat) (fit : off + width ≤ 224) :
      ¬Within (localBase owner + BitVec.ofNat 64 off) width addr := by
    rintro ⟨j, valid, whereAddr⟩
    apply entry.separate _ _ inside
    rw [whereAddr, local_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Discv5.Bucket.ARM64.offset_in (entry.regionsValid _ (by simp [ownerWrites])) (by
      change 80 + off + j < 304
      omega)
  let data := Discv5.ShellReceive.ARM64.Linux.writePayload call.mem (receiveCall call).payload d.bytes
  let peer := writeBytes data (receiveCall call).sender (c.senderPatches.map fun (i,b) => (i.val, b))
  have bytes : writeBytes call.mem (receiveCall call).payload c.payloadPatches = data := by
    simp only [data, writeBytes, Discv5.ShellReceive.ARM64.Linux.writePayload,
      ReceiveCompletion.payloadPatches, transferred, List.take_of_length_le cap, List.foldl_map]
  have peerKept : peer.cells addr = data.cells addr := by
    apply patch_keeps
    intro pair member eq
    obtain ⟨item, _, rfl⟩ := List.mem_map.mp member
    rw [sender] at eq
    exact apart 0 senderCapacity (by decide) ⟨item.1.val, item.1.isLt,
      by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using eq⟩
  have retained : (receiveMemory c call).cells addr = data.cells addr := by
    change (c.senderLength.elim
      (writeBytes (writeBytes call.mem (receiveCall call).payload c.payloadPatches) (receiveCall call).sender
        (c.senderPatches.map fun (i,b) => (i.val,b)))
      (fun m => (writeBytes (writeBytes call.mem (receiveCall call).payload c.payloadPatches)
        (receiveCall call).sender (c.senderPatches.map fun (i,b) => (i.val,b))).write32 (receiveCall call).senderLength m)).cells addr = _
    rw [bytes]
    change (c.senderLength.elim peer (peer.write32 (receiveCall call).senderLength)).cells addr = _
    cases c.senderLength with
    | none => exact peerKept
    | some n =>
      change (peer.write32 (receiveCall call).senderLength n).cells addr = _
      rw [length, Discv5.ENREndpoint.ARM64.write32_bytes, Discv5.Copy.ARM64.writeBytes_outside]
      · exact peerKept
      · exact apart 128 4 (by decide)
  change (receiveMemory c call).read8 addr = _
  rw [show (receiveMemory c call).read8 addr = data.read8 addr from by unfold Memory.read8; rw [retained]]
  have value := Discv5.ShellReceive.ARM64.Linux.payload_value call.mem (receiveCall call).payload d.bytes
    (Nat.le_trans cap (by decide)) i
  simpa only [data, buffer, addr] using value

end Discv5.ShellReceive.ARM64.Windows
