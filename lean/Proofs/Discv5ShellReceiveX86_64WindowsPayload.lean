import Proofs.Discv5ShellReceiveX86_64WindowsReceive

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.Bucket.X86_64 (offset_in writeN_outside)
open Discv5.ShellNow.X86_64.Windows (Completion homeWrites_frame)
open Discv5.ShellReceive.X86_64.Linux (no_slot_overlap)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

private theorem zip_keeps (m : Mem) (ptr : Val) (bytes : List UInt8) (start i : Nat)
    (before : i < start) (fits : start + bytes.length < 2^64) :
    (writeBytes m ptr ((bytes.zipIdx start).map fun (b,j) => (j,b))).read (ptr + BitVec.ofNat 64 i) =
      m.read (ptr + BitVec.ofNat 64 i) := by
  induction bytes generalizing m start with
  | nil => rfl
  | cons b rest ih =>
    rw [List.zipIdx_cons]
    change (writeBytes (m.write (ptr + BitVec.ofNat 64 start) b.toBitVec) ptr
      ((rest.zipIdx (start+1)).map fun (b,j) => (j,b))).read (ptr + BitVec.ofNat 64 i) = _
    simp only [List.length_cons] at fits
    rw [ih _ _ (by omega) (by omega), Mem.read_write_ne]
    have neq := no_slot_overlap ptr i start 0 0 (by omega) (by omega) (by omega)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using neq

private theorem zip_payload (m : Mem) (ptr : Val) (bytes : List UInt8) (start i : Nat)
    (fit : i < bytes.length) (fits : start + bytes.length < 2^64) :
    (writeBytes m ptr ((bytes.zipIdx start).map fun (b,j) => (j,b))).read
      (ptr + BitVec.ofNat 64 (start+i)) = bytes[i].toBitVec := by
  induction bytes generalizing m start i with
  | nil => cases fit
  | cons b rest ih =>
    cases i with
    | zero =>
      rw [List.zipIdx_cons]
      change (writeBytes (m.write (ptr + BitVec.ofNat 64 start) b.toBitVec) ptr
        ((rest.zipIdx (start+1)).map fun (b,j) => (j,b))).read
          (ptr + BitVec.ofNat 64 start) = b.toBitVec
      simp only [List.length_cons] at fits
      rw [zip_keeps _ _ _ _ _ (by omega) (by omega), Mem.read_write_same]
    | succ i =>
      rw [List.zipIdx_cons]
      simp only [List.length_cons] at fit fits
      have index : start + (i+1) = start+1+i := by omega
      change (writeBytes (m.write (ptr + BitVec.ofNat 64 start) b.toBitVec) ptr
        ((rest.zipIdx (start+1)).map fun (b,j) => (j,b))).read
          (ptr + BitVec.ofNat 64 (start+(i+1))) = (rest[i]'(by omega)).toBitVec
      rw [index]
      exact ih _ (start+1) i (by omega) (by omega)

theorem received_payload {g api table socket deadline owner call}
    (entry : Entry g api table socket deadline owner) (c : ReceiveCompletion socket) (d : Datagram)
    (transferred : c.reply = .transferred d) (registers : Completion)
    (sp : call.regs.rsp = localBase owner - 8#64)
    (buffer : (receiveCall call).payload = (event owner).base + 56)
    (sender : (receiveCall call).sender = localBase owner + 48)
    (length : (receiveCall call).senderLength = localBase owner + 176)
    (i : Nat) (within : i < d.bytes.length) :
    (nativeReturn registers c.status (receiveMemory c call) call).mem.read
      ((event owner).base + 56 + BitVec.ofNat 64 i) = d.bytes[i].toBitVec := by
  let addr := (event owner).base + BitVec.ofNat 64 56 + BitVec.ofNat 64 i
  have cap : d.bytes.length ≤ packetCapacity := by
    have fit := c.valid
    rw [transferred] at fit
    exact fit rfl
  have inside : (event owner).Contains addr :=
    event_contains entry 56 packetCapacity (by decide) (Nat.lt_of_lt_of_le within cap)
  have apart (offset j : Nat) (fit : offset+j < 248) :
      addr ≠ localBase owner + BitVec.ofNat 64 offset + BitVec.ofNat 64 j := by
    intro eq
    apply entry.separate _ _ inside
    rw [eq, local_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (entry.regionsValid _ (by simp [ownerWrites])) (by
      change 56 + offset + j < 304
      omega)
  let data := writeBytes call.mem (receiveCall call).payload c.payloadPatches
  let peer := writeBytes data (receiveCall call).sender (c.senderPatches.map fun (j,b) => (j.val, b))
  have value : data.read addr = d.bytes[i].toBitVec := by
    unfold data
    simp only [ReceiveCompletion.payloadPatches, transferred, List.take_of_length_le cap]
    have written := zip_payload call.mem (receiveCall call).payload d.bytes 0 i within
      (by simpa only [Nat.zero_add] using (Nat.lt_of_le_of_lt cap (by decide) : d.bytes.length < 2^64))
    simpa only [addr, buffer, Nat.zero_add] using written
  have peerKept : peer.read addr = data.read addr := by
    apply patch_keeps
    intro item member
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp member
    rw [sender]
    have bound := p.1.isLt
    change p.1.val < 128 at bound
    exact apart 48 p.1.val (by omega)
  have lengthKept : (receiveMemory c call).read addr = peer.read addr := by
    change (c.senderLength.elim peer (fun n => peer.writeSize .d (receiveCall call).senderLength (n.zeroExtend 64))).read addr = _
    cases c.senderLength with
    | none => rfl
    | some n =>
      change (peer.writeN (receiveCall call).senderLength (n.zeroExtend 64) 4).read addr = _
      rw [length]
      exact writeN_outside peer _ addr _ 4 (fun j hi => apart 176 j (by omega))
  change (registers.writeHome call.regs.rsp (receiveMemory c call)).read addr = _
  rw [homeWrites_frame]
  · exact lengthKept.trans (peerKept.trans value)
  · intro j eq
    change addr = call.regs.rsp + 8#64 + BitVec.ofNat 64 j.val at eq
    rw [sp, BitVec.sub_add_cancel] at eq
    exact apart 0 j.val (by have := j.isLt; omega) (by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using eq)

end Discv5.ShellReceive.X86_64.Windows
