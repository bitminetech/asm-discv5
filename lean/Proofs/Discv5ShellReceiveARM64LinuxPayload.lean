import Proofs.Discv5ShellReceiveARM64LinuxEvent

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def writePayload (m : Memory) (base : Address) (bytes : List UInt8) : Memory :=
  bytes.zipIdx.foldl (fun mem (byte, i) => mem.write8 (base + BitVec.ofNat 64 i) byte.toBitVec) m

private theorem zipPayload (m : Memory) (base : Address) (bytes : List UInt8) (offset : Nat) :
    (bytes.zipIdx offset).foldl (fun mem (byte, i) => mem.write8 (base + BitVec.ofNat 64 i) byte.toBitVec) m =
      m.writeBytes (base + BitVec.ofNat 64 offset) (bytes.map UInt8.toBitVec) := by
  induction bytes generalizing m offset with
  | nil => rfl
  | cons byte tail ih =>
    rw [List.zipIdx_cons]
    simp only [List.foldl_cons, List.map_cons, Memory.writeBytes, ih]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem payload_written (m : Memory) (base : Address) (bytes : List UInt8) :
    writePayload m base bytes = m.writeBytes base (bytes.map UInt8.toBitVec) := by
  unfold writePayload
  rw [zipPayload]
  simp only [BitVec.add_zero]

private theorem read_byte_at (m : Memory) (base : Address) (n i : Nat) (fit : i < n) :
    (Discv5.Copy.ARM64.readBytes m base n)[i]? = some (m.read8 (base + BitVec.ofNat 64 i)) := by
  induction n generalizing i base with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [Discv5.Copy.ARM64.readBytes]
    | succ i =>
      change (Discv5.Copy.ARM64.readBytes m (base + 1#64) n)[i]? = _
      rw [ih (base + 1#64) i (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

theorem payload_value (m : Memory) (base : Address) (bytes : List UInt8)
    (room : bytes.length ≤ 2^64) (i : Fin bytes.length) :
    (writePayload m base bytes).read8 (base + BitVec.ofNat 64 i.val) = bytes[i].toBitVec := by
  rw [payload_written]
  let data := bytes.map UInt8.toBitVec
  have size : data.length = bytes.length := List.length_map ..
  have got := Discv5.Copy.ARM64.read_written m base data (by rwa [size])
  have position : i.val < data.length := by rw [size]; exact i.isLt
  have term := read_byte_at (m.writeBytes base data) base data.length i.val position
  rw [got, List.getElem?_eq_getElem position, List.getElem_map] at term
  exact (Option.some.inj term).symm

theorem received_payload {table socket deadline s t} (e : Entry table socket deadline s)
    (c : ReceiveCompletion) (dg : Datagram) (success : c.reply = .transferred dg)
    (buffer : t.readReg64 .x1 = (eventStorage s).base + (56 : Address))
    (sender : t.readReg64 (.gpr 4) = localBase s + (64 : Address))
    (lengthWord : t.readReg64 (.gpr 5) = localBase s + (192 : Address))
    (i : Fin (dg.bytes.take packetCapacity).length) :
    (c.memory t).read8 (padAddress s (56 + i.val)) = (dg.bytes.take packetCapacity)[i].toBitVec := by
  let bytes := dg.bytes.take packetCapacity
  let addr := padAddress s (56 + i.val)
  have room := List.length_take_le packetCapacity dg.bytes
  have atData : addr = (eventStorage s).base + (56 : Address) + BitVec.ofNat 64 i.val := by
    unfold addr padAddress
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 56 = (56 : Address) from rfl, ← BitVec.ofNat_add]
  have owned : (eventStorage s).Contains addr := by
    rw [atData]
    exact offset_span (e.regions (eventStorage s) (by simp [writableRegions])) (off := 56)
      (width := packetCapacity) (by change 56 + 1280 ≤ 1336; decide) i.val (Nat.lt_of_lt_of_le i.isLt room)
  have notFrame : ¬ (frame s).Contains addr :=
    fun hit => e.outputApart _ hit owned
  have scratchOutside (off width : Nat) (fit : off + width ≤ 224) :
      ¬ Discv5.ShellSockaddr.ARM64.Within (localBase s + BitVec.ofNat 64 off) width addr := by
    intro ⟨j, inside, loc⟩
    apply notFrame
    rw [loc]
    exact local_span e fit j inside
  let payload := writePayload t.mem (t.readReg64 .x1) bytes
  let senderMem := writePartial payload (t.readReg64 (.gpr 4)) c.senderBytes
  have senderSafe : senderMem.cells addr = payload.cells addr := by
    apply partial_preserves_saved
    intro cell listed hit
    rw [sender] at hit
    exact scratchOutside 64 senderCapacity (by decide) ⟨cell.1.val, cell.1.isLt, hit⟩
  have cells : (c.memory t).cells addr = payload.cells addr := by
    unfold ReceiveCompletion.memory
    rw [success]
    change (c.senderLength.elim senderMem (fun n => senderMem.write32 (t.readReg64 (.gpr 5)) n)).cells addr = _
    cases written : c.senderLength with
    | none => exact senderSafe
    | some n =>
      change (senderMem.write32 (t.readReg64 (.gpr 5)) n).cells addr = _
      rw [lengthWord, Discv5.ENREndpoint.ARM64.write32_bytes, Discv5.Copy.ARM64.writeBytes_outside]
      · exact senderSafe
      · exact scratchOutside 192 4 (by decide)
  change (c.memory t).read8 addr = _
  unfold Memory.read8
  rw [cells]
  change payload.read8 addr = _
  rw [atData, ← buffer]
  exact payload_value t.mem _ bytes (Nat.le_trans room (by decide)) i

end Discv5.ShellReceive.ARM64.Linux
