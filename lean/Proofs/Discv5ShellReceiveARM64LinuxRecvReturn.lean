import Proofs.Discv5ShellReceiveARM64LinuxRecvPrep

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

private theorem frame_write8 {s t : State} (stable : Frame s t) (addr : Address) (value : BitVec 8)
    (own : Writable s addr) : Frame s (t.setMem (t.mem.write8 addr value)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a outside
    have different : a ≠ addr := fun equal => outside (equal.symm ▸ own)
    exact (Discv5.Model.NodeRemove.ARM64.write8_cell_other _ _ _ _ different).trans (stable.1 a outside)
  · intro a
    exact (Discv5.StoreBE.ARM64.write8_perm _ _ _ _).trans (stable.2.1 a)
  · intro a n grant
    exact Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ (stable.2.2 a n grant)

private theorem frame_payload {s t : State} (stable : Frame s t) (base : Address)
    (writes : List (UInt8 × Nat))
    (owned : ∀ byte ∈ writes, Writable s (base + BitVec.ofNat 64 byte.2)) :
    Frame s (t.setMem (writes.foldl
      (fun m (byte, i) => m.write8 (base + BitVec.ofNat 64 i) byte.toBitVec) t.mem)) := by
  induction writes generalizing t with
  | nil => exact stable
  | cons head tail ih =>
    have first := frame_write8 stable (base + BitVec.ofNat 64 head.2) head.1.toBitVec (owned head (by simp))
    have rest := ih first (fun byte listed => owned byte (by simp [listed]))
    exact frame_same_memory (by rfl) rest

private theorem frame_partial {capacity : Nat} {s t : State} (stable : Frame s t) (base : Address)
    (writes : List (Fin capacity × UInt8))
    (owned : ∀ byte ∈ writes, Writable s (base + BitVec.ofNat 64 byte.1.val)) :
    Frame s (t.setMem (writePartial t.mem base writes)) := by
  induction writes generalizing t with
  | nil => exact stable
  | cons head tail ih =>
    have first := frame_write8 stable (base + BitVec.ofNat 64 head.1.val) head.2.toBitVec (owned head (by simp))
    have rest := ih first (fun byte listed => owned byte (by simp [listed]))
    exact frame_same_memory (by rfl) rest

theorem receive_return_frame {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (buffer : t.readReg64 .x1 = (eventStorage s).base + (56 : Address))
    (sender : t.readReg64 (.gpr 4) = localBase s + (64 : Address))
    (senderLength : t.readReg64 (.gpr 5) = localBase s + (192 : Address))
    (completion : ReceiveCompletion) :
    Frame s (returnFromTrap t completion.result (completion.memory t)) := by
  let payload := match completion.reply with
    | .transferred data => ((data.bytes.take packetCapacity).zipIdx).foldl
        (fun (m : Memory) (byte, i) => m.write8 (t.readReg64 .x1 + BitVec.ofNat 64 i) (UInt8.toBitVec byte)) t.mem
    | .oversized _ => t.mem
    | .failed _ writes => writePartial t.mem (t.readReg64 .x1) writes
  have eventRange (i : Nat) (fit : i < packetCapacity) :
      Writable s (t.readReg64 .x1 + BitVec.ofNat 64 i) := by
    rw [buffer]
    exact ⟨eventStorage s, by simp [writableRegions],
      offset_span (e.regions (eventStorage s) (by simp [writableRegions]))
        (off := 56) (width := packetCapacity) (by change 56 + 1280 ≤ 1336; decide) i fit⟩
  have payloadFrame : Frame s (t.setMem payload) := by
    unfold payload
    cases reply : completion.reply with
    | transferred data =>
      apply frame_payload stable
      rintro ⟨byte, i⟩ member
      have found := List.mk_mem_zipIdx_iff_getElem?.mp member
      have fits : i < (data.bytes.take packetCapacity).length := (List.getElem?_eq_some_iff.mp found).1
      exact eventRange i (Nat.lt_of_lt_of_le fits (List.length_take_le _ _))
    | oversized data => exact stable
    | failed errno writes =>
      exact frame_partial stable _ writes (fun cell _ => eventRange cell.1.val cell.1.isLt)
  let senderMemory := writePartial payload (t.readReg64 (.gpr 4)) completion.senderBytes
  have senderFrame : Frame s (t.setMem senderMemory) := by
    apply frame_same_memory (t := (t.setMem payload).setMem senderMemory) rfl
    apply frame_partial (s := s) (t := t.setMem payload) payloadFrame
    intro cell _
    rw [sender]
    exact ⟨frame s, by simp [writableRegions],
      local_span e (off := 64) (width := senderCapacity) (by decide) cell.1.val cell.1.isLt⟩
  cases wroteLength : completion.senderLength with
  | none =>
    have memory : (t.setMem senderMemory).mem = (returnFromTrap t completion.result (completion.memory t)).mem := by
      dsimp only [returnFromTrap, State.setMem, State.writeReg64, State.advancePC]
      unfold ReceiveCompletion.memory
      rw [wroteLength]
      rfl
    exact frame_same_memory memory senderFrame
  | some len =>
    let result := (t.setMem senderMemory).setMem (senderMemory.write32 (t.readReg64 (.gpr 5)) len)
    have framed : Frame s result := frame_write32 (s := s) (t := t.setMem senderMemory) senderFrame _ len (by
      intro i fit
      rw [senderLength]
      exact ⟨frame s, by simp [writableRegions], local_span e (off := 192) (width := 4) (by decide) i fit⟩)
    have memory : result.mem = (returnFromTrap t completion.result (completion.memory t)).mem := by
      dsimp only [result, returnFromTrap, State.setMem, State.writeReg64, State.advancePC]
      unfold ReceiveCompletion.memory
      rw [wroteLength]
      rfl
    exact frame_same_memory memory framed

end Discv5.ShellReceive.ARM64.Linux
