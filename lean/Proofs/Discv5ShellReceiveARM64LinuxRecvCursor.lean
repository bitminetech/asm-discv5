import Proofs.Discv5ShellReceiveARM64LinuxWaitPlan

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

theorem ready_receive_cursor {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 44) :
    ∃ trace, Replay s t trace [] (readyReceive socket t) ∧
      trace.length = 9 ∧ Cursor s (readyReceive socket t) receiveSlot := by
  obtain ⟨trace, steps, len, stable, pc⟩ :=
    setup_receive e start.frame start.running start.stack start.contextAddr start.position
  have capacity : Saved s (recvCapacity t) := saved_same_memory rfl start.saved
  have updated := saved_local32 capacity (off := 192) (by decide) (by decide) 128
  have keep : Saved s (recvCapacityWord t) := by
    apply saved_same_memory (safe := updated)
    change t.mem.write32 (localBase s + 192#64) 128 = t.mem.write32 (t.sp + 192#64) 128
    rw [start.stack]
  exact ⟨trace, steps, len, ⟨stable, keep, start.running, start.stack, start.contextAddr,
    start.deadlineAddr, start.eventAddr, pc⟩⟩

private theorem recv_payload_preserves_saved
    (base : Address) (m : Memory) (writes : List (UInt8 × Nat)) (a : Address)
    (away : ∀ byte ∈ writes, a ≠ base + BitVec.ofNat 64 byte.2) :
    (writes.foldl (fun m (byte, i) => m.write8 (base + BitVec.ofNat 64 i) byte.toBitVec) m).cells a =
      m.cells a := by
  induction writes generalizing m with
  | nil => rfl
  | cons byte rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    · exact Discv5.Model.NodeRemove.ARM64.write8_cell_other _ _ _ _ (away byte (by simp))
    · intro next listed
      exact away next (by simp [listed])

theorem partial_preserves_saved {capacity : Nat}
    (base : Address) (m : Memory) (writes : List (Fin capacity × UInt8)) (a : Address)
    (away : ∀ byte ∈ writes, a ≠ base + BitVec.ofNat 64 byte.1.val) :
    (writePartial m base writes).cells a = m.cells a := by
  induction writes generalizing m with
  | nil => rfl
  | cons byte rest ih =>
    change (writePartial (m.write8 (base + BitVec.ofNat 64 byte.1.val) byte.2.toBitVec)
      base rest).cells a = _
    rw [ih _ (fun next listed => away next (by simp [listed]))]
    exact Discv5.Model.NodeRemove.ARM64.write8_cell_other _ _ _ _ (away byte (by simp))

theorem after_recv_saved {table socket deadline s t} (e : Entry table socket deadline s)
    (saved : Saved s t) (buffer : t.readReg64 .x1 = (eventStorage s).base + (56 : Address))
    (sender : t.readReg64 (.gpr 4) = localBase s + (64 : Address))
    (lengthWord : t.readReg64 (.gpr 5) = localBase s + (192 : Address))
    (completion : ReceiveCompletion) :
    Saved s (returnFromTrap t completion.result (completion.memory t)) := by
  apply saved_after saved
  intro i fit
  let a := localBase s + BitVec.ofNat 64 i
  have dataIsOutside (j : Nat) (inside : j < packetCapacity) :
      a ≠ (eventStorage s).base + (56 : Address) + BitVec.ofNat 64 j := by
    intro same
    apply saved_event_addr e i fit
    change (eventStorage s).Contains a
    rw [same]
    exact offset_span (e.regions (eventStorage s) (by simp [writableRegions]))
      (off := 56) (width := packetCapacity) (by change 56 + 1280 ≤ 1336; decide) j inside
  have senderIsOutside (j : Fin senderCapacity) :
      a ≠ localBase s + (64 : Address) + BitVec.ofNat 64 j.val := by
    intro same
    exact saved_not_scratch (off := 64) (width := senderCapacity) fit (by decide) (by decide)
      ⟨j.val, j.isLt, same⟩
  unfold returnFromTrap ReceiveCompletion.memory
  simp only [State.advancePC, State.setMem, State.writeReg64, buffer, sender, lengthWord]
  cases returned : completion.senderLength
  all_goals
    simp only [Option.elim]
    try rw [Discv5.ENREndpoint.ARM64.write32_bytes, Discv5.Copy.ARM64.writeBytes_outside]
  all_goals
    first
    | exact saved_not_scratch (off := 192) (width := 4) fit (by decide) (by decide)
    | rw [partial_preserves_saved]
      · cases completion.reply with
        | transferred packet =>
          apply recv_payload_preserves_saved
          intro byte listed
          apply dataIsOutside
          obtain ⟨value, j⟩ := byte
          have found := List.mk_mem_zipIdx_iff_getElem?.mp listed
          have fits : j < (packet.bytes.take packetCapacity).length := (List.getElem?_eq_some_iff.mp found).1
          exact Nat.lt_of_lt_of_le fits (List.length_take_le _ _)
        | oversized => rfl
        | failed errno writes =>
          apply partial_preserves_saved
          intro byte _
          exact dataIsOutside byte.1.val byte.1.isLt
      · intro byte _
        exact senderIsOutside byte.1

end Discv5.ShellReceive.ARM64.Linux
