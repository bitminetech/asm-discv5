import Proofs.Discv5RequestMessageRISCV64BuildPayload
import Proofs.Discv5RequestMessageRISCV64InvokeFinish
import Proofs.Discv5MsgFinishRISCV64Deterministic
import Proofs.Discv5MsgFinishRISCV64Reference

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem site_not_exit {p : Placement} {s : Machine} {base : Address} {r : Region}
    (entry : Entry p s base) (member : r ∈ code base) (offset : Nat) (inside : offset < r.size) :
    r.base + BitVec.ofNat 64 offset ≠ link s := by
  intro eq
  have span := regionSpan (entry.codeValid r member) (offset := offset) (width := 1) (by omega) 0 (by decide)
  have contains : r.Contains (r.base + BitVec.ofNat 64 offset) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using span
  exact entry.linkApart.1 ⟨r, member, eq ▸ contains⟩

private theorem store_not_exit {p : Placement} {s a b : Machine} {base : Address}
    {trace : List StoreBE.RISCV64.Access} (entry : Entry p s base) (run : StoreBE.RISCV64.Retires (storeTarget base) a trace b) :
    ∀ e ∈ trace, e.pc ≠ link s := by
  induction run with
  | done => simp
  | next site member _ _ _ _ _ _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | other
    · have ⟨idx, fits, eq⟩ := List.mem_iff_getElem.mp member
      have bound : ∀ i : Fin 8, (StoreBE.RISCV64.siteAt i).offset < 24 := by decide +kernel
      exact site_not_exit (r := storeCode base) entry (by simp [code]) _ (eq ▸ bound ⟨idx, fits⟩)
    · exact ih e other

private theorem finish_not_exit {p : Placement} {s a b : Machine} {base resume : Address}
    {trace : List Access} (entry : Entry p s base) (run : MsgFinish.RISCV64.Replay (finishTarget base) resume a trace b) :
    ∀ e ∈ trace, e.pc ≠ link s := by
  induction run with
  | done => simp
  | caller site member _ _ _ _ _ _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | other
    · have h := (MsgFinish.RISCV64.geometry member).2.1
      change site.offset + 2 ≤ 152 at h
      exact site_not_exit (r := finishCode base) entry (by simp [code]) _ (by change site.offset < 152; omega)
    · exact ih e other
  | header site member _ _ _ _ _ _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | other
    · exact site_not_exit (r := headerCode base) entry (by simp [code]) _ (MsgFinish.RISCV64.header_site_bound member)
    · exact ih e other
  | copy site member _ _ _ _ _ _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | other
    · exact site_not_exit (r := copyCode base) entry (by simp [code]) _ (Copy.RISCV64.siteBound member)
    · exact ih e other

theorem direct_ethlib {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    reference (requestIdValue p s) (requestType p s) (sequence p s) (distances p s) =
      .ok (MsgFinish.reference (messageType (requestType p s)) (referencePayload p s)) := by
  by_cases ping : requestType p s = 1#8
  · have statement := typed_reference (requestIdValue p s) (requestType p s) (sequence p s) [] (by decide)
    simpa only [reference, message, referencePayload, payload, ping, if_true] using statement
  · apply typed_reference
    rw [distance_list_length]
    exact entry.distanceFits ping

def headTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  prefixTrace s base ++ [callEvent base 24] ++
    (StoreBE.RISCV64.publicTrace (storeTarget base) (source s + 1#64) 8).map storeAccess ++
    localPayloadTrace p s base ++ [event base 54, callEvent base 55]

structure SerializationTrace (p : Placement) (s : Machine) (base : Address) (events : List Access) : Prop where
  idGranted : TraceGranted p s base ((StoreBE.RISCV64.publicTrace (storeTarget base) (source s + 1#64) 8).map storeAccess)
  scalarGranted : ScalarCallsGranted p s base
  observed : ∃ child after trace, MsgFinish.RISCV64.Entry p child (finishTarget base) ∧
    MsgFinish.RISCV64.Completed (finishTarget base) child after trace ∧
    FinishObservation s child base (referencePayload p s).length ∧
    events = headTrace p s base ++ trace ++ exitTrace s base

/-- Complete native execution through the registered StoreBE, RLP scalar and
MsgFinish contracts, with exact output from the pinned DiscV5 message codec. -/
theorem bounded_ethlib_run {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (store : Equal StoreBE.RISCV64.requirements) (uint : Equal RLPUInt.RISCV64.requirements)
    (finish : Equal MsgFinish.RISCV64.requirements) :
    ∃ t events bytes, Replay base (link s) s events t ∧
      t.regs.get? .PC = some (link s) ∧ events.length ≤ 9600 ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) ∧ Frame p s t ∧
      reference (requestIdValue p s) (requestType p s) (sequence p s) (distances p s) = .ok bytes ∧
      Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) t bytes.length (destination s) = bytes ∧
      SerializationTrace p s base events := by
  obtain ⟨mid, prefixRun, prepared⟩ := encoding_prefix entry
  obtain ⟨storeChild, stored, storeTrace, storeJump, storeDone, cursor, scratchReg, requestReg, payloadReg,
      count, tag, id, canonical, storeGranted⟩ := identifier_call entry prepared store
  have ids := identifier_agrees tag id
  obtain ⟨ready, callerRun, payloadReady, cap, scalarGranted⟩ :=
    local_payload entry uint cursor scratchReg requestReg payloadReg ids
  obtain ⟨child, after, t, finishTrace, jump, finished, finishCount, exit, frame, returned, sp, saved, bytes, entered, observation⟩ :=
    invoke_finish entry payloadReady.cursor finish payloadReady.scratchReg _ payloadReady.kindReg
      _ payloadReady.fits payloadReady.endReg
  have output := temp_input payloadReady.agrees
  rw [output] at bytes
  have sizeEq := congrArg List.length bytes
  simp only [Copy.RISCV64.inputBytes_length] at sizeEq
  have storeRun := Replay.ofStore storeDone.retires (store_not_exit entry storeDone.retires)
  have finishRun := Replay.ofFinish finished.1 (finish_not_exit entry finished.1)
  have run := (((((prefixRun.raw.append storeJump.raw).append storeRun).append callerRun).append jump.raw).append finishRun).append exit.raw
  refine ⟨t, _, _, run, returned, ?_, sp, saved, frame, direct_ethlib entry, ?_, ?_⟩
  · have startLen (n : Nat) (fits : n ≤ 13) : (spillsTrace s base n fits).length = n + 1 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [spillsTrace, List.length_append, ih (by omega), List.length_cons, List.length_nil]
    have afterLen : (exitTrace s base).length = 15 := by
      simp [exitTrace, restoreTrace]
    simp only [List.length_append, List.length_map, count, prefixTrace, startLen, afterLen, List.length_cons, List.length_nil]
    omega
  · rwa [← sizeEq]
  · exact ⟨storeGranted, scalarGranted, ⟨child, after, finishTrace, entered, finished, observation, by simp only [headTrace, canonical, List.append_assoc]⟩⟩

end Discv5.RequestMessage.RISCV64
