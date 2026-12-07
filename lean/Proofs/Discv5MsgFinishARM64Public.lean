import Proofs.Discv5MsgFinishARM64Reference
import Proofs.Discv5RLPHeader

namespace Discv5.MsgFinish.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (setupTrace saveTrace)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

theorem public_trace {s t : State} (pin : SamePublic s t) : fullTrace s = fullTrace t := by
  have dst : destination s = destination t := congrArg (· + BitVec.ofNat 64 messageOffset) pin.scratch
  have src : source s = source t := congrArg (· + BitVec.ofNat 64 payloadOffset) pin.scratch
  simp only [fullTrace, prepareTrace, setupTrace, saveTrace, Discv5.Bucket.ARM64.stack,
    headerTrace, copyTrace, payloadStart, countTrace, finishTrace, restoreTrace, restoreEvent,
    headerAddress, typeAddress, stack, pin.pc, pin.sp, pin.length, dst, src]

theorem public_output {s t : State} (pin : SamePublic s t)
    (kindPublic : (kind s).truncate 8 = (kind t).truncate 8) (payloadPublic : readPayload s = readPayload t) :
    destination s = destination t ∧ (output s).size = (output t).size ∧ encoded s = encoded t := by
  refine ⟨congrArg (· + BitVec.ofNat 64 messageOffset) pin.scratch, ?_, ?_⟩
  · simp only [output, pin.length]
  · unfold encoded reference body
    rw [kindPublic, payloadPublic]

private theorem applies_outside (m : Memory) (changes : List (Address × BitVec 8)) (a : Address)
    (apart : ∀ w ∈ changes, a ≠ w.1) :
    (applyWrites m changes).cells a = m.cells a := by
  induction changes generalizing m with
  | nil => rfl
  | cons pair tail ih =>
    simp only [applyWrites, List.foldl_cons]
    change (applyWrites (m.write8 pair.1 pair.2) tail).cells a = m.cells a
    rw [ih _ (fun w h => apart w (List.mem_cons_of_mem _ h))]
    simp only [Memory.write8, if_neg (apart pair List.mem_cons_self)]

theorem peer_input {s : State} (entry : Entry s) {changes : List (Address × BitVec 8)}
    (peer : PeerWrites s changes) :
    let u := s.setMem (applyWrites s.mem changes)
    SamePublic s u ∧ (kind s).truncate 8 = (kind u).truncate 8 ∧ readPayload s = readPayload u := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  apply readBytes_cells
  intro a hit
  have live : (input s).Contains a := within_implies_contains (input_valid entry) hit
  exact (applies_outside s.mem changes a (fun w listed eq =>
    peer w listed (.inr (.inl (eq ▸ live))))).symm

private theorem loop_count (base p : Address) (n : Nat) (v : Address) :
    (RLPHeader.ARM64.loopTrace base p v n).length = 4 * n + 1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [RLPHeader.ARM64.loopTrace, List.length_append, List.length_cons,
      RLPHeader.ARM64.noWrite, List.length_map, List.length_nil, ih]
    omega

theorem trace_bound {s : State} (entry : Entry s) : (fullTrace s).length ≤ 6500 := by
  have h : (headerTrace s).length ≤ 45 := by
    unfold headerTrace
    dsimp only
    split
    · simp [RLPHeader.ARM64.noWrite]
    · have width := RLPHeader.lengthBytes_bound (length s)
      simp only [List.length_append, List.length_map, RLPHeader.ARM64.noWrite, List.length_cons,
        List.length_nil, loop_count]
      omega
  have n : (length s).toNat ≤ 1280 := by
    have cap := output_capacity entry
    change 24 + 1 + (header (length s)).length + (length s).toNat ≤ 1304 at cap
    omega
  have copyLen := Copy.ARM64.callTrace_length (copyTarget s.pc) (payloadStart s) (source s) (length s).toNat
  have late : (copyTrace s).length ≤ 5 * (length s).toNat + 4 := by
    unfold copyTrace
    rw [List.length_map, copyLen]
    omega
  have f : (prepareTrace s).length = 23 := rfl
  have e : (finishTrace s).length = 7 := rfl
  simp only [fullTrace, List.length_append, List.length_cons, List.length_nil, countTrace, f, e]
  omega

end Discv5.MsgFinish.ARM64
