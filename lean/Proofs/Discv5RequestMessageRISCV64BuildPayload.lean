import Proofs.Discv5RequestMessageRISCV64FindnodeEnd
import Proofs.Discv5RequestMessageRISCV64Ping

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096

def referencePayload (p : Placement) (s : Machine) : List (BitVec 8) :=
  payload (requestIdValue p s) (requestType p s) (sequence p s) (distances p s)

structure PayloadReady (p : Placement) (s t : Machine) (base : Address) : Prop where
  cursor : Cursor p s base 54 t
  scratchReg : t.regs.get? .x26 = some (scratch s)
  kindReg : t.regs.get? .x11 = some (messageType (requestType p s))
  endReg : t.regs.get? .x12 = some (source s + BitVec.ofNat 64 (referencePayload p s).length)
  agrees : TempAgrees p s t 0 (referencePayload p s)
  fits : (referencePayload p s).length ≤ 37

def localPayloadTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  dispatchTrace s base ++
    if requestType p s = 1#8 then
      (pingArgumentsTrace p s base ++ [callEvent base 32]) ++
        (uintTrace (uintTarget base) (source s + 9#64) (sequence p s)).map uintAccess ++
        [event base 33, event base 34, event base 35]
    else
      [event base 36, event base 37, event base 38] ++ distanceLoopTrace p s base 0 (distanceCount p s) ++
        [event base 49, event base 50, event base 51 (source s + 9#64), event base 52, event base 53]

def ScalarCallsGranted (p : Placement) (s : Machine) (base : Address) : Prop :=
  if requestType p s = 1#8 then
    TraceGranted p s base ((uintTrace (uintTarget base) (source s + 9#64) (sequence p s)).map uintAccess)
  else ∀ n < distanceCount p s, TraceGranted p s base (distanceScalarTrace p s base n)

theorem local_payload {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (checked : Equal RLPUInt.RISCV64.requirements)
    (cursor : Cursor p initial base 25 s) (scratchReg : s.regs.get? .x26 = some (scratch initial))
    (requestReg : s.regs.get? .x9 = some (request initial))
    (payloadReg : s.regs.get? .x18 = some (source initial))
    (prefixBytes : TempAgrees p initial s 0 (idBytes p initial)) :
    ∃ t, Replay base (link initial) s (localPayloadTrace p initial base) t ∧ PayloadReady p initial t base ∧
      (localPayloadTrace p initial base).length ≤ 266 ∧ ScalarCallsGranted p initial base := by
  obtain ⟨branch, settle, branchCursor, scratchKnown, req, pointer, mem⟩ :=
    dispatch entry cursor scratchReg requestReg payloadReg
  have identifier := prefixBytes.memory mem
  by_cases ping : requestType p initial = 1#8
  · have typed : requestType p initial = (1 : BitVec 8) := ping
    simp only [armStart, ping, if_true] at branchCursor
    obtain ⟨a, child, after, t, calls, args, encoded, tail, c54, scratchEnd, typeEnd, endPtr, memory, unchanged, cost, canonical, scalarGranted⟩ :=
      ping_payload entry branchCursor checked scratchKnown pointer
    have pending := (settle.raw.append args.raw).append (Replay.ofUInt encoded.1 (uint_not_exit entry encoded.1))
    have full := pending.append tail.raw
    let data := RLPUInt.ethlibReference (sequence p initial)
    have len : data.length ≤ 9 := by
      unfold data
      rw [RLPUInt.ethlibReference_eq]
      exact RLPUInt.reference_bound _
    have fit : (idBytes p initial ++ data).length ≤ 37 := by
      rw [List.length_append, idBytes_length]
      omega
    have same : referencePayload p initial = idBytes p initial ++ data := by
      simp only [referencePayload, payload, idBytes, StoreBE.ethlibEncode, if_pos typed, data]
    refine ⟨t, ?_, ⟨c54, scratchEnd, ?_, ?_, ?_, same.symm ▸ fit⟩, ?_, ?_⟩
    · simpa only [localPayloadTrace, ping, if_true, canonical, List.append_assoc] using full
    · simpa only [messageType, if_pos typed] using typeEnd
    · rw [same, List.length_append, idBytes_length]
      exact endPtr
    · rw [same]
      apply temp_append entry (idBytes p initial) data (s := a) (identifier.memory unchanged)
      · simpa only [List.length_append, Nat.zero_add] using fit
      · simpa only [idBytes_length, Nat.zero_add] using memory
    · rw [canonical] at cost
      simp only [localPayloadTrace, ping, if_true, List.length_append, List.length_map, dispatchTrace,
        pingArgumentsTrace, List.length_cons, List.length_nil]
      omega
    · simpa only [ScalarCallsGranted, ping, if_true] using scalarGranted
  · have typed : requestType p initial ≠ (1 : BitVec 8) := ping
    simp only [armStart, ping, if_false] at branchCursor
    have small := entry.distanceFits ping
    obtain ⟨start, started, scan, memStart⟩ := findnode_start entry branchCursor scratchKnown req pointer
    have noneYet : TempAgrees p initial start 10 (distanceBodySoFar p initial 0) := fun i => Fin.elim0 i
    obtain ⟨done, loop, doneScan, body, id, cost, scalarGranted⟩ :=
      findnode_loop entry checked scan small (distanceCount p initial) (Nat.zero_add _) noneYet (identifier.memory memStart)
    obtain ⟨t, exitLoop, c54, scratchEnd, typeEnd, outReg, agrees⟩ := findnode_finish entry doneScan small body id
    have same : referencePayload p initial = idBytes p initial ++ distancesPayload p initial := by
      simp only [referencePayload, payload, idBytes, StoreBE.ethlibEncode, distancesPayload, if_neg typed]
    have fit : (referencePayload p initial).length ≤ 37 := by
      rw [same, List.length_append, idBytes_length]
      have bound := distance_payload_bound (distances p initial)
      rw [distance_list_length] at bound
      simp only [distancesPayload, List.length_cons]
      omega
    refine ⟨t, ?_,
      ⟨c54, scratchEnd, ?_, ?_, same.symm ▸ agrees, fit⟩, ?_, ?_⟩
    · simpa only [localPayloadTrace, ping, if_false, List.append_assoc] using
        (((settle.raw.append started.raw).append loop).append exitLoop.raw)
    · simpa only [messageType, if_neg typed] using typeEnd
    · rw [same]
      exact outReg
    · simp only [localPayloadTrace, ping, if_false, List.length_append, dispatchTrace, List.length_cons, List.length_nil]
      omega
    · simp only [ScalarCallsGranted, ping, if_false]
      exact fun n h => scalarGranted n (Nat.zero_le _) h

end Discv5.RequestMessage.RISCV64
