import Proofs.Discv5RequestMessageRISCV64CallerAccess
import Proofs.Discv5RequestMessageRISCV64Run

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

private theorem finish_pc {p : Placement} {s a b : Machine} {base resume : Address}
    {trace : List Access} (entry : Entry p s base)
    (run : MsgFinish.RISCV64.Replay (finishTarget base) resume a trace b) :
    ∀ e ∈ trace, inRegion (code base) e.pc := by
  have cover {r : Region} (listed : r ∈ code base) {off : Nat} (fits : off < r.size) :
      inRegion (code base) (r.base + BitVec.ofNat 64 off) := by
    have host := regionSpan (entry.codeValid r listed) (offset := off) (width := 1) (by omega) 0 (by decide)
    exact ⟨r, listed, by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using host⟩
  induction run with
  | done => simp
  | caller site member _ _ _ _ _ _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | other
    · have h := (MsgFinish.RISCV64.geometry member).2.1
      change site.offset + 2 ≤ 152 at h
      exact cover (r := finishCode base) (by simp [code]) (by change site.offset < 152; omega)
    · exact ih e other
  | header site member _ _ _ _ _ _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | other
    · exact cover (r := headerCode base) (by simp [code]) (MsgFinish.RISCV64.header_site_bound member)
    · exact ih e other
  | copy site member _ _ _ _ _ _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | other
    · exact cover (r := copyCode base) (by simp [code]) (Copy.RISCV64.siteBound member)
    · exact ih e other

private theorem payload_length_bound {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : (referencePayload p s).length ≤ 37 := by
  by_cases ping : requestType p s = (1 : BitVec 8)
  · simp only [referencePayload, payload, if_pos ping, List.length_append]
    change (idBytes p s).length + (RLPUInt.ethlibReference (sequence p s)).length ≤ 37
    rw [idBytes_length, RLPUInt.ethlibReference_eq]
    have seq := RLPUInt.reference_bound (sequence p s)
    omega
  · have small := entry.distanceFits ping
    have distance := distance_payload_bound (distances p s)
    rw [distance_list_length] at distance
    simp only [referencePayload, payload, if_neg ping, List.length_append]
    change (idBytes p s).length + (distancesPayload p s).length ≤ 37
    simp only [idBytes_length, distancesPayload, List.length_cons]
    omega

private theorem finish_accesses_granted {p : Placement} {initial child after : Machine} {base : Address}
    {trace : List Access} (entry : Entry p initial base)
    (checked : Equal MsgFinish.RISCV64.requirements)
    (entered : MsgFinish.RISCV64.Entry p child (finishTarget base))
    (run : MsgFinish.RISCV64.Completed (finishTarget base) child after trace)
    (obs : FinishObservation initial child base (referencePayload p initial).length) :
    TraceGranted p initial base trace := by
  have size := payload_length_bound entry
  have lengthNat : (MsgFinish.RISCV64.length child).toNat = (referencePayload p initial).length := by
    rw [obs.length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have src : MsgFinish.RISCV64.source child = source initial :=
    congrArg (fun x => x + BitVec.ofNat 64 MsgFinish.payloadOffset) obs.scratch
  have dst : MsgFinish.RISCV64.destination child = destination initial :=
    congrArg (fun x => x + BitVec.ofNat 64 MsgFinish.messageOffset) obs.scratch
  have stackHit : MsgFinish.RISCV64.stack child = nested initial := by
    unfold MsgFinish.RISCV64.stack
    rw [obs.stack]
    apply congrArg (fun a => (⟨a, 112⟩ : Region))
    change stackPointer initial - 112#64 - 112#64 = stackPointer initial - 224#64
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have sourceHit {a : Address} (hit : (MsgFinish.RISCV64.input child).Contains a) : (temporary initial).Contains a := by
    change (MsgFinish.RISCV64.source child).toNat ≤ a.toNat ∧
      a.toNat < (MsgFinish.RISCV64.source child).toNat + (MsgFinish.RISCV64.length child).toNat at hit
    rw [src, lengthNat] at hit
    exact ⟨hit.1, by have := hit.2; change a.toNat < (source initial).toNat + 37; omega⟩
  have outputHit {a : Address} (hit : (MsgFinish.RISCV64.output child).Contains a) : (output initial).Contains a := by
    have width := finish_header_one _ (lengthNat.symm ▸ size)
    change (MsgFinish.RISCV64.destination child).toNat ≤ a.toNat ∧
      a.toNat < (MsgFinish.RISCV64.destination child).toNat + (24 + 1 + (MsgFinish.header (MsgFinish.RISCV64.length child)).length + (MsgFinish.RISCV64.length child).toNat) at hit
    rw [dst, width, lengthNat] at hit
    exact ⟨hit.1, by have := hit.2; change a.toNat < (destination initial).toNat + 1304; omega⟩
  have liveCode (a : Address) (inside : MsgFinish.RISCV64.InputCode (finishTarget base) a) :
      inRegion (code base) a := by
    rcases inside with x | x | x
    · exact ⟨finishCode base, by simp [code], x⟩
    · exact ⟨headerCode base, by simp [code], x⟩
    · exact ⟨copyCode base, by simp [code], x⟩
  obtain ⟨granted, _, _⟩ := checked.memorySafety p child (finishTarget base) after trace entered run
  intro event member
  obtain ⟨fetch, read, write⟩ := granted event member
  refine ⟨finish_pc entry run.1 event member, ?_, ?_, ?_⟩
  · intro f seen i fit
    exact exec_granted entry (liveCode _ ((fetch f seen).2 i fit).1)
  · intro addr width action i fit
    obtain ⟨either, readable⟩ := read addr width action i fit
    have ownedHere : inRegion (owned initial) (addr + BitVec.ofNat 64 i) := by
      rcases either with input | spill
      · exact ⟨temporary initial, by simp [owned], sourceHit input⟩
      · exact ⟨nested initial, by simp [owned], stackHit ▸ spill⟩
    obtain ⟨r, listed, within⟩ := ownedHere
    exact ⟨⟨r, List.mem_append_right _ listed, within⟩, readable, entry.platform.ownedOrdinary _ ⟨r, listed, within⟩⟩
  · intro addr width action i fit
    rcases (write addr width action i fit).1 with output | spill
    · exact work_granted entry ⟨Discv5.RequestMessage.RISCV64.output initial, by simp [owned], outputHit output⟩
    · exact work_granted entry ⟨nested initial, by simp [owned], stackHit ▸ spill⟩

theorem serialization_granted {p : Placement} {s : Machine} {base : Address} {events : List Access}
    (entry : Entry p s base) (checked : Equal MsgFinish.RISCV64.requirements)
    (trace : SerializationTrace p s base events) : TraceGranted p s base events := by
  obtain ⟨child, after, obs, childEntry, complete, observation, rfl⟩ := trace.observed
  have call24 : TraceGranted p s base [callEvent base 24] := by
    intro ev seen
    have eq := List.mem_singleton.mp seen
    subst ev
    exact event_granted entry 24 trivial
  have call55 : TraceGranted p s base [event base 54, callEvent base 55] := by
    intro ev seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact event_granted entry 54 trivial
    · exact event_granted entry 55 trivial
  have beginTrace : TraceGranted p s base (headTrace p s base) :=
    ((((prefix_granted entry).append call24).append trace.idGranted).append (local_granted entry trace.scalarGranted)).append call55
  exact (beginTrace.append (finish_accesses_granted entry checked childEntry complete observation)).append (exit_granted entry)

end Discv5.RequestMessage.RISCV64
