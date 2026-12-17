import ImportedProofs.Discv5LookupStart.ARM64Nesting
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open LookupAdvance (targetByte)

abbrev DoneMapping := LookupAdvance.ARM64.DoneMapping

variable {u : State}

theorem emit_separate (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.pc .emit_done) (sitePC initial.pc 25)) (facts : QueueData l i initial u)
    (ready : ReadyDone l i d code (source initial) u.mem)
    (map : DoneMapping i.capacity u code) :
    ∀ r ∈ EmitDone.ARM64.readRegions u, ∀ q, r.Contains q →
      ¬ EmitDone.ARM64.LocalWrite u q ∧ ¬ (Action.ARM64.loan u).Contains q := by
  intro r hr q hit
  rw [(facts.areas ready).1]
  simp only [EmitDone.ARM64.readRegions,List.mem_cons] at hr
  have lift : Outside l q → ¬ EmitDone.ARM64.LocalWrite u q ∧ ¬ (native l.actions).Contains q :=
    fun h => ⟨fun st => h.1 (call.nested o st),h.2⟩
  rcases hr with rfl|rfl|codeHit
  · rw [facts.targetArea] at hit
    exact lift (target_outside o.envelope o.space o.input hit)
  · rw [facts.fieldArea] at hit
    exact lift (context_outside o.envelope o.space hit)
  · exact lift (text_outside o.envelope o.space (.inl (map.text r codeHit q hit)))

end Discv5.LookupStart.ARM64
