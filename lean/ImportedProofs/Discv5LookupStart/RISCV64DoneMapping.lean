import ImportedProofs.Discv5LookupStart.RISCV64Nesting
noncomputable section

namespace Discv5.LookupStart.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open LookupAdvance (targetByte)

abbrev DoneMapping := LookupAdvance.RISCV64.DoneMapping

variable {u : Machine}

theorem emit_separate (o : Start p base l i book d code initial)
    (call : Handoff p l code s u (childPC base .emit_done) (sitePC base 30)) (facts : QueueData p l i initial u)
    (ready : ReadyDone l i d code (source initial) (ramView p u))
    (map : DoneMapping p u (childPC base .emit_done) code) :
    ∀ q, EmitDone.RISCV64.TextLoan (childPC base .emit_done) q ∨ EmitDone.RISCV64.ReadOnly u q →
      ¬ EmitDone.RISCV64.PrivateStack u q ∧ ¬ (Action.RISCV64.bufferLoan p u).Contains q := by
  intro q hit
  rw [(facts.areas ready).1]
  have lift : Outside l q → ¬ EmitDone.RISCV64.PrivateStack u q ∧ ¬ (native l.actions).Contains q :=
    fun h => ⟨fun st => h.1 (call.nested o st),h.2⟩
  rcases hit with text|field|peer
  · exact lift (text_outside o.envelope o.space (.inl (map.text q text)))
  · rw [facts.fieldArea] at field
    exact lift (context_outside o.envelope o.space field)
  · rw [facts.targetArea] at peer
    exact lift (target_outside o.envelope o.space o.input peer)

end Discv5.LookupStart.RISCV64
