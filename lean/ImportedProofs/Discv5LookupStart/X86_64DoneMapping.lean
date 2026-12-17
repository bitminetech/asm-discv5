import ImportedProofs.Discv5LookupStart.X86_64Nesting
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open LookupAdvance (targetByte)

abbrev DoneMapping := LookupAdvance.X86_64.DoneMapping

variable {u : Cpu} {auth : EmitDone.X86_64.Grants}

theorem emit_separate (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.rip .emit_done) (sitePC initial.rip 21)) (facts : QueueData l i initial u)
    (ready : ReadyDone l i d code (source initial) (byteView u.mem))
    (map : DoneMapping auth u code) :
    ∀ r ∈ EmitDone.X86_64.readRegions u, ∀ q, r.Contains q →
      ¬ EmitDone.X86_64.LocalWrite u q ∧ ¬ (Action.X86_64.loan u).Contains q := by
  intro r hr q hit
  rw [(facts.areas ready).1]
  simp only [EmitDone.X86_64.readRegions,List.mem_cons] at hr
  have lift : Outside l q → ¬ EmitDone.X86_64.LocalWrite u q ∧ ¬ (native l.actions).Contains q :=
    fun h => ⟨fun st => h.1 (call.nested o st),h.2⟩
  rcases hr with rfl|rfl|rfl|codeHit
  · rw [facts.targetArea] at hit
    exact lift (target_outside o.envelope o.space o.input hit)
  · exact call.link_outside o hit
  · rw [facts.fieldArea] at hit
    exact lift (context_outside o.envelope o.space hit)
  · exact lift (text_outside o.envelope o.space (.inl (map.text r codeHit q hit)))

end Discv5.LookupStart.X86_64
