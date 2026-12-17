import ImportedProofs.Discv5RequestEnd.ARM64FailureRule
namespace Discv5.RequestEnd.ARM64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

theorem respond_rule (o : Start l i book d code initial)
    (w : Inv l i book d code initial (.respond n) s)
    (guard : Guard initial s)
    (grant : s.mem.canWrite ((Reference.CandidateFind.slotAddress i.lookupBase n)+104) 8 = true) :
    Total (Step c) (Audit c) (.body (.respond n)) s (Inv l i book d code initial (.advance (some n))) := by
  obtain ⟨h,arg,purpose,active,hit,⟨r,data⟩,prior⟩ := w
  let j : Fin 16 := ⟨n,candidate_fit (data.layout.valid purpose active) hit⟩
  have address : (LookupAdvance.candidateArea l i.lookup.lookup j).base =
      Reference.CandidateFind.slotAddress i.lookupBase n := by
    rw [LookupAdvance.candidate_address,data.layout.lookup]
  rw [← address] at arg grant
  obtain ⟨path,pins,written,ready⟩ := respond_run o h arg data purpose active guard grant
  have trace : localTrace initial l i (.respond n) =
      selectTrace initial.pc ++ answerTrace initial.pc (LookupAdvance.candidateArea l i.lookup.lookup j).base := by
    rw [address]; rfl
  refine local_step ?_ (by intro h; cases h) ⟨pins,purpose,active,hit,ready,prior.append written⟩
  rw [trace]
  exact path

end Discv5.RequestEnd.ARM64
