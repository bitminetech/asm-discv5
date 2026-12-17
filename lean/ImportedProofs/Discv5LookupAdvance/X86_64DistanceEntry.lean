import ImportedProofs.Discv5LookupAdvance.X86_64Mapping
namespace Discv5.LookupAdvance.X86_64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

theorem distance_entry {u : Cpu} {auth : LookupDistances.X86_64.Authority} (o : Start l i peers d code initial)
    (parent : Focus l i code initial j progress (sitePC initial.rip 40) s)
    (call : Handoff l code s u (childPC initial.rip .lookup_distances) (sitePC initial.rip 43))
    (arg : DistanceInput l i j u) (map : DistanceMapping auth u code) :
    LookupDistances.X86_64.Entry auth u := by
  obtain ⟨whereSP,low,alignment⟩ := call.bounds o
  obtain ⟨left,right,addresses⟩ := arg.areas o.space.valid
  have stackEq := call.distance_stack o
  have noText : ∀ q, code q → ¬ (LookupDistances.X86_64.stack u).Contains q := by
    rw [stackEq]
    exact fun q inCode hit => (loan_region o.space (.inl inCode)).2 (child_nested o.space hit)
  have noData : ∀ q, (LookupDistances.X86_64.stack u).Contains q →
      ¬ ((LookupDistances.X86_64.targetId u).Contains q ∨ (LookupDistances.X86_64.remoteId u).Contains q) := by
    rw [stackEq]
    exact fun q hit data => child_apart o.space hit (addresses q data)
  have slot : (LookupDistances.X86_64.returnSlot u).Valid := by
    change u.regs.rsp.toNat + 8 ≤ 2^64
    rw [whereSP]
    exact (link_inside o.envelope o.space o.arch).1
  have df : u.flags.df = false := by
    have eq := call.fixed.trans parent.fixed
    simp only [fixedRegs,Crypto.X86_64.platformState,Prod.mk.injEq] at eq
    exact eq.2.2.2.2.2.trans o.direction
  have miss : ∀ q, (LookupDistances.X86_64.stack u).Contains q → ¬ (LookupDistances.X86_64.returnSlot u).Contains q := by
    rw [stackEq]
    intro q hit eq
    have ge : u.regs.rsp.toNat ≤ q.toNat := eq.1
    rw [whereSP,o.envelope.level_nat] at ge
    exact Nat.not_lt_of_ge ge hit.2
  have apart : ∀ q, (LookupDistances.X86_64.stack u).Contains q →
      ¬ (LookupDistances.X86_64.callerCode u).Contains q ∧ ¬ (LookupDistances.X86_64.calleeCode u).Contains q ∧
      ¬ (LookupDistances.X86_64.targetId u).Contains q ∧ ¬ (LookupDistances.X86_64.remoteId u).Contains q ∧
      ¬ (LookupDistances.X86_64.returnSlot u).Contains q := by
    intro q hit
    exact ⟨fun bad => noText q (map.bodyText q bad) hit,fun bad => noText q (map.logText q bad) hit,
      fun bad => noData q hit (.inl bad),fun bad => noData q hit (.inr bad),miss q hit⟩
  exact {
    running := call.live
    callerImage := map.callerImage
    calleeImage := map.calleeImage
    callerCodeValid := map.callerCodeValid
    calleeCodeValid := map.calleeCodeValid
    calleeBelow := map.calleeBelow
    separateCode := map.separateCode
    stackLower := low
    stackAligned := alignment
    returnSlotValid := slot
    returnStackCanonical := map.returnStackCanonical
    directionClear := df
    targetIdValid := left
    remoteIdValid := right
    callerExecutable := map.callerExecutable
    calleeExecutable := map.calleeExecutable
    targetReadable := map.targetReadable
    remoteReadable := map.remoteReadable
    stackReadable := map.stackReadable
    stackWritable := map.stackWritable
    returnReadable := map.returnReadable
    stackSeparate := apart
    stackCanonical := map.stackCanonical
    calleeCanonical := map.calleeCanonical
    calleeLoopCanonical := map.calleeLoopCanonical
    calleeHitCanonical := map.calleeHitCanonical
    resumeCanonical := map.resumeCanonical
    branchCanonical := map.branchCanonical
    returnCanonical := map.returnCanonical
    returnExecutable := map.returnExecutable
    returnSeparate := ⟨map.returnSeparate.1,map.returnSeparate.2,noText _ map.backText⟩ }

end Discv5.LookupAdvance.X86_64
