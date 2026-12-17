import ImportedProofs.Discv5LookupAdvance.X86_64DistanceEntry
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

variable {u : Cpu} {auth : LookupDistances.X86_64.Authority} {ys : List LookupDistances.X86_64.Access}

theorem distance_output (arg : DistanceInput l i j u)
    (ready : LookupDistances.X86_64.Entry auth u) (run : LookupDistances.X86_64.Completed u t ys)
    (here : i.candidates[j.val]? = some cand)
    (data : Round l i peers (byteView initial.mem) d code progress j.val (byteView u.mem)) :
    DistanceRegs l i j cand t := by
  have answer := X86_64.discv5_lookup_distances.equal.reference auth u t ys ready run
  have target := identity_value (s := u) data.table.header.target
  have remote := identity_value (s := u) (data.table.peer j cand here).id
  unfold LookupDistances.X86_64.targetValue LookupDistances.X86_64.remoteValue at answer
  rw [arg.bases.1,arg.bases.2,target,remote] at answer
  exact ⟨congrArg Prod.fst answer,congrArg Prod.snd answer⟩

theorem distance_frame (o : Start l i peers d code initial) (call : Handoff l code s u (childPC initial.rip .lookup_distances) (sitePC initial.rip 43))
    (ready : LookupDistances.X86_64.Entry auth u) (run : LookupDistances.X86_64.Completed u t ys) :
    Temporary l code (byteView u.mem) (byteView t.mem) := by
  have stable := (X86_64.discv5_lookup_distances.equal.memorySafety auth u t ys ready run).2
  have stackEq := call.distance_stack o
  intro q _ miss
  apply stable q
  rw [stackEq]
  exact fun member => miss (child_nested o.space member)

theorem distance_return (ready : LookupDistances.X86_64.Entry auth u) (run : LookupDistances.X86_64.Completed u t ys) : Returned u t := by
  obtain ⟨pc,live,sp,frame⟩ := X86_64.discv5_lookup_distances.equal.abi auth u t ys ready run
  refine ⟨pc,sp,live,?_,?_⟩
  · exact ⟨congrArg (fun z => z.regs.rbx) frame,congrArg (fun z => z.regs.rbp) frame,
      congrArg (fun z => z.regs.r12) frame,congrArg (fun z => z.regs.r13) frame,
      congrArg (fun z => z.regs.r14) frame,congrArg (fun z => z.regs.r15) frame⟩
  · have eq := congrArg fixedRegs frame
    exact eq

end Discv5.LookupAdvance.X86_64
