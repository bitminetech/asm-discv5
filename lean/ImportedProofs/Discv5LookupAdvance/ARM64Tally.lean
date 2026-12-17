import ImportedProofs.Discv5LookupAdvance.ARM64Pending
namespace Discv5.LookupAdvance.ARM64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

theorem increment_index {acc : Nat} (o : Start l i peers d code initial) (h : Indexed l i code initial (sitePC initial.pc 31) s)
    (idx : s.readReg64 (.gpr 21) = (BitVec.ofNat 64 j.val))
    (total : s.readReg64 (.gpr 20) = (BitVec.ofNat 64 acc)) (guard : Guard initial s) :
    let t := countStep initial.pc s
    Replay initial.pc (continuation initial) s (countStepTrace initial.pc) t ∧ Counting l i code initial (j.val+1) acc t ∧
      t.mem = s.mem := by
  obtain ⟨path,ct⟩ := countStep_run o.entry (h.toPinned.cursor o guard)
  have keep := travel_countStep s initial.pc
  refine ⟨path,⟨keep.pins h ct.pc,?_,total⟩,rfl⟩
  change s.readReg64 (.gpr 21) + 1#64 = BitVec.ofNat 64 (j.val+1)
  rw [idx,next_word]

def tallyEvents (base : Address) (l : Layout) (i : Input) (j : Fin 16) (hit : Bool) :=
  (countTrace base (lookupArea l i.lookup).base ++ probeTrace base) ++
    (pendingEvents base (candidateArea l i.lookup j).base hit ++ countStepTrace base)

theorem count_one {acc : Nat} (o : Start l i peers d code initial)
    (here : i.candidates[j.val]? = some cand)
    (h : Counting l i code initial j.val acc s)
    (data : Round l i peers initial.mem d code (beginSearch i) 0 s.mem)
    (guard : Guard initial s)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true)
    (read : (probeAt initial.pc l i j s).mem.canRead ((candidateArea l i.lookup j).base+104) 8 = true) :
    ∃ t, Replay initial.pc (continuation initial) s (tallyEvents initial.pc l i j (asked cand)) t ∧
      Counting l i code initial (j.val+1) (counted acc cand) t ∧
      Round l i peers initial.mem d code (beginSearch i) 0 t.mem ∧
      t.mem = s.mem := by
  have early : j.val < i.candidates.length := by
    by_contra hn
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at here
    contradiction
  obtain ⟨a,cu,keep,node,gu⟩ := probe_at o h.toIndexed h.posReg data.table.header early guard grant
  have same : (probeAt initial.pc l i j s).mem = s.mem := keep.data
  have flag : (probeAt initial.pc l i j s).mem.read64 ((candidateArea l i.lookup j).base+104) = cand.state := by
    rw [same]
    exact data.table.flags j cand (Nat.zero_le _) here
  obtain ⟨v,b',cv,pos,total,eq,gv⟩ := pending_read o cu node (keep.pos.trans h.posReg)
    (keep.total.trans h.totalReg) flag gu read
  obtain ⟨e,last,final⟩ := increment_index o cv pos total gv
  refine ⟨_,a.append (b'.append e),last,?_⟩
  rw [final,eq,same]
  exact ⟨data,rfl⟩

end Discv5.LookupAdvance.ARM64
