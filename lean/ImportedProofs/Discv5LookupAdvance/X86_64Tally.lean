import ImportedProofs.Discv5LookupAdvance.X86_64Pending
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

theorem increment_index {acc : Nat} (o : Start l i peers d code initial) (h : Indexed l i code initial (sitePC initial.rip 28) s)
    (idx : s.regs.r12 = (BitVec.ofNat 64 j.val))
    (total : s.regs.rbp = (BitVec.ofNat 64 acc)) (guard : Guard initial s) :
    let t := countStep initial.rip s
    Replay initial.rip (continuation initial) s (countStepTrace initial.rip) t ∧ Counting l i code initial (j.val+1) acc t ∧
      (byteView t.mem) = (byteView s.mem) := by
  obtain ⟨path,ct⟩ := countStep_run o.entry (h.toPinned.cursor o guard) (o.valid 21)
  have keep := travel_countStep s initial.rip
  refine ⟨path,⟨keep.pins h ct.pc,?_,total⟩,rfl⟩
  change s.regs.r12 + 1#64 = BitVec.ofNat 64 (j.val+1)
  rw [idx,next_word]

def tallyEvents (base : Address) (l : Layout) (i : Input) (j : Fin 16) (hit : Bool) :=
  (countTrace base (lookupArea l i.lookup).base ++ probeTrace base) ++
    (pendingEvents base (candidateArea l i.lookup j).base hit ++ countStepTrace base)

theorem count_one {acc : Nat} (o : Start l i peers d code initial)
    (here : i.candidates[j.val]? = some cand)
    (h : Counting l i code initial j.val acc s)
    (data : Round l i peers (byteView initial.mem) d code (beginSearch i) 0 (byteView s.mem))
    (guard : Guard initial s) :
    ∃ t, Replay initial.rip (continuation initial) s (tallyEvents initial.rip l i j (asked cand)) t ∧
      Counting l i code initial (j.val+1) (counted acc cand) t ∧
      Round l i peers (byteView initial.mem) d code (beginSearch i) 0 (byteView t.mem) ∧
      (byteView t.mem) = (byteView s.mem) := by
  have early : j.val < i.candidates.length := by
    by_contra hn
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at here
    contradiction
  obtain ⟨a,cu,keep,node,gu⟩ := probe_at o h.toIndexed h.posReg data.table.header early guard
  have same : (byteView (probeAt initial.rip l i j s).mem) = (byteView s.mem) := keep.data
  have flag : (byteView (probeAt initial.rip l i j s).mem).read64 ((candidateArea l i.lookup j).base+104) = cand.state := by
    rw [same]
    exact data.table.flags j cand (Nat.zero_le _) here
  obtain ⟨v,b',cv,pos,total,eq,gv⟩ := pending_read o cu node (keep.pos.trans h.posReg)
    (keep.total.trans h.totalReg) flag gu
  obtain ⟨e,last,final⟩ := increment_index o cv pos total gv
  refine ⟨_,a.append (b'.append e),last,?_⟩
  rw [final,eq,same]
  exact ⟨data,rfl⟩

end Discv5.LookupAdvance.X86_64
