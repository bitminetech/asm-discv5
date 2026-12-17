import ImportedProofs.Discv5LookupAdvance.X86_64Divide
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

def atCount (base : Address) (l : Layout) (i : Input) (s : Cpu) :=
  indexed base i.lookup (table base l.state s)

def countingTrace (base : Address) (l : Layout) :=
  tableTrace base l.scratch.base ++ indexTrace base (outer l).base

theorem index_begin (o : Start l i peers d code initial) (h : Pinned l i code initial (sitePC initial.rip 11) s)
    (guard : Guard initial s)
    (save : SaveFrame l code (byteView initial.mem) (byteView s.mem)) :
    let t := atCount initial.rip l i s
    Replay initial.rip (continuation initial) s (countingTrace initial.rip l) t ∧ Counting l i code initial 0 0 t ∧
      SaveFrame l code (byteView initial.mem) (byteView t.mem) := by
  have core := ((save.same o.space).next o.state).data
  have word : s.mem.readSize .q (l.scratch.base+8) = l.state := by
    rw [byteView_read64]
    exact core.state
  obtain ⟨first,ct⟩ := table_run o.entry (h.cursor o guard) h.work word
  let u := table initial.rip l.state s
  have atSP : u.regs.rsp = (outer l).base := by
    simp only [u,table,movePC,addRegister,Regs.set]
    exact h.slot_base o
  have origin : u.regs.rbx - u.regs.rcx = BitVec.ofNat 64 (1848*i.lookup.val) := by
    simp only [u,table,movePC,addRegister,Regs.set,Regs.get,h.lookup]
    exact lookup_difference l i.lookup
  have free : ∀ z < 8, ¬ (callerCode initial).Contains (u.regs.rsp + BitVec.ofNat 64 z) := by
    rw [atSP]
    intro z hz bad
    have len : (outer l).bytes = 80 := by unfold outer; rw [o.arch]
    exact o.envelope.separate _ (o.image _ bad) (mem_byte o.envelope.outer_valid (by omega : z < (outer l).bytes))
  have path : Replay initial.rip (continuation initial) u (indexTrace initial.rip u.regs.rsp)
      (indexed initial.rip i.lookup u) := (index_run o.entry ct i.lookup origin free).1
  rw [atSP] at path
  obtain ⟨pins,spill⟩ := indexed_fields o h
  exact ⟨first.append path,pins,fun q hit miss => (spill q hit miss).trans (save q hit miss)⟩

end Discv5.LookupAdvance.X86_64
