import ImportedProofs.Discv5RequestEnd.X86_64Locate
namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def inspectState (base : Address) (l : Layout) (i : Input) (s : Cpu) :=
  activeState base i.lookup.active (addressState base l i.lookup.lookup (offsetState base i.lookup.lookup s))

def inspectTrace (base : Address) (l : Layout) (i : Input) :=
  offsetTrace base i.request ++ (addressTrace base l.scratch.base ++ activeTrace base (lookupArea l i.lookup.lookup).base)

theorem inspect_run {r : Fin 32} (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.rip 41) s)
    (data : Released l i book d code r (byteView s.mem))
    (purpose : i.purpose = 1)
    (guard : Guard initial s) :
    let t := inspectState initial.rip l i s
    Replay initial.rip (continuation initial) s (inspectTrace initial.rip l i) t ∧
      Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.rip (activeNext i.lookup.active)) t ∧
      (byteView t.mem) = (byteView s.mem) := by
  obtain ⟨head,mid,idx,m1⟩ := read_offset (k := i.lookup.lookup) o h
    (data.request.index purpose) guard
  obtain ⟨addr,loc,m2⟩ := address_run o mid idx (by rw [m1]; exact data.state.data.state)
    guard
  obtain ⟨test,after,m3⟩ := active_test o loc (by rw [m2,m1]; exact (data.lookup purpose).flag)
    guard
  exact ⟨head.append (addr.append test),after,m3.trans (m2.trans m1)⟩

end Discv5.RequestEnd.X86_64
