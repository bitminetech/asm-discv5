import ImportedProofs.Discv5RequestEnd.ARM64Locate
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

def inspectState (base : Address) (l : Layout) (i : Input) (s : State) :=
  activeState base i.lookup.active (addressState base l i.lookup.lookup (offsetState base i.lookup.lookup s))

def inspectTrace (base : Address) (l : Layout) (i : Input) :=
  offsetTrace base i.request ++ (addressTrace base l.scratch.base ++ activeTrace base (lookupArea l i.lookup.lookup).base)

structure LookupAccess (_initial s : State) (l : Layout) (i : Input) : Prop where
  index : s.mem.canRead (i.request+127) 1 = true
  root : s.mem.canRead (l.scratch.base+8) 8 = true
  flag : s.mem.canRead ((lookupArea l i.lookup.lookup).base+32) 8 = true

theorem inspect_run {r : Fin 32} (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.pc 40) s)
    (data : Released l i book d code r s.mem)
    (purpose : i.purpose = 1)
    (guard : Guard initial s)
    (access : LookupAccess initial s l i) :
    let t := inspectState initial.pc l i s
    Replay initial.pc (continuation initial) s (inspectTrace initial.pc l i) t ∧
      Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.pc (activeNext i.lookup.active)) t ∧
      t.mem = s.mem := by
  obtain ⟨head,mid,idx,m1⟩ := read_offset (k := i.lookup.lookup) o h
    (data.request.index purpose) guard access.index
  obtain ⟨addr,loc,m2⟩ := address_run o mid idx (by rw [m1]; exact data.state.data.state)
    guard access.root
  obtain ⟨test,after,m3⟩ := active_test o loc (by rw [m2,m1]; exact (data.lookup purpose).flag)
    guard access.flag
  exact ⟨head.append (addr.append test),after,m3.trans (m2.trans m1)⟩

end Discv5.RequestEnd.ARM64
