import ImportedProofs.Discv5RequestEnd.RISCV64Locate
noncomputable section

namespace Discv5.RequestEnd.RISCV64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def inspectState (base : Address) (l : Layout) (i : Input) (s : Machine) :=
  activeState base i.lookup.active (addressState base l i.lookup.lookup (offsetState base i.lookup.lookup s))

def inspectTrace (base : Address) (l : Layout) (i : Input) :=
  offsetTrace base i.request ++ (addressTrace base l.scratch.base ++ activeTrace base (lookupArea l i.lookup.lookup).base)

structure LookupAccess (p : Placement) (base : Address) (initial s : Machine) (l : Layout) (i : Input) : Prop where
  index : ByteRead p (put s .nextPC (fallPC base 47)) (i.request+127)
  address : Guard p base initial (offsetState base i.lookup.lookup s)
  root : WordRead p (put (offsetState base i.lookup.lookup s) .nextPC (fallPC base 50)) (l.scratch.base+8)
  active : Guard p base initial
    (addressState base l i.lookup.lookup (offsetState base i.lookup.lookup s))
  flag : WordRead p (put
    (addressState base l i.lookup.lookup (offsetState base i.lookup.lookup s))
    .nextPC (fallPC base 55)) ((lookupArea l i.lookup.lookup).base+32)

theorem inspect_run {r : Fin 32} (o : Start p base l i book d code initial)
    (h : Pinned p base l code initial (sitePC base 47) s)
    (data : Released l i book d code r (ramView p s))
    (purpose : i.purpose = 1)
    (guard : Guard p base initial s)
    (access : LookupAccess p base initial s l i) :
    let t := inspectState base l i s
    BodyReplay base (link initial) s (inspectTrace base l i) t ∧
      Located p base l code initial (lookupArea l i.lookup.lookup).base (sitePC base (activeNext i.lookup.active)) t ∧
      (ramView p t) = (ramView p s) := by
  obtain ⟨head,mid,idx,m1⟩ := read_offset (k := i.lookup.lookup) o h
    (data.request.index purpose) guard access.index
  obtain ⟨addr,loc,m2⟩ := address_run o mid idx (by rw [m1]; exact data.state.data.state)
    access.address access.root
  obtain ⟨test,after,m3⟩ := active_test o loc (by rw [m2,m1]; exact (data.lookup purpose).flag)
    access.active access.flag
  exact ⟨head.append (addr.append test),after,m3.trans (m2.trans m1)⟩

end Discv5.RequestEnd.RISCV64
