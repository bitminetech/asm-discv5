import ImportedProofs.Discv5LookupStart.RISCV64Start
noncomputable section

namespace Discv5.LookupStart.RISCV64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def boot (p : Placement) (base : Address) (initial : Machine) (l : Layout) :=
  table base l.state (first p base initial l)

namespace Start
variable (o : Start p base l i book d code initial)
include o

theorem space : Space l d (reserve l code) := o.before.state.space

theorem boot_save : SaveFrame l code (ramView p initial) (ramView p (boot p base initial l)) := o.save

theorem path : BodyReplay base (link initial) initial (startTrace base initial l) (boot p base initial l) := by
  have flag := (o.save.same o.space).next o.before.state
  have root := flag.data.state
  have args := (setup_call o.region (setup_cursor p initial base).1
    ((setup_cursor p initial base).2.2.2.1.trans o.work)
    ((push_preserves p initial base .x11 (by decide) (by decide) (by decide) 13).trans o.peer)).2
  have region (t : Machine) (kept : Kept (first p base initial l) t) (mem : t.mem = (first p base initial l).mem) :
      Ready p t base (link initial) := o.region t (args.trans kept) mem
  have pc : (first p base initial l).regs.get? .PC = some (sitePC base 16) := read_put _ _ _
  have work : (first p base initial l).regs.get? .x26 = some l.scratch.base := by
    unfold first setupCall advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have word : mappedBytes (view p (first p base initial l)) (l.scratch.base+8#64) 8 = l.state := by
    rw [← view_word]
    exact root
  exact o.initial_path.append (table_run region pc work o.read word).1

theorem origin : Before l i book d code (source initial) (ramView p (boot p base initial l)) :=
  o.before.save o.envelope o.input o.boot_save

end Start
end Discv5.LookupStart.RISCV64
