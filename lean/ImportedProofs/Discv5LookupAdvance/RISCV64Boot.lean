import ImportedProofs.Discv5LookupAdvance.RISCV64Start
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def boot (p : Placement) (base : Address) (initial : Machine) (l : Layout) (i : Input) :=
  activeState base i.active (first p base initial l i)

namespace Start
variable (o : Start p base l i peers d code initial)
include o

theorem space : Space l d (loan l code) := o.state.space

theorem boot_save : SaveFrame l code (ramView p initial) (ramView p (boot p base initial l i)) := o.save

theorem path : BodyReplay base (link initial) initial (startTrace base initial l i) (boot p base initial l i) := by
  have stable := ((o.save.same o.space).state o.space.valid).inside (lookup_inside o.space.valid i.lookup)
  have flag := (stable.word 32 (by change 32+8 ≤ 1848; decide)).trans o.flag
  have args := (setup_call o.region (setup_cursor p initial base).1
    ((setup_cursor p initial base).2.2.2.1.trans o.work)
    ((push_preserves p initial base .x11 (by decide) (by decide) (by decide) 13).trans o.peer)).2
  have region (t : Machine) (kept : Kept (first p base initial l i) t) (mem : t.mem = (first p base initial l i).mem) :
      Ready p t base (link initial) := o.region t (args.trans kept) mem
  have pc : (first p base initial l i).regs.get? .PC = some (sitePC base 16) := read_put _ _ _
  have work : (first p base initial l i).regs.get? .x9 = some (lookupArea l i.lookup).base := by
    unfold first setupCall advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have word : mappedBytes (view p (first p base initial l i)) ((lookupArea l i.lookup).base+32#64) 8 = i.active := by
    rw [← view_word]
    exact flag
  exact o.initial_path.append (active_run region pc work o.read word).1

theorem origin (onFlag : i.active ≠ 0) :
    Round l i peers (ramView p initial) d code (beginSearch i) 0 (ramView p (boot p base initial l i)) :=
  Round.start o.state (o.live onFlag) o.boot_save

theorem idle (off : i.active = 0) :
    Outcome l i peers d code (ramView p initial) (ramView p (boot p base initial l i)) (reference i) := by
  rw [reference,if_pos off]
  exact .idle (o.boot_save.same o.space)

end Start
end Discv5.LookupAdvance.RISCV64
