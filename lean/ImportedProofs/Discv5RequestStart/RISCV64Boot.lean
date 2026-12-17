import ImportedProofs.Discv5RequestStart.RISCV64Start
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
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

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

namespace Start
variable (o : Start p base l i a code initial)
include o

theorem path : BodyReplay base (link initial) initial (startTrace base initial l) (boot p base initial l a) := by
  have stable := save_core o.space o.data.core o.save
  have args := (setup_call o.region (setup_cursor p initial base).1
    ((setup_cursor p initial base).2.2.2.1.trans o.work)
    ((push_preserves p initial base .x11 (by decide) (by decide) (by decide) 13).trans o.peer)
    ((push_preserves p initial base .x12 (by decide) (by decide) (by decide) 13).trans o.kind)
    ((push_preserves p initial base .x13 (by decide) (by decide) (by decide) 13).trans o.count)
    ((push_preserves p initial base .x14 (by decide) (by decide) (by decide) 13).trans o.dist)).2
  have region (t : Machine) (kept : Kept (first p base initial l a) t) (mem : t.mem = (first p base initial l a).mem) :
      Ready p t base (link initial) := o.region t (args.trans kept) mem
  have pc : (first p base initial l a).regs.get? .PC = some (sitePC base 19) := read_put _ _ _
  have work : (first p base initial l a).regs.get? .x26 = some l.scratch.base := by
    unfold first setupCall advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have word : mappedBytes (view p (first p base initial l a)) (l.scratch.base+8#64) 8 = l.state := by
    rw [← view_word]
    exact stable.state
  exact o.initial_path.append (table_run region pc work o.read word).1

theorem boot_save : Reply.SaveFrame l code (ramView p initial) (ramView p (boot p base initial l a)) := o.save

theorem origin : Snapshot l a i code (ramView p initial) (ramView p (boot p base initial l a)) :=
  snapshot o.data o.boot_save

end Start
end Discv5.RequestStart.RISCV64
