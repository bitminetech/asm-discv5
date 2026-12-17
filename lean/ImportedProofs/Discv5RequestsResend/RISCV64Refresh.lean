import ImportedProofs.Discv5RequestsResend.RISCV64Clock
noncomputable section

namespace Discv5.RequestsResend.RISCV64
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

theorem refresh_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.stored j) s) (guard : Guard p base initial s)
    (host : (WordRead p (put s .nextPC (fallPC base 46)) (l.scratch.base+24#64) ∧
      OrdinaryWordWrite (put (expiry base ((issue l (ramView p initial) a i j).input).now s) .nextPC (fallPC base 48))
        ((record l j.val).base+128#64) (p.physical ((record l j.val).base+128#64)))) :
    Total (Step c) (Audit c) (.body (.refresh j)) s (Inv p base l i a code initial (.next j)) := by
  obtain ⟨h,r,u,selected,receipt⟩ := w
  obtain ⟨path,patch,pins⟩ := h.deadline (now := ((issue l (ramView p initial) a i j).input).now) o guard host receipt.next.now
  have edit := patch.change o.space (by decide) (by decide)
  have same := (edit.protected o.space (inside_table o.space.valid j.isLt)).queue
  have source := selected.source o
  have area : Space l ((issue l (ramView p initial) a i j).input) code := selected.round.scan.space.packet source.2.valid
  exact local_step path same ⟨pins,selected.round.emit selected.chosen (RequestsResend.update area receipt patch)⟩


end Discv5.RequestsResend.RISCV64
