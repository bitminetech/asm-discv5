import ImportedProofs.Discv5NodesPack.RISCV64After

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}
variable {c : Driver p l code R I}

theorem emit_rule (o : Start p base l I R flag code initial) (w : Group p base l code initial flag r i (width r) (n+1) 39 s)
    (eq : feed I R n = prepare i (packet r))
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial))
    (host : ∃ v : l.Valid (feed I R n), NodesSend.RISCV64.PackHost (childPC base .send) v (packet r) (c n) (emitCall base l r s)) :
    Total (Step base c initial) (Audit base c initial) (.emit n (packet r)) s
      (Inv p base l code initial flag (.repeat n r (after (prepare i (packet r))))) := by
  obtain ⟨path,sent⟩ := Group.emit o w g
  have en := sent.entry o eq host
  let u := emitCall base l r s
  constructor
  · obtain ⟨ys,t,run⟩ := (links.send.termination p (childPC base .send) l (feed I R n) (packet r) (loan l code) (c n) u en).1
    exact ⟨_,_,.send path rfl run⟩
  · intro e t run
    cases run with
    | send front len body =>
      obtain ⟨eq1,eq2⟩ := front.segment_unique path len
      rw [eq1] at body
      rw [eq2]
      exact ⟨.send sent.same en sent.target sent.args.sp body,sent.returned o eq en body⟩

end Discv5.NodesPack.RISCV64
