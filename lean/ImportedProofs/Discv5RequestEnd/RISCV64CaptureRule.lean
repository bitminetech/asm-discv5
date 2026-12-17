import ImportedProofs.Discv5RequestEnd.RISCV64Found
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

variable {c : Driver p base l i book d code initial}

theorem success_rule (o : Start p base l i book d code initial) (ok : i.success ≠ 0)
    (w : Inv p base l i book d code initial (.capture n) s)
    (guard : Guard p base initial s)
    (access : Guard p base initial (captured base (peerBase i n) s))
    (grant : ENREndpoint.RISCV64.OrdinaryWrite (put (captured base (peerBase i n) s) .nextPC (fallPC base 26)) ((peerBase i n)+108) (p.physical ((peerBase i n)+108)) 1)
    (test : Guard p base initial (finishCheckState p base (peerBase i n) (captured base (peerBase i n) s))) :
    Total (Step c) (Audit c) (.body (.capture n)) s (Inv p base l i book d code initial (.good n)) := by
  obtain ⟨h,arg,purpose,hit,⟨r,data⟩,prior⟩ := w
  obtain ⟨path,pins,routing,byte,written⟩ :=
    capture_check o h arg data purpose hit guard access grant test
  have pick : statusTarget i.success = 28 := by
    change i.success ≠ 0#64 at ok
    simp [statusTarget,ok]
  rw [pick] at pins
  exact local_step path (by intro h; cases h)
    ⟨pins,ok,purpose,hit,data.layout.nodes,prior.append written⟩

theorem failure_rule (o : Start p base l i book d code initial) (err : i.success = 0)
    (w : Inv p base l i book d code initial (.capture n) s)
    (guard : Guard p base initial s)
    (access : Guard p base initial (captured base (peerBase i n) s))
    (grant : ENREndpoint.RISCV64.OrdinaryWrite (put (captured base (peerBase i n) s) .nextPC (fallPC base 26)) ((peerBase i n)+108) (p.physical ((peerBase i n)+108)) 1)
    (test : Guard p base initial (finishCheckState p base (peerBase i n) (captured base (peerBase i n) s))) :
    Total (Step c) (Audit c) (.body (.capture n)) s (Inv p base l i book d code initial (.bad n)) := by
  obtain ⟨h,arg,purpose,hit,⟨r,data⟩,prior⟩ := w
  obtain ⟨path,pins,routing,byte,written⟩ :=
    capture_check o h arg data purpose hit guard access grant test
  have pick : statusTarget i.success = 32 := by
    rw [err]; rfl
  rw [pick] at pins
  exact local_step path (by intro h; cases h)
    ⟨pins,err,purpose,hit,data.layout.nodes,routing,byte,prior.append written⟩

theorem good_rule (o : Start p base l i book d code initial)
    (w : Inv p base l i book d code initial (.good n) s)
    (guard : Guard p base initial s)
    (set : Guard p base initial (advanceData s (sitePC base 29) .x5 1))
    (grant : ENREndpoint.RISCV64.OrdinaryWrite (put (advanceData s (sitePC base 29) .x5 1) .nextPC (fallPC base 29)) ((peerBase i n)+106) (p.physical ((peerBase i n)+106)) 1)
    (clear : Guard p base initial (setLiveState p base (peerBase i n) (advanceData s (sitePC base 29) .x5 1)))
    (writable : ENREndpoint.RISCV64.OrdinaryWrite (put (setLiveState p base (peerBase i n) (advanceData s (sitePC base 29) .x5 1)) .nextPC (fallPC base 30)) ((peerBase i n)+107) (p.physical ((peerBase i n)+107)) 1)
    (done : Guard p base initial (resetCountState p base (peerBase i n) (setLiveState p base (peerBase i n) (advanceData s (sitePC base 29) .x5 1)))) :
    Total (Step c) (Audit c) (.body (.good n)) s (Inv p base l i book d code initial .leave) := by
  obtain ⟨h,ok,purpose,hit,addr,prior⟩ := w
  obtain ⟨path,pins,written⟩ := good_run o h addr hit guard set grant clear writable done
  apply local_step path (by intro h; cases h)
  rw [Inv,peer_result purpose hit,if_pos ok]
  exact ⟨pins,.direct (prior.append written)⟩

end Discv5.RequestEnd.RISCV64
