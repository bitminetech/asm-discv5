import ImportedProofs.Discv5RequestsResend.RISCV64Move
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

def Guard (p : Placement) (base : Address) (initial s : Machine) :=
  ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)

def loopSite (idx : Nat) : SiteIndex := if idx = 32 then 52 else 21

theorem loop_step (j : Fin 32) : loopTarget (remaining j.val) = loopSite (j.val+1) := by
  have eq : remaining j.val = 1#64 ↔ j.val+1 = 32 := by
    unfold remaining
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat]
    change (32-j.val) % 2^64 = 1 ↔ j.val+1 = 32
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [loopTarget,loopSite,eq]

theorem Searching.next_slot
    (h : Searching p base l a code initial j.val (sitePC base 49) s)
    (_o : Start p base l i a code initial) (guard : Guard p base initial s) :
    BodyReplay base (link initial) s (advanceTrace base)
        (advanced base (record l j.val).base (remaining j.val) s) ∧
    Searching p base l a code initial (j.val+1) (sitePC base (loopSite (j.val+1)))
        (advanced base (record l j.val).base (remaining j.val) s) := by
  rw [← loop_step]
  exact ⟨(advance_run guard h.pc h.slot h.left).1,h.advance_pins⟩

theorem Searching.marker_step {v : BitVec 8}
    (h : Searching p base l a code initial j.val (sitePC base 22) s)
    (_o : Start p base l i a code initial) (guard : Guard p base initial s)
    (read : ByteRead p (put s .nextPC (fallPC base 22)) ((record l j.val).base+124#64)) (byte : marker (ramView p s) l j.val = v) :
    BodyReplay base (link initial) s (markerTrace base (record l j.val).base) (marked base v s) ∧
    Searching p base l a code initial j.val (sitePC base (markerTarget v)) (marked base v s) :=
  ⟨(marker_run guard h.pc h.slot read byte).1,h.mark_pins v⟩


end Discv5.RequestsResend.RISCV64
