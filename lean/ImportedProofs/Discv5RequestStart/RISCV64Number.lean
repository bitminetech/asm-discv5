import ImportedProofs.Discv5RequestStart.RISCV64Clock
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

variable {c : Driver p base l i a code initial}

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

theorem carryWord (h : Carry s t) (q : SiteIndex) (addr v : Address) :
    Carry s (storedWord p base q t addr v) :=
  h.store (fallPC base q) rfl

theorem pcWord (p : Placement) (base : Address) (q : SiteIndex) (t : Machine) (addr v : Address) :
    (storedWord p base q t addr v).regs.get? .PC = some (fallPC base q) :=
  read_put _ _ _

theorem carry8 (h : Carry s t) (q : SiteIndex) (addr v : Address) :
    Carry s (stored8 p base q t addr v) :=
  h.store (fallPC base q) rfl

theorem pc8 (p : Placement) (base : Address) (q : SiteIndex) (t : Machine) (addr v : Address) :
    (stored8 p base q t addr v).regs.get? .PC = some (fallPC base q) :=
  read_put _ _ _

theorem carry16 (h : Carry s t) (q : SiteIndex) (addr v : Address) :
    Carry s (stored16 p base q t addr v) :=
  h.store (fallPC base q) rfl

theorem pc16 (p : Placement) (base : Address) (q : SiteIndex) (t : Machine) (addr v : Address) :
    (stored16 p base q t addr v).regs.get? .PC = some (fallPC base q) :=
  read_put _ _ _

theorem carry32 (h : Carry s t) (q : SiteIndex) (addr v : Address) :
    Carry s (stored32 p base q t addr v) :=
  h.store (fallPC base q) rfl

theorem pc32 (p : Placement) (base : Address) (q : SiteIndex) (t : Machine) (addr v : Address) :
    (stored32 p base q t addr v).regs.get? .PC = some (fallPC base q) :=
  read_put _ _ _

theorem Pinned.number {prev : Address} (o : Start p base l i a code initial)
    (h : Pinned p base l a code initial j.val (sitePC base 38) s)
    (guard : Guard p base initial s)
    (host : (WordRead p (put s .nextPC (fallPC base 38)) (l.scratch.base+8#64) ∧
      WordRead p (put (advanceData s (sitePC base 39) .x5 l.state) .nextPC (fallPC base 39)) (l.state+176#64) ∧
      OrdinaryWordWrite (put (nextId base l.state prev s) .nextPC (fallPC base 41))
        (l.state+176#64) (p.physical (l.state+176#64)) ∧
      Ready p (bumped p base l.state prev s) base (link initial) ∧
      OrdinaryWordWrite (put (bumped p base l.state prev s) .nextPC (fallPC base 42))
        ((record l j.val).base+104#64) (p.physical ((record l j.val).base+104#64))))
    (root : (ramView p s).read64 (l.scratch.base+8) = l.state)
    (count : (ramView p s).read64 (l.state+176) = prev) :
    BodyReplay base (link initial) s (idTrace base l.scratch.base l.state (record l j.val).base)
      (tagged p base l.state (record l j.val).base prev s) ∧
    Tagged l code j (prev+1) (ramView p s) (ramView p (tagged p base l.state (record l j.val).base prev s)) ∧
    Pinned p base l a code initial j.val (sitePC base 43) (tagged p base l.state (record l j.val).base prev s) := by
  have patch := tag_patch (l := l) (j := j) (code := code) base prev s o.space o.linear
  have loan := (patch.result o.space).1.text o.space
  refine ⟨?_,patch,?_⟩
  · obtain ⟨read,get,write,image,copy⟩ := host
    rw [view_word] at root count
    have addr : (l.state+176).toNat = l.state.toNat+176 :=
      SendMessage.offset_nat o.space.valid.state.1 (off := 176) (n := 8)
        (by change 176+8 ≤ 245392; decide) (by decide)
    have aligned := o.linear.aligned
    exact id_run guard h.pc h.work h.slot read root get count write
      (by change (l.state+176).toNat % 8 = 0; rw [addr]; omega) image copy
      (o.slot_align j 104 8 (by decide) (by decide) (by decide))
  · have r : Carry s (nextId base l.state prev s) := by
      unfold nextId
      apply Carry.advance _ _ _ _ (by decide)
      apply Carry.advance _ _ _ _ (by decide)
      apply Carry.advance _ _ _ _ (by decide)
      exact .refl _
    have u : Carry s (bumped p base l.state prev s) := carryWord r 41 _ _
    apply h.carry _ _ loan
    · exact carryWord u 42 _ _
    · rw [← pc_add base 42 43 (BitVec.ofNat 64 (siteAt 42).encoding.width) rfl]; apply pcWord


end Discv5.RequestStart.RISCV64
