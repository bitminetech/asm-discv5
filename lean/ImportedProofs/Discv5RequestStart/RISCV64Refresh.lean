import ImportedProofs.Discv5RequestStart.RISCV64Labels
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

def FillGrant (p : Placement) (base : Address) (l : Layout) (i : Input) (a : Args) (j : Fin 32)
    (initial s : Machine) : Prop :=
  let prev := (ramView p (boot p base initial l a)).read64 (l.state+176)
  let r := (tagged p base l.state (record l j.val).base prev s)
  let u := (typed p base (record l j.val).base a.kind r)
  let v := (refreshed p base (record l j.val).base i.now u)
  (WordRead p (put s .nextPC (fallPC base 38)) (l.scratch.base+8#64) ∧
      WordRead p (put (advanceData s (sitePC base 39) .x5 l.state) .nextPC (fallPC base 39)) (l.state+176#64) ∧
      OrdinaryWordWrite (put (nextId base l.state prev s) .nextPC (fallPC base 41))
        (l.state+176#64) (p.physical (l.state+176#64)) ∧
      Ready p (bumped p base l.state prev s) base (link initial) ∧
      OrdinaryWordWrite (put (bumped p base l.state prev s) .nextPC (fallPC base 42))
        ((record l j.val).base+104#64) (p.physical ((record l j.val).base+104#64))) ∧
  Guard p base initial r ∧ typedGrants p base (link initial) (record l j.val).base a.kind r ∧
  Guard p base initial u ∧ (WordRead p (put u .nextPC (fallPC base 50)) (l.scratch.base+24#64) ∧
      OrdinaryWordWrite (put (expiry base i.now u) .nextPC (fallPC base 52))
        ((record l j.val).base+128#64) (p.physical ((record l j.val).base+128#64))) ∧
  Guard p base initial v ∧ packedGrants p base (link initial) (record l j.val).base a.count a.distances v

theorem fill_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.copied j) s) (guard : Guard p base initial s)
    (host : FillGrant p base l i a j initial s) :
    Total (Step c) (Audit c) (.body (.fill j)) s (Inv p base l i a code initial (.ready j)) := by
  obtain ⟨h,hit,prepared⟩ := w
  obtain ⟨idGrant,_,typeGrant,timeGuard,timeGrant,_,packGrant⟩ := host
  have g := o.space
  have before := (prepared.changed.protected g (inside_table g.valid j.isLt)).core g.valid o.origin.data
  have counter := (prepared.changed.counter g).first (Nat.le_refl 8)
  obtain ⟨one,number,first⟩ :=
    h.number (prev := (ramView p (boot p base initial l a)).read64 (l.state+176)) o guard idGrant before.state counter
  obtain ⟨two,fields,second⟩ := first.kind_store o typeGrant
  have taggedCore := ((number.result g).1.protected g).core g.valid before
  have typedCore := ((fields.result g).1.protected g (inside_table g.valid j.isLt)).core g.valid taggedCore
  obtain ⟨three,time,third⟩ := second.deadline o timeGuard timeGrant typedCore.now
  obtain ⟨four,distances,last⟩ := third.distances_store o packGrant
  have installed := install g prepared number fields time distances
  have old := (prepared.changed.protected g (inside_table g.valid j.isLt)).queue
  have new := (installed.changed.protected g).queue
  exact local_step (((one.append two).append three).append four)
    ⟨old.valid,fun q hit => (new.byte q hit).trans (old.byte q hit).symm⟩
    ⟨last,hit,installed⟩


end Discv5.RequestStart.RISCV64
