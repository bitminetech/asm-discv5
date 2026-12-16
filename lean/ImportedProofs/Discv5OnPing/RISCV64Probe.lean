import ImportedProofs.Discv5OnPing.RISCV64Front

noncomputable section

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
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

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {d : Table}

def selected (t : Machine) : Address := (t.regs.get? .x11).getD 0

structure Probe where
  start : List Access
  field : List Discv5.Model.MsgField.RISCV64.Observation
  setup : List Access
  item : List ItemUInt.RISCV64.Access
  branch : List Access

def Probe.steps (e : Probe) :=
  e.start.length + e.field.length + e.setup.length + e.item.length + e.branch.length

def Probed (p : Placement) (base : Address) (initial : Machine) (e : Probe) (t y : Machine) : Prop :=
  ∃ u s w,
    BodyReplay base (link initial) initial e.start u ∧ e.start.length = 17 ∧
    Discv5.Requirements.MsgField.RISCV64.Completed u s e.field ∧
    BodyReplay base (link initial) s e.setup w ∧ e.setup.length = 3 ∧
    ItemUInt.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .uint) w t e.item ∧
    BodyReplay base (link initial) t e.branch y ∧ e.branch.length = 1

structure ProbedPath (p : Placement) (base : Address) (l : Layout) (d : Table)
    (initial : Machine) (e : Probe) (s t y : Machine) : Prop where
  start : e.start = (startTrace base initial)
  field : Discv5.Requirements.MsgField.RISCV64.Completed (first p base initial l) s e.field
  setup : e.setup = (uintEvents base)
  item : ItemUInt.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .uint) (uintCall s base (d.field l) l.scratch.base) t e.item
  branch : e.branch = selectTrace base
  state : y = (tested base (Table.status (ramView p initial) l d) t)
  valid : selected t = Table.status (ramView p initial) l d

variable {e : Probe} {y : Machine}

theorem Front.decompose (f : Front p base l i r d code initial) (run : Probed p base initial e t y) :
    ∃ s, ProbedPath p base l d initial e s t y := by
  obtain ⟨u,z,w,start,n,field,setup,k,item,test,j⟩ := run
  have len : (startTrace base initial).length = 17 := rfl
  obtain ⟨rfl,pre⟩ := f.origin.run.segment_unique start (len.trans n.symm)
  obtain ⟨path,_,args,entry⟩ := f.next field
  have mid : (uintEvents base).length = 3 := rfl
  obtain ⟨rfl,body⟩ := path.segment_unique setup (mid.trans k.symm)
  obtain ⟨step,_,_⟩ := f.test_run field item
  have exit : (selectTrace base).length = 1 := rfl
  have endEq := step.segment_unique test (exit.trans j.symm)
  refine ⟨z,pre.symm,field,body.symm,item,endEq.2.symm,endEq.1.symm,?_⟩
  obtain ⟨earlier,_,_⟩ := f.origin.after_field f.incoming f.field_entry field
  have same := (f.next field).2.1
  have valid := (f.origin.after_item f.incoming earlier same args entry item).2.2
  rw [selected,valid]; rfl

theorem Front.probe (f : Front p base l i r d code initial) :
    ∃ e t y, Probed p base initial e t y := by
  obtain ⟨s,xs,field,_⟩ := (links.field.termination (view p (first p base initial l)) (first p base initial l) d.shape f.field_entry).1
  have next := f.next field
  obtain ⟨t,ys,item,_⟩ := links.uint.termination (ReqidOut.RISCV64.layout p) (uintCall s base (d.field l) l.scratch.base) (childPC base .uint) next.2.2.2
  have check := f.test_run field item
  exact ⟨⟨(startTrace base initial),xs,(uintEvents base),ys,selectTrace base⟩,t,(tested base (Table.status (ramView p initial) l d) t),(first p base initial l),s,(uintCall s base (d.field l) l.scratch.base),
    f.origin.run,rfl,field,next.1,rfl,item,check.1,rfl⟩

end Discv5.OnPing.RISCV64
