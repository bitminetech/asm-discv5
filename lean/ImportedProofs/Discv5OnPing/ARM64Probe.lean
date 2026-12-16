import ImportedProofs.Discv5OnPing.ARM64Front

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

variable {d : Table}

def selected (t : State) : Address := t.readReg64 .x1

structure Probe where
  start : List Access
  field : List Discv5.Model.MsgField.ARM64.Observation
  setup : List Access
  item : List ItemUInt.ARM64.Access
  branch : List Access

def Probe.steps (e : Probe) :=
  e.start.length + e.field.length + e.setup.length + e.item.length + e.branch.length

def Probed (initial : State) (e : Probe) (t y : State) : Prop :=
  ∃ u s w,
    Replay initial.pc (continuation initial) initial e.start u ∧ e.start.length = 10 ∧
    Discv5.Requirements.MsgField.ARM64.Completed u s e.field ∧
    Replay initial.pc (continuation initial) s e.setup w ∧ e.setup.length = 3 ∧
    ItemUInt.ARM64.Completed w t e.item ∧
    Replay initial.pc (continuation initial) t e.branch y ∧ e.branch.length = 1

structure ProbedPath (l : Layout) (d : Table)
    (initial : State) (e : Probe) (s t y : State) : Prop where
  start : e.start = (startTrace initial)
  field : Discv5.Requirements.MsgField.ARM64.Completed (first initial) s e.field
  setup : e.setup = (uintEvents initial.pc)
  item : ItemUInt.ARM64.Completed (uintCall initial.pc s) t e.item
  branch : e.branch = selectTrace initial.pc
  state : y = (tested initial.pc (Table.status initial.mem l d) t)
  valid : selected t = Table.status initial.mem l d

variable {e : Probe} {y : State}

theorem Front.decompose (f : Front l i r d code initial) (run : Probed initial e t y) :
    ∃ s, ProbedPath l d initial e s t y := by
  obtain ⟨u,z,w,start,n,field,setup,k,item,test,j⟩ := run
  have len : (startTrace initial).length = 10 := rfl
  obtain ⟨rfl,pre⟩ := f.origin.run.segment_unique start (len.trans n.symm)
  obtain ⟨path,_,args,entry⟩ := f.next field
  have mid : (uintEvents initial.pc).length = 3 := rfl
  obtain ⟨rfl,body⟩ := path.segment_unique setup (mid.trans k.symm)
  obtain ⟨step,_,_⟩ := f.test_run field item
  have exit : (selectTrace initial.pc).length = 1 := rfl
  have endEq := step.segment_unique test (exit.trans j.symm)
  refine ⟨z,pre.symm,field,body.symm,item,endEq.2.symm,endEq.1.symm,?_⟩
  obtain ⟨earlier,_,_⟩ := f.origin.after_field f.incoming f.field_entry field
  have same := (f.next field).2.1
  have valid := (f.origin.after_item f.incoming earlier same args entry item).2.2
  exact valid

theorem Front.probe (f : Front l i r d code initial) :
    ∃ e t y, Probed initial e t y := by
  obtain ⟨s,xs,field,_⟩ := (links.field.termination (first initial) d.shape f.field_entry).1
  have next := f.next field
  obtain ⟨t,ys,item,_⟩ := links.uint.termination (uintCall initial.pc s) next.2.2.2
  have check := f.test_run field item
  exact ⟨⟨(startTrace initial),xs,(uintEvents initial.pc),ys,selectTrace initial.pc⟩,t,(tested initial.pc (Table.status initial.mem l d) t),(first initial),s,(uintCall initial.pc s),
    f.origin.run,rfl,field,next.1,rfl,item,check.1,rfl⟩

end Discv5.OnPing.ARM64
