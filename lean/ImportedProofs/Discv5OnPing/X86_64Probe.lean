import ImportedProofs.Discv5OnPing.X86_64Front

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {d : Table}

def selected (t : Cpu) : Address := t.regs.rdx

structure Probe where
  start : List Access
  field : List Discv5.Model.MsgField.X86_64.Observation
  setup : List Access
  item : List ItemUInt.X86_64.Access
  branch : List Access

def Probe.steps (e : Probe) :=
  e.start.length + e.field.length + e.setup.length + e.item.length + e.branch.length

def Probed (initial : Cpu) (e : Probe) (t y : Cpu) : Prop :=
  ∃ u s w,
    Replay initial.rip (continuation initial) initial e.start u ∧ e.start.length = 10 ∧
    Discv5.Requirements.MsgField.X86_64.Completed u s e.field ∧
    Replay initial.rip (continuation initial) s e.setup w ∧ e.setup.length = 3 ∧
    ItemUInt.X86_64.Completed w t e.item ∧
    Replay initial.rip (continuation initial) t e.branch y ∧ e.branch.length = 2

structure ProbedPath (l : Layout) (d : Table)
    (initial : Cpu) (e : Probe) (s t y : Cpu) : Prop where
  start : e.start = (startTrace initial)
  field : Discv5.Requirements.MsgField.X86_64.Completed (first initial) s e.field
  setup : e.setup = (uintEvents initial.rip (stack initial).base)
  item : ItemUInt.X86_64.Completed (uintCall initial.rip s) t e.item
  branch : e.branch = selectTrace initial.rip
  state : y = (tested initial.rip (Table.status (byteView initial.mem) l d) t)
  valid : selected t = Table.status (byteView initial.mem) l d

variable {e : Probe} {y : Cpu}

theorem Front.decompose (f : Front auth l i r d code initial) (run : Probed initial e t y) :
    ∃ s, ProbedPath l d initial e s t y := by
  obtain ⟨u,z,w,start,n,field,setup,k,item,test,j⟩ := run
  have len : (startTrace initial).length = 10 := rfl
  obtain ⟨rfl,pre⟩ := f.origin.run.segment_unique start (len.trans n.symm)
  obtain ⟨path,_,args,entry⟩ := f.next field
  have mid : (uintEvents initial.rip (stack initial).base).length = 3 := rfl
  obtain ⟨rfl,body⟩ := path.segment_unique setup (mid.trans k.symm)
  obtain ⟨step,_,_⟩ := f.test_run field item
  have exit : (selectTrace initial.rip).length = 2 := rfl
  have endEq := step.segment_unique test (exit.trans j.symm)
  refine ⟨z,pre.symm,field,body.symm,item,endEq.2.symm,endEq.1.symm,?_⟩
  obtain ⟨earlier,_,_⟩ := f.origin.after_field f.incoming f.field_entry field
  have same := (f.next field).2.1
  have valid := (f.origin.after_item f.incoming earlier same args entry item).2.2
  exact valid

theorem Front.probe (f : Front auth l i r d code initial) :
    ∃ e t y, Probed initial e t y := by
  obtain ⟨s,xs,field,_⟩ := (links.field.termination (fieldAuthority auth) (first initial) d.shape f.field_entry).1
  have next := f.next field
  obtain ⟨t,ys,item,_⟩ := links.uint.termination (itemAuthority auth) (uintCall initial.rip s) next.2.2.2
  have check := f.test_run field item
  exact ⟨⟨(startTrace initial),xs,(uintEvents initial.rip (stack initial).base),ys,selectTrace initial.rip⟩,t,(tested initial.rip (Table.status (byteView initial.mem) l d) t),(first initial),s,(uintCall initial.rip s),
    f.origin.run,rfl,field,next.1,rfl,item,check.1,rfl⟩

end Discv5.OnPing.X86_64
