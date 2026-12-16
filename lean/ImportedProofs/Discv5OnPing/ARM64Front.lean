import ImportedProofs.Discv5OnPing.ARM64Exit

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

variable {d : Table} {xs : List Discv5.Model.MsgField.ARM64.Observation} {ys : List ItemUInt.ARM64.Access}

structure Front (l : Layout) (i : Input) (r : Request) (d : Table)
    (code : Address → Prop) (initial : State) : Prop where
  origin : Start l i r code initial
  incoming : Table.Incoming initial.mem l d
  field : FieldMapping (first initial) d code
  item : ∀ s xs, Discv5.Requirements.MsgField.ARM64.Completed (first initial) s xs →
    ItemUInt.ARM64.PingMapping (uintCall initial.pc s) code
  middle : ∀ s xs, Discv5.Requirements.MsgField.ARM64.Completed (first initial) s xs →
    ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true
  test : ∀ s xs, Discv5.Requirements.MsgField.ARM64.Completed (first initial) s xs →
    ∀ t ys, ItemUInt.ARM64.Completed (uintCall initial.pc s) t ys →
    ∀ j : Site, t.mem.canExec (sitePC initial.pc j) 4 = true

namespace Front
variable (f : Front l i r d code initial)
include f

theorem field_entry : Discv5.Requirements.MsgField.ARM64.Entry (first initial) d.shape :=
  f.origin.field_entry f.incoming f.field

theorem next (call : Discv5.Requirements.MsgField.ARM64.Completed (first initial) s xs) :
    Replay initial.pc (continuation initial) s (uintEvents initial.pc) (uintCall initial.pc s) ∧
    CallFrame l code (pushed initial 6).mem (uintCall initial.pc s).mem ∧
    ItemArgs l d (uintCall initial.pc s) ∧
    ItemUInt.ARM64.Entry (uintCall initial.pc s) := by
  obtain ⟨h,eq,value⟩ := f.origin.after_field f.incoming f.field_entry call
  have args := f.origin.uint_args f.incoming h eq value
  have same := Start.uint_frame (l := l) (code := code) eq
  refine ⟨?_,same,args,args.enter f.origin.space (f.item _ _ call)⟩
  have keep := Start.called_frame (code := code) (l := l) (initial := initial)
  have image := f.origin.loaded (s := s)
    ((keep.trans (memory_frame eq)).image f.origin.space f.origin.save) (f.middle _ _ call)
  have cur : Cursor initial 10 s := ⟨h.pc,h.live,image⟩
  exact uint_call f.origin.entry cur

theorem test_run (call : Discv5.Requirements.MsgField.ARM64.Completed (first initial) s xs) (item : ItemUInt.ARM64.Completed (uintCall initial.pc s) t ys) :
    Replay initial.pc (continuation initial) t (selectTrace initial.pc) (tested initial.pc (Table.status initial.mem l d) t) ∧
    Back l initial 13 t ∧ CallFrame l code (pushed initial 6).mem t.mem := by
  obtain ⟨earlier,_,_⟩ := f.origin.after_field f.incoming f.field_entry call
  obtain ⟨_,frame,args,entry⟩ := f.next call
  obtain ⟨back,same,value⟩ := f.origin.after_item f.incoming earlier frame args entry item
  refine ⟨?_,back,same⟩
  have image := f.origin.loaded (s := t) (same.image f.origin.space f.origin.save) (f.test _ _ call _ _ item)
  exact (select_run f.origin.entry ⟨back.pc,back.live,image⟩ value).1

end Front
end Discv5.OnPing.ARM64
