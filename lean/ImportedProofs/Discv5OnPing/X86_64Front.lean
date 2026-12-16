import ImportedProofs.Discv5OnPing.X86_64Exit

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

variable {d : Table} {xs : List Discv5.Model.MsgField.X86_64.Observation} {ys : List ItemUInt.X86_64.Access}

structure Front (auth : MsgFinish.X86_64.Authority) (l : Layout) (i : Input) (r : Request) (d : Table)
    (code : Address → Prop) (initial : Cpu) : Prop where
  origin : Start l i r code initial
  incoming : Table.Incoming (byteView initial.mem) l d
  field : FieldMapping auth (first initial) d code
  item : ∀ s xs, Discv5.Requirements.MsgField.X86_64.Completed (first initial) s xs →
    ItemUInt.X86_64.PingMapping (itemAuthority auth) (uintCall initial.rip s) code


namespace Front
variable (f : Front auth l i r d code initial)
include f

theorem field_entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) (first initial) d.shape :=
  f.origin.field_entry f.incoming f.field

theorem next (call : Discv5.Requirements.MsgField.X86_64.Completed (first initial) s xs) :
    Replay initial.rip (continuation initial) s (uintEvents initial.rip (stack initial).base) (uintCall initial.rip s) ∧
    CallFrame l code (byteView (frameState initial).mem) (byteView (uintCall initial.rip s).mem) ∧
    ItemArgs l d (uintCall initial.rip s) ∧
    ItemUInt.X86_64.Entry (itemAuthority auth) (uintCall initial.rip s) := by
  obtain ⟨h,eq,value⟩ := f.origin.after_field f.incoming f.field_entry call
  have args := f.origin.uint_args f.incoming h eq value
  have same := f.origin.uint_frame h eq
  refine ⟨?_,same,args,args.enter f.origin.space (f.item _ _ call)⟩
  have keep := f.origin.called_frame
  have image := f.origin.loaded (s := s)
    ((keep.trans (memory_frame eq)).image f.origin.space f.origin.save)
  have cur : Cursor initial 10 s := ⟨h.pc,h.live,image⟩
  have path := uint_call f.origin.entry cur (f.origin.child .uint)
  rw [h.sp] at path
  exact path

theorem test_run (call : Discv5.Requirements.MsgField.X86_64.Completed (first initial) s xs) (item : ItemUInt.X86_64.Completed (uintCall initial.rip s) t ys) :
    Replay initial.rip (continuation initial) t (selectTrace initial.rip) (tested initial.rip (Table.status (byteView initial.mem) l d) t) ∧
    Back l initial 13 t ∧ CallFrame l code (byteView (frameState initial).mem) (byteView t.mem) := by
  obtain ⟨earlier,_,_⟩ := f.origin.after_field f.incoming f.field_entry call
  obtain ⟨_,frame,args,entry⟩ := f.next call
  obtain ⟨back,same,value⟩ := f.origin.after_item f.incoming earlier frame args entry item
  refine ⟨?_,back,same⟩
  have image := f.origin.loaded (s := t) (same.image f.origin.space f.origin.save)
  exact (select_run f.origin.entry ⟨back.pc,back.live,image⟩ value f.origin.exitValid).1

end Front
end Discv5.OnPing.X86_64
