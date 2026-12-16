import ImportedProofs.Discv5OnPing.RISCV64Exit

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

variable {d : Table} {xs : List Discv5.Model.MsgField.RISCV64.Observation} {ys : List ItemUInt.RISCV64.Access}

structure Front (p : Placement) (base : Address) (l : Layout) (i : Input) (r : Request) (d : Table)
    (code : Address → Prop) (initial : Machine) : Prop where
  origin : Start p base l i r code initial
  incoming : Table.Incoming (ramView p initial) l d
  field : FieldMapping p (first p base initial l) d code
  item : ∀ s xs, Discv5.Requirements.MsgField.RISCV64.Completed (first p base initial l) s xs →
    ItemUInt.RISCV64.PingMapping (ReqidOut.RISCV64.layout p) (uintCall s base (d.field l) l.scratch.base) (childPC base .uint) code
  middle : ∀ s xs, Discv5.Requirements.MsgField.RISCV64.Completed (first p base initial l) s xs →
    ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)
  test : ∀ s xs, Discv5.Requirements.MsgField.RISCV64.Completed (first p base initial l) s xs →
    ∀ t ys, ItemUInt.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .uint) (uintCall s base (d.field l) l.scratch.base) t ys →
    ∀ u, Kept t u → u.mem = t.mem → Ready p u base (link initial)

namespace Front
variable (f : Front p base l i r d code initial)
include f

theorem field_entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p (first p base initial l)) (first p base initial l) d.shape :=
  f.origin.field_entry f.incoming f.field

theorem next (call : Discv5.Requirements.MsgField.RISCV64.Completed (first p base initial l) s xs) :
    BodyReplay base (link initial) s (uintEvents base) (uintCall s base (d.field l) l.scratch.base) ∧
    CallFrame l code (ramView p (pushState p initial base 13)) (ramView p (uintCall s base (d.field l) l.scratch.base)) ∧
    ItemArgs p l d (uintCall s base (d.field l) l.scratch.base) ∧
    ItemUInt.RISCV64.Entry (ReqidOut.RISCV64.layout p) (uintCall s base (d.field l) l.scratch.base) (childPC base .uint) := by
  obtain ⟨h,eq,value⟩ := f.origin.after_field f.incoming f.field_entry call
  have args := f.origin.uint_args f.incoming h eq
  have same := Start.uint_frame (d := d) (code := code) eq
  refine ⟨?_,same,args,args.enter f.origin.space (f.item _ _ call) (read_put _ _ _)⟩
  exact (uint_call (f.middle _ _ call) h.pc value h.work (f.origin.aligned .uint)).1

theorem test_run (call : Discv5.Requirements.MsgField.RISCV64.Completed (first p base initial l) s xs) (item : ItemUInt.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .uint) (uintCall s base (d.field l) l.scratch.base) t ys) :
    BodyReplay base (link initial) t (selectTrace base) (tested base (Table.status (ramView p initial) l d) t) ∧
    Back base l initial 20 t ∧ CallFrame l code (ramView p (pushState p initial base 13)) (ramView p t) := by
  obtain ⟨earlier,_,_⟩ := f.origin.after_field f.incoming f.field_entry call
  obtain ⟨_,frame,args,entry⟩ := f.next call
  obtain ⟨back,same,value⟩ := f.origin.after_item f.incoming earlier frame args entry item
  refine ⟨?_,back,same⟩
  exact (select_run (f.test _ _ call _ _ item) back.pc value).1

end Front
end Discv5.OnPing.RISCV64
