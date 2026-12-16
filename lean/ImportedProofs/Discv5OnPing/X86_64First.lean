import ImportedProofs.Discv5OnPing.X86_64Item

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

open Discv5.Bucket.X86_64 (writeN_outside read_write_word)

theorem call_frame (g : Space l i r code) (arch : l.isa = .x86_64)
    (m : Mem) (addr value : Address) (eq : addr = level l) :
    CallFrame l code (byteView m) (byteView (m.writeSize .q addr value)) := by
  intro q _ free
  apply writeN_outside _ _ _ _ 8
  intro j hj hit
  apply free
  left
  rw [hit,eq]
  apply return_in g arch
  apply Bucket.X86_64.offset_in _ hj
  change (level l).toNat + 8 ≤ 2^64
  have hi := g.top
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,arch]; rfl
  rw [g.level_nat]
  omega

namespace Start
variable (o : Start l i r code initial)
include o

theorem called_frame : CallFrame l code (byteView (frameState initial).mem) (byteView (first initial).mem) :=
  call_frame o.space o.arch (frameState initial).mem ((frameState initial).regs.rsp-8)
    (sitePC initial.rip 10) ((congrArg (fun z => z-8#64) (setup_cursor initial).2.1).trans o.sp)

variable {d : Table} (data : Table.Incoming (byteView initial.mem) l d)

theorem scratch : SameBytes (byteView initial.mem) (byteView (first initial).mem) l.scratch :=
  scratch_kept o.space o.save o.called_frame

include data

theorem incoming : Table.Incoming (byteView (first initial).mem) l d :=
  data.keep o.space.inner.valid o.scratch

theorem field_args : FieldArgs l d (first initial) := by
  exact ⟨⟨o.arch,(congrArg (fun z => z-8#64) (setup_cursor initial).2.1).trans o.sp,
    o.entry.running,o.direction⟩,o.work,rfl,(o.incoming data).toDecoded⟩

theorem field_entry (m : FieldMapping auth (first initial) d code) :
    Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) (first initial) d.shape :=
  (o.field_args data).enter o.space m

end Start
end Discv5.OnPing.X86_64
