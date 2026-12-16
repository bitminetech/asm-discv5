import ImportedProofs.Discv5OnPing.X86_64ToItem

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

open Discv5.PacketEncode.X86_64 (fixedRegs)
variable {d : Table}

theorem Start.loaded (o : Start l i r code initial)
    (same : ∀ q, code q → (byteView s.mem).read8 q = (byteView initial.mem).read8 q)
    : ImageLoaded initial.rip s.mem := by
  unfold ImageLoaded
  have loaded := o.entry.ownImage
  unfold ImageLoaded at loaded
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro j fit
  exact congrArg UInt8.ofBitVec
    (same _ (o.image _ (Bucket.X86_64.offset_in o.entry.codeValid (List.mem_range.mp fit))))

theorem Start.after_item {xs} (o : Start l i r code initial)
    (data : Table.Incoming (byteView initial.mem) l d)
    (before : Back l initial 10 s)
    (same : CallFrame l code (byteView (frameState initial).mem) (byteView (uintCall initial.rip s).mem))
    (h : ItemArgs l d (uintCall initial.rip s))
    (entry : ItemUInt.X86_64.Entry (itemAuthority auth) (uintCall initial.rip s))
    (run : ItemUInt.X86_64.Completed (uintCall initial.rip s) t xs) :
    Back l initial 13 t ∧ CallFrame l code (byteView (frameState initial).mem) (byteView t.mem) ∧
    t.regs.rdx = Table.status (byteView initial.mem) l d := by
  have abi := links.uint.abi (itemAuthority auth) (uintCall initial.rip s) t xs entry run
  have eq := (links.uint.memorySafety (itemAuthority auth) (uintCall initial.rip s) t xs entry run).2
  have valid := h.status links.uint entry run
  have scalar := data.scalar_kept o.space.inner.valid (scratch_kept o.space o.save same)
  unfold Table.status at valid
  rw [scalar] at valid
  refine ⟨?_,same.trans (memory_frame eq),valid⟩
  have keep := abi.2.2.2.symm
  have fixed := congrArg fixedRegs keep
  have link : ItemUInt.X86_64.continuation (uintCall initial.rip s) = sitePC initial.rip 13 :=
    Bucket.X86_64.read_write_word _ _ _
  refine ⟨abi.1.trans link,?_,(congrArg (fun v : Cpu => v.regs.r15) keep).trans before.work,
    fixed.trans before.fixed,abi.2.2.1,(congrArg (fun v : Cpu => v.flags.df) keep).trans before.df⟩
  rw [abi.2.1]
  change s.regs.rsp - 8#64 + 8#64 = _
  rw [BitVec.sub_add_cancel]; exact before.sp

end Discv5.OnPing.X86_64
