import ImportedProofs.Discv5OnPing.X86_64First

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

structure Back (l : Layout) (initial : Cpu) (j : Site) (s : Cpu) : Prop where
  pc : s.rip = sitePC initial.rip j
  sp : s.regs.rsp = (stack initial).base
  work : s.regs.r15 = l.scratch.base
  fixed : fixedRegs s = fixedRegs initial
  live : s.ms = none
  df : s.flags.df = false

theorem Start.after_field {xs} (o : Start l i r code initial)
    (data : Table.Incoming (byteView initial.mem) l d)
    (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) (first initial) d.shape)
    (run : Discv5.Requirements.MsgField.X86_64.Completed (first initial) t xs) :
    Back l initial 10 t ∧ t.mem = (first initial).mem ∧
    t.regs.rax = d.field l := by
  have abi := links.field.abi (fieldAuthority auth) (first initial) d.shape t xs entry run
  have val := (o.field_args data).returned links.field entry run
  have eq := abi.2.1
  unfold Discv5.Model.MsgField.X86_64.Preserves at eq
  have mm := congrArg Cpu.mem eq
  have ff := congrArg fixedRegs eq
  have pc : Discv5.Requirements.MsgField.X86_64.link (first initial) = sitePC initial.rip 10 :=
    Bucket.X86_64.read_write_word _ _ _
  refine ⟨⟨abi.1.trans pc,?_,?_,?_,?_,?_⟩,mm,val⟩
  · rw [abi.2.2]
    change (frameState initial).regs.rsp - 8#64 + 8#64 = _
    rw [BitVec.sub_add_cancel]; exact (setup_cursor initial).2.1
  · exact (congrArg (fun s : Cpu => s.regs.r15) eq).trans o.work
  · exact ff
  · exact (congrArg Cpu.ms eq).trans o.entry.running
  · exact (congrArg (fun s : Cpu => s.flags.df) eq).trans o.direction

end Discv5.OnPing.X86_64
