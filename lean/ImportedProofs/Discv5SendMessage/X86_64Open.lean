import ImportedProofs.Discv5SendMessage.X86_64Call
import ImportedProofs.Discv5SendMessage.Opening

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open Discv5.NodeAdd.X86_64 (spills)

structure Live (s : Cpu) (l : Layout) : Prop where
  work : s.regs.r15 = l.scratch.base
  peer : s.regs.rbx = l.target.base
  endpoint : s.regs.rbp = l.endpoint.base
  state : s.regs.r14 = l.state
  head : s.regs.r13 = l.header.base
  sp : s.regs.rsp = (spillsArea l).base

theorem save_data (entry : SaveEntry s)
    (v : l.Valid i) (a : l.isa = .x86_64) (sp : l.sp = s.regs.rsp)
    (code : Address → Prop) (input : Inputs (byteView s.mem) l i) :
    DataSame l (byteView s.mem) (byteView (frameState s).mem) ∧
    (frameState s).mem.readSize .q (l.scratch.base+8) = l.state := by
  have frame : Changes (scope l code).protected (byteView s.mem) (byteView (frameState s).mem) (localArea l).Contains := by
    unfold localArea Layout.own
    rw [a,sp]
    intro q _ away
    exact spills_outside entry 6 (by decide) away
  have data := after_saves v input frame
  rw [byteView_read64]; exact data

end Discv5.SendMessage.X86_64
