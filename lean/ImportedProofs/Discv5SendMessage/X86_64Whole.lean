import ImportedProofs.Discv5SendMessage.X86_64Uni
import ImportedProofs.Discv5SendMessage.X86_64Exit
import ImportedProofs.Discv5SendMessage.X86_64QueueRun

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


open Discv5.NodeAdd.X86_64 (Access)
open PacketEncode.X86_64 (fixedRegs)
open Discv5.NodeAdd.X86_64 (Nonvolatile)

structure Invocation (c : Context l i code) (initial : Cpu) : Prop where
  origin : Origin c initial
  prepare : MaterialGrants c initial
  encoder : EncoderGrants c initial
  queue : QueueGrants c initial
  canonicalExit : canonical (continuation initial) = true

structure Returned (l : Layout) (initial t : Cpu) : Prop where
  pc : t.rip = continuation initial
  sp : t.regs.rsp = initial.regs.rsp + 8#64
  running : t.ms = none
  value : t.regs.rax = l.nonce.base
  saved : Nonvolatile initial t
  fixed : fixedRegs t = fixedRegs initial

variable {c : Context l i code} {initial t : Cpu}

theorem return_segment (h : Invocation c initial) (ready : AtReturn c initial s) :
    ∃ t es, Chain (Step c) (lastBlocks l.isa) s es t ∧
      Recorded c initial [.body (returnTrace initial)] es ∧
    t.mem = s.mem ∧ Returned l initial t ∧ Functional l i (byteView initial.mem) (byteView t.mem) := by
  have o := h.origin
  have kept := ready.arrived.resident
  have sp := ready.live.sp
  unfold spillsArea at sp
  rw [o.sp] at sp
  obtain ⟨t,path,pc,top,live,memory,value,regs,machine,result⟩ :=
    return_nonce o.entry o.v o.a o.sp ready.cur sp ready.live.head kept.kept.saved
      h.canonicalExit ready.result
  have fields := PacketEncode.X86_64.platform_of_kept machine
  have step := o.body (n := 9) path rfl
  rw [o.a]
  exact ⟨t,_,Chain.single step,.cons (.body rfl) .nil,memory,⟨pc,top,live,value,regs,fields.trans kept.fields⟩,result⟩

theorem run_whole (h : Invocation c initial) :
    ∃ t es, Execution c initial es t ∧
      Recorded c initial (labels initial.rip l initial i) es ∧ Returned l initial t ∧
      Functional l i (byteView initial.mem) (byteView t.mem) := by
  obtain ⟨_,_,start,early,ready⟩ := before_return h.origin h.prepare h.encoder h.queue
  obtain ⟨t,_,finish,late,_,abi,result⟩ := return_segment h ready
  exact ⟨t,_,start.append finish,early.append late,abi,result⟩

theorem correct {es : List Event} (h : Invocation c initial) (run : Execution c initial es t) :
      Recorded c initial (labels initial.rip l initial i) es ∧
    Returned l initial t ∧ Functional l i (byteView initial.mem) (byteView t.mem) := by
  obtain ⟨_,_,path,post⟩ := run_whole h
  obtain ⟨rfl,rfl⟩ := execution_unique run path
  exact post

end Discv5.SendMessage.X86_64
