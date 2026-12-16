import ImportedProofs.Discv5SendMessage.ARM64Uni
import ImportedProofs.Discv5SendMessage.ARM64Exit
import ImportedProofs.Discv5SendMessage.ARM64QueueRun

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.ARM64 (pushed stack Access)
open PacketEncode.ARM64 (fixedRegs)

structure Invocation (c : Context l i code) (initial : State) : Prop where
  origin : Origin c initial
  prepare : MaterialGrants c initial
  encoder : EncoderGrants c initial
  queue : QueueGrants c initial
  restore : ∀ {s}, Reach c initial s → ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true

structure Returned (l : Layout) (initial t : State) : Prop where
  pc : t.pc = continuation initial
  sp : t.sp = initial.sp
  running : t.status = .Running
  value : t.readReg64 .x0 = l.nonce.base
  saved : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
    t.readReg64 (.gpr r) = initial.readReg64 (.gpr r)
  fixed : fixedRegs t = fixedRegs initial

variable {c : Context l i code} {initial t : State}

theorem return_segment (h : Invocation c initial) (ready : AtReturn c initial s) :
    ∃ t es, Chain (Step c) (lastBlocks l.isa) s es t ∧
      Recorded c initial [.body (returnTrace initial)] es ∧
    t.mem = s.mem ∧ Returned l initial t ∧ Functional l i initial.mem t.mem := by
  have o := h.origin
  have kept := ready.arrived.resident
  have sp := ready.live.sp
  unfold Layout.childSP Layout.own Layout.linkBytes at sp
  rw [o.a,o.sp] at sp
  have saved := kept.kept.saved
  rw [(setup_cursor initial).2.2.1] at saved
  obtain ⟨t,path,pc,top,live,memory,value,regs,r18,machine,result⟩ :=
    return_nonce o.entry o.a o.sp ready.cur sp ready.live.head saved
      (h.restore ready.arrived.reach) ready.result
  have fields := PacketEncode.ARM64.platform_of_kept machine r18
  have step := o.body (n := 8) path rfl
  rw [o.a]
  exact ⟨t,_,Chain.single step,.cons (.body rfl) .nil,memory,⟨pc,top,live,value,regs,fields.trans kept.fields⟩,result⟩

theorem run_whole (h : Invocation c initial) :
    ∃ t es, Execution c initial es t ∧
      Recorded c initial (labels initial.pc l initial i) es ∧ Returned l initial t ∧
      Functional l i initial.mem t.mem := by
  obtain ⟨_,_,start,early,ready⟩ := before_return h.origin h.prepare h.encoder h.queue
  obtain ⟨t,_,finish,late,_,abi,result⟩ := return_segment h ready
  exact ⟨t,_,start.append finish,early.append late,abi,result⟩

theorem correct {es : List Event} (h : Invocation c initial) (run : Execution c initial es t) :
      Recorded c initial (labels initial.pc l initial i) es ∧
    Returned l initial t ∧ Functional l i initial.mem t.mem := by
  obtain ⟨_,_,path,post⟩ := run_whole h
  obtain ⟨rfl,rfl⟩ := execution_unique run path
  exact post

end Discv5.SendMessage.ARM64
