import ImportedProofs.Discv5SendMessage.RISCV64Uni
import ImportedProofs.Discv5SendMessage.RISCV64Exit
import ImportedProofs.Discv5SendMessage.RISCV64QueueRun

namespace Discv5.SendMessage.RISCV64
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

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.RISCV64 (stack pushState OrdinaryWordWrite Access)
open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (savedGpr)

structure Invocation (c : Context p l i code) (initial : Machine) : Prop where
  origin : Origin c initial
  prepare : MaterialGrants c initial
  encoder : EncoderGrants c initial
  queue : QueueGrants c initial
  restore : ∀ {s}, AtReturn c initial s →
    ExitPlatform p initial (returnPtr s c.base l.header.base) c.base

structure Returned (l : Layout) (initial t : Machine) : Prop where
  pc : t.regs.get? .PC = some (link initial)
  sp : t.regs.get? .x2 = initial.regs.get? .x2
  value : t.regs.get? .x10 = some l.nonce.base
  saved : ∀ j < 13, savedGpr t j = savedGpr initial j
  fixed : fixedRegs t = fixedRegs initial

variable {c : Context p l i code} {initial t : Machine}

open PacketEncode.RISCV64 (Ambient)

theorem return_ambient (initial start : Machine) (base : Address) (n : Nat) :
    Ambient p start (restored initial start base n) := by
  induction n with
  | zero => exact .refl _ _
  | succ n ih =>
    have ok : NodeAdd.RISCV64.volatile (destination n) = true := by
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl
    rw [restored,restoreValue]
    exact extend_put rfl (extend_put ok (extend_put rfl ih))

theorem return_segment_ambient (h : Invocation c initial) (ready : AtReturn c initial s) :
    ∃ t es, Chain (Step c) (lastBlocks l.isa) s es t ∧
      Recorded c initial [.body (returnTrace initial c.base)] es ∧
    (OrdinaryStores p l initial → Ambient p initial t) ∧ t.mem = s.mem ∧ Returned l initial t ∧ Functional l i (ramView p initial) (ramView p t) := by
  have o := h.origin
  have kept := ready.arrived.resident
  have sp := ready.live.sp
  unfold Layout.childSP Layout.own Layout.linkBytes at sp
  rw [o.a,o.sp] at sp
  have distinct : DistinctSlots p initial := by
    intro a b ha hb
    have inside : (localArea l).Contains a := by
      unfold localArea Layout.own
      rw [o.a,o.sp]
      exact ha
    exact o.distinct a b (.inr (.inl ((local_stack o.v).2 a inside))) hb
  obtain ⟨t,final,path,frame,memory,pc,value,top,regs,result⟩ :=
    return_nonce o.entry o.a o.sp distinct (ready.arrived.region o s (.refl _) rfl) ready.cur
      sp ready.live.head kept.kept.saved (h.restore ready) ready.result
  have fields : fixedRegs t = fixedRegs s := by
    have saved := frame.stable.1
    apply Prod.ext
    · refine Eq.trans (saved.registers .x3 rfl) ?_
      exact advance_other _ _ _ _ _ (by decide) (by decide) (by decide)
    · refine Eq.trans (saved.registers .x4 rfl) ?_
      exact advance_other _ _ _ _ _ (by decide) (by decide) (by decide)
  have native (ram : OrdinaryStores p l initial) : Ambient p initial t := by
    rw [final]
    have ready : Ambient p initial (returnPtr s c.base l.header.base) :=
      extend_data rfl (kept.ambient ram)
    have returned := ready.trans (return_ambient initial _ c.base 13)
    exact extend_put rfl (extend_put rfl (extend_data rfl returned))
  have step := o.body (n := 16) path rfl
  rw [o.a]
  exact ⟨t,_,Chain.single step,.cons (.body rfl) .nil,native,memory,⟨pc,top,value,regs,fields.trans kept.fields⟩,result⟩

theorem return_segment (h : Invocation c initial) (ready : AtReturn c initial s) :
    ∃ t es, Chain (Step c) (lastBlocks l.isa) s es t ∧
      Recorded c initial [.body (returnTrace initial c.base)] es ∧
    t.mem = s.mem ∧ Returned l initial t ∧ Functional l i (ramView p initial) (ramView p t) := by
  obtain ⟨t,es,path,record,_,result⟩ := return_segment_ambient h ready
  exact ⟨t,es,path,record,result⟩

theorem execution_ambient {es : List Event} (h : Invocation c initial)
    (run : Execution c initial es t) (ram : OrdinaryStores p l initial) : Ambient p initial t := by
  obtain ⟨_,_,start,_,ready⟩ := before_return h.origin h.prepare h.encoder h.queue
  obtain ⟨_,_,finish,_,native,_⟩ := return_segment_ambient h ready
  obtain ⟨rfl,rfl⟩ := execution_unique run (start.append finish)
  exact native ram

theorem run_whole (h : Invocation c initial) :
    ∃ t es, Execution c initial es t ∧
      Recorded c initial (labels c.base l initial i) es ∧ Returned l initial t ∧
      Functional l i (ramView p initial) (ramView p t) := by
  obtain ⟨_,_,start,early,ready⟩ := before_return h.origin h.prepare h.encoder h.queue
  obtain ⟨t,_,finish,late,_,abi,result⟩ := return_segment h ready
  exact ⟨t,_,start.append finish,early.append late,abi,result⟩

theorem correct {es : List Event} (h : Invocation c initial) (run : Execution c initial es t) :
      Recorded c initial (labels c.base l initial i) es ∧
    Returned l initial t ∧ Functional l i (ramView p initial) (ramView p t) := by
  obtain ⟨_,_,path,post⟩ := run_whole h
  obtain ⟨rfl,rfl⟩ := execution_unique run path
  exact post

end Discv5.SendMessage.RISCV64
