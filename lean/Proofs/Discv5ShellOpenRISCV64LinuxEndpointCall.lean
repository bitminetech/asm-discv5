import Proofs.Discv5ShellOpenRISCV64LinuxEndpointGeometry

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

variable {ep : UDPEndpoint} {c : Exchange} {place : Placement} {s : Machine}
  {rf : Registers} {state after : RunState} {slot : Slot} {v : Surface}
  {log : List Receipt} {bound : Nat}

structure AtEndpoint (ep : UDPEndpoint) (c : Exchange) (place : Placement) (s : Machine)
    (rf : Registers) (state : RunState) (log : List Receipt) (bound : Nat) : Prop where
  reached : Reached ep c place s state (endpointBase (pc s))
  stack : state.registers .stack = localBase s
  arg0 : state.registers .a0 = senderPointer s
  arg1 : state.registers .a1 = endpointPointer s
  returnPC : link state.machine = sitePC (pc s) 78
  memory : NameMemory place s state.machine c
  source : state.registers .s1 = (input s).base
  ctx : state.registers .s2 = (context s).base
  event : state.registers .s3 = (eventStorage s).base
  saved : SavedFrame place s state.machine rf
  tail : Tail place s state.machine
  output : inspect place s state.machine = initialized ep
  receipts : state.effects = log
  budget : state.trace.length ≤ bound

theorem enterEndpoint (e : Entry place ep s)
    (p75 : Cursor ep c place s rf state 75 (initialized ep) log bound)
    (mem : NameMemory place s state.machine c) :
    ∃ after, AtEndpoint ep c place s rf after log (bound + 3) ∧
      after.registers .s4 = state.registers .s4 := by
  obtain ⟨s76, p76, r76, m76⟩ := p75.advance e 76
    (by change pc s + 214#64 + 2#64 = pc s + 216#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s77, p77, r77, m77⟩ := p76.advance e 77
    (by change pc s + 216#64 + 4#64 = pc s + 220#64; rw [BitVec.add_assoc]; rfl)
  have source : s77.registers .a0 = senderPointer s := by
    rw [r77, r76]
    change state.registers .stack + 64#64 = _
    rw [p75.stack]; rfl
  have target : s77.registers .a1 = endpointPointer s := by
    rw [r77]
    change s76.registers .s3 + 24#64 = _
    rw [p76.event]; rfl
  have edge : nextPC (pc s) 77 s77.registers = endpointBase (pc s) := by
    change pc s + 220#64 + (-508#64) = pc s - 288#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  obtain ⟨next, step⟩ := continueAt e 77 p77.reached (by intro h; cases h) rfl
    (noLoad _) (noStore _) True.intro (by intro h; cases h) edge
  have same : next.machine.mem = s77.machine.mem := step.memory
  refine ⟨next, ⟨step.reached, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, p77.saved.sameMemory same,
    p77.tail.same same, ?_, step.effects.trans p77.receipts, ?_⟩, ?_⟩
  · rw [step.registers]; exact p77.stack
  · rw [step.registers]; exact source
  · rw [step.registers]; exact target
  · have ra := step.reached.regs .ra
    change next.machine.regs.get? .x1 = some (next.registers .ra) at ra
    rw [link, ra, Option.getD_some, step.registers]
    change pc s + 220#64 + 4#64 = pc s + 224#64
    rw [BitVec.add_assoc]; rfl
  · unfold NameMemory
    rw [same, m77, m76]
    exact mem
  · rw [step.registers]; exact p77.source
  · rw [step.registers]; exact p77.ctx
  · rw [step.registers]; exact p77.event
  · funext i
    exact (show WordAt place s77.machine (i.addr s) _ from congrFun p77.output i).sameMemory same
  · rw [step.trace, List.length_append, List.length_singleton]
    exact Nat.add_le_add_right p77.budget _
  · rw [step.registers, r77, r76]; rfl


end Discv5.ShellOpen.RISCV64.Linux
