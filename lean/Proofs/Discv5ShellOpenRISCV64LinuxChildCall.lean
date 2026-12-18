import Proofs.Discv5ShellOpenRISCV64LinuxChildEntry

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

structure AtSockaddr (ep : UDPEndpoint) (c : Exchange) (place : Placement) (s : Machine)
    (rf : Registers) (state : RunState) (log : List Receipt) (bound : Nat) : Prop where
  reached : Reached ep c place s state (sockaddrBase (pc s))
  args : CallRegisters s ep state.registers
  source : state.registers .s1 = (input s).base
  ctx : state.registers .s2 = (context s).base
  event : state.registers .s3 = (eventStorage s).base
  saved : SavedFrame place s state.machine rf
  tail : Tail place s state.machine
  output : inspect place s state.machine = initialized ep
  receipts : state.effects = log
  budget : state.trace.length ≤ bound

theorem enterChild (e : Entry place ep s)
    (p53 : Cursor ep c place s rf state 53 (initialized ep) log bound) :
    ∃ after, AtSockaddr ep c place s rf after log (bound + 4) ∧
      after.registers .s4 = state.registers .s4 := by
  obtain ⟨s54, p54, r54, _⟩ := p53.advance e 54
    (by change pc s + 152#64 + 2#64 = pc s + 154#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s55, p55, r55, _⟩ := p54.advance e 55
    (by change pc s + 154#64 + 4#64 = pc s + 158#64; rw [BitVec.add_assoc]; rfl) (loads := contextGrant e p54) (shape := p54.ctx)
  obtain ⟨s56, p56, r56, _⟩ := p55.advance e 56
    (by change pc s + 158#64 + 2#64 = pc s + 160#64; rw [BitVec.add_assoc]; rfl)
  have source : s56.registers .a0 = (input s).base := by
    rw [r56, r55, r54]
    change state.registers .zero + state.registers .s1 = _
    rw [p53.zero, BitVec.zero_add, p53.source]
  have tag : s56.registers .a1 = (family ep).toBitVec := by
    rw [r56, r55]
    change mappedBytes (memoryView place s54.machine) (s54.registers .s2 + 8#64) 8 = _
    rw [p54.ctx]
    exact contextTag p54
  have address : s56.registers .a2 = sockaddrAddress s := by
    rw [r56]
    change s55.registers .stack + 64#64 = _
    rw [p55.stack]; rfl
  have edge : nextPC (pc s) 56 s56.registers = sockaddrBase (pc s) := by
    change pc s + 160#64 + (-592#64) = pc s - 432#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  obtain ⟨next, step⟩ := continueAt e 56 p56.reached (by intro h; cases h) rfl
    (noLoad _) (noStore _) True.intro (by intro h; cases h) edge
  have same : next.machine.mem = s56.machine.mem := step.memory
  refine ⟨next, ⟨step.reached, ?_, ?_, ?_, ?_, p56.saved.sameMemory same,
    p56.tail.same same, ?_, step.effects.trans p56.receipts, ?_⟩, ?_⟩
  · rw [step.registers]
    refine ⟨p56.stack, ?_, source, tag, address⟩
    change pc s + 160#64 + 4#64 = pc s + 164#64
    rw [BitVec.add_assoc]; rfl
  · rw [step.registers]; exact p56.source
  · rw [step.registers]; exact p56.ctx
  · rw [step.registers]; exact p56.event
  · funext i
    exact (show WordAt place s56.machine (i.addr s) _ from congrFun p56.output i).sameMemory same
  · rw [step.trace, List.length_append, List.length_singleton]
    exact Nat.add_le_add_right p56.budget _
  · rw [step.registers, r56, r55, r54]; rfl

end Discv5.ShellOpen.RISCV64.Linux
