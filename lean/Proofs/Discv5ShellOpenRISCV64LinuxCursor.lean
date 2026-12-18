import Proofs.Discv5ShellOpenRISCV64LinuxPreamble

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

structure Cursor (ep : UDPEndpoint) (c : Exchange) (place : Placement) (s : Machine)
    (rf : Registers) (state : RunState) (slot : Slot) (v : Surface) (log : List Receipt)
    (bound : Nat) : Prop where
  reached : Reached ep c place s state (sitePC (pc s) slot)
  stack : state.registers .stack = localBase s
  source : state.registers .s1 = (input s).base
  ctx : state.registers .s2 = (context s).base
  event : state.registers .s3 = (eventStorage s).base
  saved : SavedFrame place s state.machine rf
  tail : Tail place s state.machine
  output : inspect place s state.machine = v
  receipts : state.effects = log
  budget : state.trace.length ≤ bound

variable {ep : UDPEndpoint} {c : Exchange} {place : Placement} {s : Machine}
  {rf : Registers} {state after : RunState} {slot : Slot} {v : Surface}
  {log : List Receipt} {bound : Nat}

theorem Cursor.zero (p : Cursor ep c place s rf state slot v log bound) :
    state.registers .zero = 0#64 := (Option.some.inj (p.reached.regs .zero)).symm

theorem Cursor.loosen {n : Nat} (p : Cursor ep c place s rf state slot v log bound)
    (le : bound ≤ n) : Cursor ep c place s rf state slot v log n :=
  {p with budget := Nat.le_trans p.budget le}

theorem Cursor.shift {dest : Slot} (p : Cursor ep c place s rf state slot v log bound)
    (step : Continued ep c place s slot state after (sitePC (pc s) dest))
    (stack : after.registers .stack = state.registers .stack)
    (source : after.registers .s1 = state.registers .s1)
    (ctx : after.registers .s2 = state.registers .s2)
    (event : after.registers .s3 = state.registers .s3)
    (memory : after.machine.mem = state.machine.mem) :
    Cursor ep c place s rf after dest v log (bound + 1) := by
  refine ⟨step.reached, stack.trans p.stack, source.trans p.source, ctx.trans p.ctx,
    event.trans p.event, fun i => (p.saved i).sameMemory memory, p.tail.same memory,
    ?_, step.effects.trans p.receipts, ?_⟩
  · funext i
    exact (show WordAt place state.machine (i.addr s) (v i) from congrFun p.output i).sameMemory memory
  · rw [step.trace, List.length_append, List.length_singleton]
    exact Nat.add_le_add_right p.budget _

theorem Cursor.advance (p : Cursor ep c place s rf state slot v log bound)
    (e : Entry place ep s) (dest : Slot)
    (edge : nextPC (pc s) slot state.registers = sitePC (pc s) dest)
    (normal : (siteAt slot).instr ≠ .ECALL () := by intro h; cases h)
    (scalar : ordinaryInstruction (operation slot).lower = true := by rfl)
    (loads : LoadGranted s ((operation slot).readAddress state.registers) := by exact noLoad _)
    (stores : StoreGranted s ((operation slot).writeAddress state.registers) := by exact noStore _)
    (arith : ArithmeticReady (operation slot) state.registers := by trivial)
    (returns : slot = 96 → Sail.BitVec.access (state.registers .ra) 0 = 0#1 := by intro h; cases h)
    (shape : Located (operation slot) state.registers (control (layout ep s) c.replies slot) := by trivial)
    (publicEdge : nextPC (pc s) slot state.registers =
      nextPC (pc s) slot (control (layout ep s) c.replies slot) := by rfl)
    (stack : (nextRegisters place (pc s) slot state.registers state.machine) .stack =
      state.registers .stack := by rfl)
    (source : (nextRegisters place (pc s) slot state.registers state.machine) .s1 =
      state.registers .s1 := by rfl)
    (ctx : (nextRegisters place (pc s) slot state.registers state.machine) .s2 =
      state.registers .s2 := by rfl)
    (event : (nextRegisters place (pc s) slot state.registers state.machine) .s3 =
      state.registers .s3 := by rfl)
    (memory : ((operation slot).memory place state.registers state.machine).mem =
      state.machine.mem := by rfl) :
    ∃ after, Cursor ep c place s rf after dest v log (bound + 1) ∧
      after.registers = nextRegisters place (pc s) slot state.registers state.machine ∧
      after.machine.mem = state.machine.mem := by
  obtain ⟨after, step⟩ := continueAt e slot p.reached normal scalar loads stores arith returns edge shape publicEdge
  exact ⟨after, p.shift step (by rw [step.registers]; exact stack) (by rw [step.registers]; exact source)
    (by rw [step.registers]; exact ctx) (by rw [step.registers]; exact event)
    (step.memory.trans memory), step.registers, step.memory.trans memory⟩

theorem Cursor.store (p : Cursor ep c place s rf state slot v log bound)
    (e : Entry place ep s) (dest : Slot) (i : Cell) (src dst : GPR) (off : BitVec 12) (value : Address)
    (op : operation slot = .store src dst off .dword)
    (normal : (siteAt slot).instr ≠ .ECALL ())
    (notReturn : slot ≠ 96)
    (edge : fallthroughPC (pc s) slot = sitePC (pc s) dest)
    (word : state.registers src = value)
    (pointer : state.registers dst = control (layout ep s) c.replies slot dst)
    (whereAt : control (layout ep s) c.replies slot dst + off.signExtend 64 = i.addr s) :
    ∃ after, Cursor ep c place s rf after dest (putCell v i value) log (bound + 1) ∧
      after.registers = state.registers := by
  have grant : StoreGranted s ((operation slot).writeAddress state.registers) := by
    rw [op, Local.writeAddress, pointer, whereAt]
    exact i.grant e
  obtain ⟨after, step⟩ := continueAt e slot p.reached normal (by rw [op]; rfl)
    (by rw [op]; exact noLoad s) grant (by rw [op]; trivial) (fun eq => (notReturn eq).elim)
    (target := sitePC (pc s) dest) (by rw [nextPC, op]; exact edge)
    (by rw [op]; exact pointer) (by rw [nextPC, nextPC, op]; rfl)
  have regs : after.registers = state.registers := by rw [step.registers, nextRegisters, op]; rfl
  have memory : after.machine.mem =
      (writeRAM state.machine (place.backing (i.addr s)) 8 value).mem := by
    rw [step.memory, op]
    change (writeRAM state.machine (place.backing (state.registers dst + off.signExtend 64)) 8
      (state.registers src)).mem = _
    rw [word, pointer, whereAt]
  refine ⟨after, ⟨step.reached, by rw [regs, p.stack], by rw [regs, p.source],
    by rw [regs, p.ctx], by rw [regs, p.event], ?_, p.tail.cell e i memory,
    inspectWrite e p.output i value memory, step.effects.trans p.receipts, ?_⟩, regs⟩
  · intro j
    have fits : 8*j.val + 8 ≤ 208 := by have := j.isLt; omega
    have span := region_span (e.valid (frame s) (by simp [writableRegions])) fits
    refine WordAt.otherWrite e (i.grant e) (p.saved j) (fun _ h =>
      ⟨frame s, by simp [writableRegions], span _ h⟩) ?_ memory
    intro a ha b hb eq
    exact i.off_stack e _ (span a ha) (eq.symm ▸ i.within e hb)
  · rw [step.trace, List.length_append, List.length_singleton]
    exact Nat.add_le_add_right p.budget _

end Discv5.ShellOpen.RISCV64.Linux
