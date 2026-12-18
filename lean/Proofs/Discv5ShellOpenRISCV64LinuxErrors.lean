import Proofs.Discv5ShellOpenRISCV64LinuxReturn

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

def Complete (ep : UDPEndpoint) (c : Exchange) (place : Placement) (s : Machine) (rf : Registers)
    (out : Output) (log : List Receipt) : Prop :=
  ∃ state, Reached ep c place s state (link s) ∧
    (∀ i : Fin 7, state.registers (savedRegister i) = rf (savedRegister i)) ∧
    state.registers .stack = sp s ∧ state.registers .a0 = 0 ∧
    inspect place s state.machine = resultView ep out ∧ Tail place s state.machine ∧
    state.effects = log ∧ state.trace.length ≤ 180

def Done (ep : UDPEndpoint) (c : Exchange) (place : Placement) (s : Machine) (rf : Registers) : Prop :=
  Complete ep c place s rf (reference .linux ep c.replies).output (nativeTrace generic (scratch s) ep c)

theorem finish (e : Entry place ep s) (known : agrees s rf) {out : Output}
    (p : Cursor ep c place s rf state 87 (resultView ep out) log bound) (fit : bound + 10 ≤ 180) :
    Complete ep c place s rf out log := by
  obtain ⟨last, result⟩ := restore e known p.reached p.stack p.saved
  refine ⟨_, result.reached, result.restored, result.stack, result.zero, ?_,
    p.tail.same result.memory, result.effects.trans p.receipts,
    Nat.le_trans result.traceBound (Nat.le_trans (Nat.add_le_add_right p.budget _) fit)⟩
  funext i
  exact (show WordAt place state.machine (i.addr s) _ from congrFun p.output i).sameMemory result.memory

theorem report (e : Entry place ep s) (known : agrees s rf)
    (p : Cursor ep c place s rf state 86 (initialized ep) log bound) (err : Address)
    (status : state.registers .s5 = err) (fit : bound + 11 ≤ 180) :
    Complete ep c place s rf (failure err).output log := by
  obtain ⟨_, a, _⟩ := p.store e 87 .error .s5 .s3 16 err
    rfl (by intro h; cases h) (by decide) (by change pc s + 250#64 + 4#64 = pc s + 254#64; rw [BitVec.add_assoc]; rfl)
    status p.event rfl
  have view : putCell (initialized ep) .error err = resultView ep (failure err).output := by
    funext i
    cases i <;> rfl
  rw [view] at a
  exact finish e known a fit

theorem cleanup (e : Entry place ep s) (known : agrees s rf)
    (p80 : Cursor ep c place s rf state 80 (initialized ep) log bound)
    (fd : state.registers .s4 = (allocated c.replies).fd)
    (err : Address) (raw : state.registers .a0 = -err) (fit : bound + 16 ≤ 180) :
    Complete ep c place s rf (failure err).output (log ++ [record s ep c .close]) := by
  obtain ⟨s81, p81, r81, _⟩ := p80.advance e 81
    (by change pc s + 230#64 + 4#64 = pc s + 234#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s82, p82, r82, _⟩ := p81.advance e 82
    (by change pc s + 234#64 + 2#64 = pc s + 236#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s83, p83, r83, _⟩ := p82.advance e 83
    (by change pc s + 236#64 + 4#64 = pc s + 240#64; rw [BitVec.add_assoc]; rfl)
  have args : arguments place s83.machine .close =
      request generic (scratch s) ep (allocated c.replies) .close := by
    change Call.close (readGPR s83.machine (r GPR.a7.number)) (readGPR s83.machine (r GPR.a0.number)) = _
    simp only [readGPR_known p83.reached.regs, r83, r82, r81]
    change Call.close (state.registers .zero + 57#64) (state.registers .zero + state.registers .s4) = _
    rw [p80.zero, fd, BitVec.zero_add, BitVec.zero_add]
    rfl
  obtain ⟨s84, p84, r84, _⟩ := p83.trap e .close 84 rfl rfl
    (by change pc s + 240#64 + 4#64 = pc s + 244#64; rw [BitVec.add_assoc]; rfl) args
  obtain ⟨s86, p86, r86, _⟩ := p84.advance e 86
    (by change pc s + 244#64 + 6#64 = pc s + 250#64; rw [BitVec.add_assoc]; rfl)
  apply report e known p86 err _ fit
  rw [r86, r84, r83, r82, r81]
  change state.registers .zero - state.registers .a0 = err
  rw [p80.zero, raw, BitVec.zero_sub, BitVec.neg_neg]

theorem socketBranch (e : Entry place ep s)
    (p35 : Cursor ep c place s rf state 35 v log bound)
    (raw : state.registers .a0 = returned c.replies .socket) :
    ∃ after, Cursor ep c place s rf after
      (if (-4095#64) ≤ returned c.replies .socket then 85 else 38) v log (bound + 3) ∧
      after.registers .a0 = state.registers .a0 ∧ after.registers .s4 = state.registers .s4 := by
  obtain ⟨s36, p36, r36, _⟩ := p35.advance e 36
    (by change pc s + 102#64 + 2#64 = pc s + 104#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s37, p37, r37, _⟩ := p36.advance e 37
    (by change pc s + 104#64 + 2#64 = pc s + 106#64; rw [BitVec.add_assoc]; rfl)
  have a : s37.registers .a0 = returned c.replies .socket := by rw [r37, r36]; exact raw
  have t : s37.registers .t6 = -4095#64 := by rw [r37, r36]; rfl
  have publicEq : nextPC (pc s) 37 s37.registers =
      nextPC (pc s) 37 (control (layout ep s) c.replies 37) := by
    change (if (s37.registers .t6).toNat ≤ (s37.registers .a0).toNat then _ else _) = _
    rw [a, t]
    rfl
  have edge : nextPC (pc s) 37 s37.registers =
      sitePC (pc s) (if (-4095#64) ≤ returned c.replies .socket then 85 else 38) := by
    rw [publicEq]
    change (if (-4095#64) ≤ returned c.replies .socket
      then pc s + 106#64 + 140#64 else pc s + 106#64 + 4#64) = _
    split <;> rw [BitVec.add_assoc] <;> rfl
  obtain ⟨_, after, regs, _⟩ := p37.advance e _ edge (publicEdge := publicEq)
  exact ⟨_, after, by rw [regs, r37, r36]; rfl, by rw [regs, r37, r36]; rfl⟩

theorem setOptionBranch (e : Entry place ep s)
    (p50 : Cursor ep c place s rf state 50 v log bound)
    (raw : state.registers .a0 = returned c.replies .setOption) :
    ∃ after, Cursor ep c place s rf after
      (if (-4095#64) ≤ returned c.replies .setOption then 80 else 53) v log (bound + 3) ∧
      after.registers .a0 = state.registers .a0 ∧ after.registers .s4 = state.registers .s4 := by
  obtain ⟨s51, p51, r51, _⟩ := p50.advance e 51
    (by change pc s + 144#64 + 2#64 = pc s + 146#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s52, p52, r52, _⟩ := p51.advance e 52
    (by change pc s + 146#64 + 2#64 = pc s + 148#64; rw [BitVec.add_assoc]; rfl)
  have a : s52.registers .a0 = returned c.replies .setOption := by rw [r52, r51]; exact raw
  have t : s52.registers .t6 = -4095#64 := by rw [r52, r51]; rfl
  have publicEq : nextPC (pc s) 52 s52.registers =
      nextPC (pc s) 52 (control (layout ep s) c.replies 52) := by
    change (if (s52.registers .t6).toNat ≤ (s52.registers .a0).toNat then _ else _) = _
    rw [a, t]
    rfl
  have edge : nextPC (pc s) 52 s52.registers =
      sitePC (pc s) (if (-4095#64) ≤ returned c.replies .setOption then 80 else 53) := by
    rw [publicEq]
    change (if (-4095#64) ≤ returned c.replies .setOption
      then pc s + 148#64 + 82#64 else pc s + 148#64 + 4#64) = _
    split <;> rw [BitVec.add_assoc] <;> rfl
  obtain ⟨_, after, regs, _⟩ := p52.advance e _ edge (publicEdge := publicEq)
  exact ⟨_, after, by rw [regs, r52, r51]; rfl, by rw [regs, r52, r51]; rfl⟩

theorem bindBranch (e : Entry place ep s)
    (p62 : Cursor ep c place s rf state 62 v log bound)
    (raw : state.registers .a0 = returned c.replies .bind) :
    ∃ after, Cursor ep c place s rf after
      (if (-4095#64) ≤ returned c.replies .bind then 80 else 65) v log (bound + 3) ∧
      after.registers .a0 = state.registers .a0 ∧ after.registers .s4 = state.registers .s4 := by
  obtain ⟨s63, p63, r63, _⟩ := p62.advance e 63
    (by change pc s + 178#64 + 2#64 = pc s + 180#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s64, p64, r64, _⟩ := p63.advance e 64
    (by change pc s + 180#64 + 2#64 = pc s + 182#64; rw [BitVec.add_assoc]; rfl)
  have a : s64.registers .a0 = returned c.replies .bind := by rw [r64, r63]; exact raw
  have t : s64.registers .t6 = -4095#64 := by rw [r64, r63]; rfl
  have publicEq : nextPC (pc s) 64 s64.registers =
      nextPC (pc s) 64 (control (layout ep s) c.replies 64) := by
    change (if (s64.registers .t6).toNat ≤ (s64.registers .a0).toNat then _ else _) = _
    rw [a, t]
    rfl
  have edge : nextPC (pc s) 64 s64.registers =
      sitePC (pc s) (if (-4095#64) ≤ returned c.replies .bind then 80 else 65) := by
    rw [publicEq]
    change (if (-4095#64) ≤ returned c.replies .bind
      then pc s + 182#64 + 48#64 else pc s + 182#64 + 4#64) = _
    split <;> rw [BitVec.add_assoc] <;> rfl
  obtain ⟨_, after, regs, _⟩ := p64.advance e _ edge (publicEdge := publicEq)
  exact ⟨_, after, by rw [regs, r64, r63]; rfl, by rw [regs, r64, r63]; rfl⟩

theorem nameBranch (e : Entry place ep s)
    (p72 : Cursor ep c place s rf state 72 v log bound)
    (raw : state.registers .a0 = returned c.replies .name) :
    ∃ after, Cursor ep c place s rf after
      (if (-4095#64) ≤ returned c.replies .name then 80 else 75) v log (bound + 3) ∧
      after.registers .a0 = state.registers .a0 ∧ after.registers .s4 = state.registers .s4 ∧
      after.machine.mem = state.machine.mem := by
  obtain ⟨s73, p73, r73, m73⟩ := p72.advance e 73
    (by change pc s + 206#64 + 2#64 = pc s + 208#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s74, p74, r74, m74⟩ := p73.advance e 74
    (by change pc s + 208#64 + 2#64 = pc s + 210#64; rw [BitVec.add_assoc]; rfl)
  have a : s74.registers .a0 = returned c.replies .name := by rw [r74, r73]; exact raw
  have t : s74.registers .t6 = -4095#64 := by rw [r74, r73]; rfl
  have publicEq : nextPC (pc s) 74 s74.registers =
      nextPC (pc s) 74 (control (layout ep s) c.replies 74) := by
    change (if (s74.registers .t6).toNat ≤ (s74.registers .a0).toNat then _ else _) = _
    rw [a, t]
    rfl
  have edge : nextPC (pc s) 74 s74.registers =
      sitePC (pc s) (if (-4095#64) ≤ returned c.replies .name then 80 else 75) := by
    rw [publicEq]
    change (if (-4095#64) ≤ returned c.replies .name
      then pc s + 210#64 + 20#64 else pc s + 210#64 + 4#64) = _
    split <;> rw [BitVec.add_assoc] <;> rfl
  obtain ⟨_, after, regs, mem⟩ := p74.advance e _ edge (publicEdge := publicEq)
  exact ⟨_, after, by rw [regs, r74, r73]; rfl, by rw [regs, r74, r73]; rfl, by rw [mem, m74, m73]⟩

end Discv5.ShellOpen.RISCV64.Linux
