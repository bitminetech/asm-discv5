import Proofs.Discv5ShellOpenRISCV64LinuxBind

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

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

variable {owner : Nat} {resources : ResourceState}


def throughName (s : Machine) (ep : UDPEndpoint) (c : Exchange) :=
  throughBind s ep c ++ [record s ep c .name]

def NameMemory (place : Placement) (s z : Machine) (c : Exchange) : Prop :=
  ∃ m, z.mem = applyWrites place m (scratch s).address (scratch s).length c.writes

theorem readName (e : Entry place ep s) (ok : Bound ep c place s rf) :
    ∃ z, Cursor ep c place s rf z 72 (initialized ep) (throughName s ep c) 105 ∧
      z.registers .s4 = (allocated c.replies).fd ∧
      z.registers .a0 = returned c.replies .name ∧ NameMemory place s z.machine c := by
  obtain ⟨state, p65, fd⟩ := ok.2.2
  obtain ⟨s66, p66, r66, _⟩ := p65.advance e 66
    (by change pc s + 186#64 + 4#64 = pc s + 190#64; rw [BitVec.add_assoc]; rfl)
  have value : s66.registers .t0 = 128 := by
    rw [r66]
    change state.registers .zero + 128#64 = _
    rw [p65.zero, BitVec.zero_add]; rfl
  obtain ⟨s67, p67, r67, stored⟩ := p66.store32 e 67 .t0 192 192 128
    rfl (by intro h; cases h) (by decide)
    (by change pc s + 190#64 + 2#64 = pc s + 192#64; rw [BitVec.add_assoc]; rfl)
    value rfl (by decide) (by decide) (by decide)
  obtain ⟨s68, p68, r68, m68⟩ := p67.advance e 68
    (by change pc s + 192#64 + 2#64 = pc s + 194#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s69, p69, r69, m69⟩ := p68.advance e 69
    (by change pc s + 194#64 + 2#64 = pc s + 196#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s70, p70, r70, m70⟩ := p69.advance e 70
    (by change pc s + 196#64 + 2#64 = pc s + 198#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s71, p71, r71, m71⟩ := p70.advance e 71
    (by change pc s + 198#64 + 4#64 = pc s + 202#64; rw [BitVec.add_assoc]; rfl)
  have mem : memoryView place s71.machine = memoryView place s67.machine := by
    unfold memoryView
    rw [m71, m70, m69, m68]
  have addr : readGPR s71.machine (r 11) = (scratch s).address := by
    rw [p71.arg1, r71, r70, r69]
    change s68.registers .stack + 64#64 = _
    rw [p68.stack]; rfl
  have len : readGPR s71.machine (r 12) = (scratch s).length := by
    rw [p71.arg2, r71, r70]
    change s69.registers .stack + 192#64 = _
    rw [p69.stack]; rfl
  have args : arguments place s71.machine .name =
      request generic (scratch s) ep (allocated c.replies) .name := by
    simp only [arguments]
    rw [mem, addr, len, p71.arg0, p71.arg7, r71, r70, r69, r68, r67, r66]
    change Call.name (state.registers .zero + 204#64) (state.registers .zero + state.registers .s4)
      _ _ (mappedBytes _ (localBase s + 192#64) 4) = _
    rw [stored, p65.zero, fd, BitVec.zero_add, BitVec.zero_add]
    rfl
  have grant : trapLoan place s s71.machine .name := by
    unfold trapLoan
    rw [addr, len]
    exact ⟨localWrite e 64 128 (by decide), stackRead e 192 4 (by decide),
      localWrite e 192 4 (by decide)⟩
  obtain ⟨_, done, regs, memory⟩ := p71.trap e .name 72 rfl rfl
    (by change pc s + 202#64 + 4#64 = pc s + 206#64; rw [BitVec.add_assoc]; rfl) args grant
  refine ⟨_, done, by rw [regs, r71, r70, r69, r68, r67, r66]; exact fd, by rw [regs]; rfl,
    s71.machine.mem, ?_⟩
  rw [memory, called, resume, addr, len]
  rfl

theorem nameProjection (bound : Bound ep c place s rf) :
    (reference .linux ep c.replies).output =
      (inspectName .linux c.replies (allocated c.replies)).output ∧
    nativeTrace generic (scratch s) ep c = throughName s ep c ++
      (match c.replies.name with
       | .error _ => [record s ep c .close]
       | .ok _ => []) := by
  obtain ⟨out, log⟩ := configuredResult bound.1
  rw [out, log]
  cases reply : c.replies.name <;>
    simp only [throughName, throughBind, bindSocket, afterBind, bound.2.1, reply, issue,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, and_self]

def ReadyEndpoint (ep : UDPEndpoint) (c : Exchange) (place : Placement) (s : Machine) (rf : Registers) : Prop :=
  Bound ep c place s rf ∧ (∃ addr, c.replies.name = .ok addr) ∧
    ∃ u, Cursor ep c place s rf u 75 (initialized ep) (throughName s ep c) 108 ∧
      u.registers .s4 = (allocated c.replies).fd ∧ NameMemory place s u.machine c

theorem nameResult (e : Entry place ep s) (known : agrees s rf)
    (env : Available ep owner resources c) (ok : Bound ep c place s rf) :
    Done ep c place s rf ∨ ReadyEndpoint ep c place s rf := by
  obtain ⟨_, p, fd, raw, mem⟩ := readName e ok
  obtain ⟨mid, b, actual, retained, preserved⟩ := nameBranch e p raw
  have valid := env.ready.name
  have resultReg := actual.trans raw
  cases reply : c.replies.name with
  | error code =>
    rw [reply] at valid
    simp only [returned, reply, result] at b resultReg
    rw [if_pos (errorCase (err := code) valid).1] at b
    have exit := cleanup e known b (retained.trans fd) (errorWord code) resultReg (by decide)
    left
    obtain ⟨out, receipts⟩ := nameProjection ok
    unfold Done
    rw [out, receipts]
    simp only [inspectName, reply, rollback, winsock, dropStartup,
      Bool.false_eq_true, ↓reduceIte, issue, Bool.false_and]
    exact exit
  | ok addr =>
    simp only [returned, reply, result] at b
    exact .inr ⟨ok, ⟨addr, reply⟩, mid, b, retained.trans fd,
      by unfold NameMemory; rw [preserved]; exact mem⟩


end Discv5.ShellOpen.RISCV64.Linux
