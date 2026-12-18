import Proofs.Discv5ShellOpenRISCV64LinuxTrap

import Proofs.Discv5ShellOpenRISCV64LinuxInitialize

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

theorem routing (e : Entry place ep s) (c : Exchange) (known : agrees s rf) :
    ∃ state, Cursor ep c place s rf state 31 (initialized ep) [] 31 ∧
      state.registers .a0 = domain .linux ep := by
  obtain ⟨s24, p24, tag⟩ := header e c known
  obtain ⟨s25, p25, r25, _⟩ := p24.advance e 25
    (by change pc s + 70#64 + 4#64 = pc s + 74#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s26, p26, r26, _⟩ := p25.advance e 26
    (by change pc s + 74#64 + 2#64 = pc s + 76#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s27, p27, r27, _⟩ := p26.advance e 27
    (by change pc s + 76#64 + 2#64 = pc s + 78#64; rw [BitVec.add_assoc]; rfl)
  have t0 : s27.registers .t0 = (family ep).toBitVec := by
    rw [r27, r26, r25]
    exact tag
  have t1 : s27.registers .t1 = 4#64 := by
    rw [r27]
    change s26.registers .zero + 4#64 = _
    rw [p26.zero, BitVec.zero_add]
  have eq : nextPC (pc s) 27 s27.registers =
      nextPC (pc s) 27 (control (layout ep s) c.replies 27) := by
    change (if (s27.registers .t0 == s27.registers .t1) == true then _ else _) = _
    rw [t0, t1]
    rfl
  cases ep with
  | ipv4 addr port =>
    have edge : nextPC (pc s) 27 s27.registers = sitePC (pc s) 31 := by
      rw [eq]
      change pc s + 78#64 + 12#64 = pc s + 90#64
      rw [BitVec.add_assoc]; rfl
    obtain ⟨_, done, regs, _⟩ := p27.advance e 31 edge (publicEdge := eq)
    refine ⟨_, done.loosen (by decide), ?_⟩
    rw [regs, r27, r26]
    change s25.registers .zero + 2#64 = 2#64
    rw [p25.zero, BitVec.zero_add]
  | ipv6 addr port =>
    have edge : nextPC (pc s) 27 s27.registers = sitePC (pc s) 28 := by
      rw [eq]
      change pc s + 78#64 + 4#64 = pc s + 82#64
      rw [BitVec.add_assoc]; rfl
    obtain ⟨s28, p28, r28, _⟩ := p27.advance e 28 edge (publicEdge := eq)
    obtain ⟨s29, p29, r29, _⟩ := p28.advance e 29
      (by change pc s + 82#64 + 2#64 = pc s + 84#64; rw [BitVec.add_assoc]; rfl)
    obtain ⟨s30, p30, r30, _⟩ := p29.advance e 30
      (by change pc s + 84#64 + 2#64 = pc s + 86#64; rw [BitVec.add_assoc]; rfl)
    have val : s30.registers .t0 = 6#64 := by
      rw [r30, r29, r28]
      exact t0
    have test : s30.registers .t1 = 6#64 := by
      rw [r30]
      change s29.registers .zero + 6#64 = _
      rw [p29.zero, BitVec.zero_add]
    have same : nextPC (pc s) 30 s30.registers =
        nextPC (pc s) 30 (control (layout (.ipv6 addr port) s) c.replies 30) := by
      change (if (s30.registers .t0 == s30.registers .t1) == false then _ else _) = _
      rw [val, test]
      rfl
    have last : nextPC (pc s) 30 s30.registers = sitePC (pc s) 31 := by
      rw [same]
      change pc s + 86#64 + 4#64 = pc s + 90#64
      rw [BitVec.add_assoc]; rfl
    obtain ⟨_, done, regs, _⟩ := p30.advance e 31 last (publicEdge := same)
    refine ⟨_, done, ?_⟩
    rw [regs, r30, r29]
    change s28.registers .zero + 10#64 = 10#64
    rw [p28.zero, BitVec.zero_add]

theorem socketCall (e : Entry place ep s) (c : Exchange) (known : agrees s rf) :
    ∃ state, Cursor ep c place s rf state 35 (initialized ep) [record s ep c .socket] 35 ∧
      state.registers .a0 = returned c.replies .socket := by
  obtain ⟨s31, p31, familyArg⟩ := routing e c known
  obtain ⟨s32, p32, r32, _⟩ := p31.advance e 32
    (by change pc s + 90#64 + 2#64 = pc s + 92#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s33, p33, r33, _⟩ := p32.advance e 33
    (by change pc s + 92#64 + 2#64 = pc s + 94#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s34, p34, r34, _⟩ := p33.advance e 34
    (by change pc s + 94#64 + 4#64 = pc s + 98#64; rw [BitVec.add_assoc]; rfl)
  have args : arguments place s34.machine .socket =
      request generic (scratch s) ep (allocated c.replies) .socket := by
    change Call.socket (readGPR s34.machine (r GPR.a7.number)) (readGPR s34.machine (r GPR.a0.number))
      (readGPR s34.machine (r GPR.a1.number)) (readGPR s34.machine (r GPR.a2.number)) = _
    simp only [readGPR_known p34.reached.regs, r34, r33, r32]
    change Call.socket (s31.registers .zero + 198#64) (s31.registers .a0)
      (s31.registers .zero + 2#64) (s31.registers .zero + 0#64) = _
    rw [p31.zero, familyArg, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
    rfl
  obtain ⟨last, result, regs, _⟩ := p34.trap e .socket 35 rfl rfl
    (by change pc s + 98#64 + 4#64 = pc s + 102#64; rw [BitVec.add_assoc]; rfl) args
  exact ⟨last, result, by rw [regs]; rfl⟩

end Discv5.ShellOpen.RISCV64.Linux
