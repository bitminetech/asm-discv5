import Proofs.Discv5ShellOpenRISCV64LinuxAcquire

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

open Discv5.ShellReceive.RISCV64.Linux (Outside)
open Discv5.ShellSockaddr.RISCV64.Linux (writeRAM_outside)

variable {ep : UDPEndpoint} {c : Exchange} {place : Placement} {s : Machine}
  {rf : Registers} {state after : RunState} {slot : Slot} {v : Surface}
  {log : List Receipt} {bound : Nat}

theorem Cursor.store32 (p : Cursor ep c place s rf state slot v log bound)
    (e : Entry place ep s) (dest : Slot) (src : GPR) (off : Nat) (imm : BitVec 12) (x : Address)
    (op : operation slot = .store src .stack imm .word)
    (normal : (siteAt slot).instr ≠ .ECALL ()) (notReturn : slot ≠ 96)
    (edge : fallthroughPC (pc s) slot = sitePC (pc s) dest)
    (word : state.registers src = x) (offset : imm.signExtend 64 = BitVec.ofNat 64 off)
    (lo : 64 ≤ off) (hi : off + 4 ≤ 200) (aligned : off % 4 = 0) :
    ∃ after, Cursor ep c place s rf after dest v log (bound + 1) ∧
      after.registers = state.registers ∧
      mappedBytes (memoryView place after.machine) (localBase s + BitVec.ofNat 64 off) 4 = x.truncate 32 := by
  let addr := localBase s + BitVec.ofNat 64 off
  have grant : StoreGranted s (some (addr, 4)) :=
    frameStoreGrant e (offset := off) (by simp) aligned (by omega)
  have stores : StoreGranted s ((operation slot).writeAddress state.registers) := by
    rw [op, Local.writeAddress, p.stack, offset]
    exact grant
  obtain ⟨after, step⟩ := continueAt e slot p.reached normal (by rw [op]; rfl)
    (by rw [op]; exact noLoad s) stores (by rw [op]; trivial) (fun eq => (notReturn eq).elim)
    (target := sitePC (pc s) dest) (by rw [nextPC, op]; exact edge)
    (by rw [op]; exact p.stack) (by rw [nextPC, nextPC, op]; rfl)
  have regs : after.registers = state.registers := by rw [step.registers, nextRegisters, op]; rfl
  have memory : after.machine.mem =
      (writeRAM state.machine (place.backing addr) 4 (x.truncate 32)).mem := by
    rw [step.memory, op]
    change (writeRAM state.machine (place.backing (state.registers .stack + imm.signExtend 64)) 4
      ((state.registers src).truncate 32)).mem = _
    rw [word, p.stack, offset]
  have limited : Outside place (Workspace s) state.machine.mem after.machine.mem := by
    intro a forbidden
    rw [memory]
    apply writeRAM_outside
    intro i fit same
    have access := grant addr 4 rfl
    have cont := e.contiguous addr 4 (by simp) (.inr (.inr ⟨access.1, fun j hj => by
      obtain ⟨region, member, inside⟩ := access.2 j hj
      exact ⟨region, by simp [member], inside⟩⟩))
    exact forbidden _ (Workspace.offset lo hi i fit) ((cont i fit).trans same.symm)
  refine ⟨after, ⟨step.reached, by rw [regs, p.stack], by rw [regs, p.source],
    by rw [regs, p.ctx], by rw [regs, p.event], saved_unchanged e p.saved limited,
    tail_unchanged e p.tail limited, output_unchanged e p.output limited,
    step.effects.trans p.receipts, ?_⟩, regs, writeChunk e (by simp) grant memory⟩
  rw [step.trace, List.length_append, List.length_singleton]
  exact Nat.add_le_add_right p.budget _

theorem stackRead (e : Entry place ep s) (off width : Nat) (fits : off + width ≤ 208) :
    readLoan place s (localBase s + BitVec.ofNat 64 off) width := by
  intro i hi
  have here := region_span (e.valid (frame s) (by simp [writableRegions])) fits i hi
  have loan : inRegions (readableRegions s) (localBase s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
    ⟨frame s, by simp [readableRegions], here⟩
  exact ⟨loan, e.read _ loan, e.ordinaryBacking _ ⟨frame s, by simp [writableRegions], here⟩⟩

theorem Cursor.arg0 (p : Cursor ep c place s rf state slot v log bound) :
    readGPR state.machine (r 10) = state.registers .a0 := readGPR_known p.reached.regs .a0

theorem Cursor.arg1 (p : Cursor ep c place s rf state slot v log bound) :
    readGPR state.machine (r 11) = state.registers .a1 := readGPR_known p.reached.regs .a1

theorem Cursor.arg2 (p : Cursor ep c place s rf state slot v log bound) :
    readGPR state.machine (r 12) = state.registers .a2 := readGPR_known p.reached.regs .a2

theorem Cursor.arg3 (p : Cursor ep c place s rf state slot v log bound) :
    readGPR state.machine (r 13) = state.registers .a3 := readGPR_known p.reached.regs .a3

theorem Cursor.arg4 (p : Cursor ep c place s rf state slot v log bound) :
    readGPR state.machine (r 14) = state.registers .a4 := readGPR_known p.reached.regs .a4

theorem Cursor.arg7 (p : Cursor ep c place s rf state slot v log bound) :
    readGPR state.machine (r 17) = state.registers .a7 := readGPR_known p.reached.regs .a7

theorem optionCall (e : Entry place ep s)
    (p42 : Cursor ep c place s rf state 42 v log bound)
    (fd : state.registers .s4 = (allocated c.replies).fd) :
    ∃ after, Cursor ep c place s rf after 50 v (log ++ [record s ep c .setOption]) (bound + 8) ∧
      after.registers .s4 = (allocated c.replies).fd ∧
      after.registers .a0 = returned c.replies .setOption := by
  obtain ⟨s43, p43, r43, stored⟩ := p42.store32 e 43 .zero 196 196 0
    rfl (by intro h; cases h) (by decide)
    (by change pc s + 122#64 + 2#64 = pc s + 124#64; rw [BitVec.add_assoc]; rfl)
    p42.zero rfl (by decide) (by decide) (by decide)
  obtain ⟨s44, p44, r44, m44⟩ := p43.advance e 44
    (by change pc s + 124#64 + 2#64 = pc s + 126#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s45, p45, r45, m45⟩ := p44.advance e 45
    (by change pc s + 126#64 + 4#64 = pc s + 130#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s46, p46, r46, m46⟩ := p45.advance e 46
    (by change pc s + 130#64 + 2#64 = pc s + 132#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s47, p47, r47, m47⟩ := p46.advance e 47
    (by change pc s + 132#64 + 2#64 = pc s + 134#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s48, p48, r48, m48⟩ := p47.advance e 48
    (by change pc s + 134#64 + 2#64 = pc s + 136#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s49, p49, r49, m49⟩ := p48.advance e 49
    (by change pc s + 136#64 + 4#64 = pc s + 140#64; rw [BitVec.add_assoc]; rfl)
  have mem : s49.machine.mem = s43.machine.mem := by rw [m49, m48, m47, m46, m45, m44]
  have word : mappedBytes (memoryView place s49.machine) (localBase s + 196#64) 4 = 0 := by
    have view : memoryView place s49.machine = memoryView place s43.machine := by
      unfold memoryView
      rw [mem]
    rw [view]
    exact stored
  have ptr : readGPR s49.machine (r 13) = localBase s + 196#64 := by
    rw [p49.arg3, r49, r48, r47, r46, r45, r44, r43]
    change state.registers .stack + 196#64 = _
    rw [p42.stack]
  have args : arguments place s49.machine .setOption =
      request generic (scratch s) ep (allocated c.replies) .setOption := by
    simp only [arguments]
    rw [ptr, word, p49.arg7,
      p49.arg0,
      p49.arg1,
      p49.arg2,
      p49.arg4,
      r49, r48, r47, r46, r45, r44, r43]
    change Call.setOption (state.registers .zero + 208#64) (state.registers .zero + state.registers .s4)
      (state.registers .zero + 41#64) (state.registers .zero + 26#64) _ (state.registers .zero + 4#64) _ = _
    simp only [p42.zero, fd, BitVec.zero_add]
    rfl
  have grant : trapLoan place s s49.machine .setOption := by
    unfold trapLoan
    rw [ptr]
    exact stackRead e 196 4 (by decide)
  obtain ⟨_, done, regs, _⟩ := p49.trap e .setOption 50 rfl rfl
    (by change pc s + 140#64 + 4#64 = pc s + 144#64; rw [BitVec.add_assoc]; rfl) args grant
  exact ⟨_, done, by rw [regs, r49, r48, r47, r46, r45, r44, r43]; exact fd, by rw [regs]; rfl⟩

end Discv5.ShellOpen.RISCV64.Linux
