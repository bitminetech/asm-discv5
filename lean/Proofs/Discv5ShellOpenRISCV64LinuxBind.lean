import Proofs.Discv5ShellOpenRISCV64LinuxChildReplay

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

theorem bindCall (e : Entry place ep s)
    (p57 : Cursor ep c place s rf state 57 (initialized ep) log bound)
    (dest : Destination place s state ep)
    (fd : state.registers .s4 = (allocated c.replies).fd) :
    ∃ after, Cursor ep c place s rf after 62 (initialized ep) (log ++ [record s ep c .bind]) (bound + 5) ∧
      after.registers .s4 = (allocated c.replies).fd ∧
      after.registers .a0 = returned c.replies .bind := by
  obtain ⟨s58, p58, r58, m58⟩ := p57.advance e 58
    (by change pc s + 164#64 + 2#64 = pc s + 166#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s59, p59, r59, m59⟩ := p58.advance e 59
    (by change pc s + 166#64 + 2#64 = pc s + 168#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s60, p60, r60, m60⟩ := p59.advance e 60
    (by change pc s + 168#64 + 2#64 = pc s + 170#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s61, p61, r61, m61⟩ := p60.advance e 61
    (by change pc s + 170#64 + 4#64 = pc s + 174#64; rw [BitVec.add_assoc]; rfl)
  have mem : memoryView place s61.machine = memoryView place state.machine := by
    unfold memoryView
    rw [m61, m60, m59, m58]
  have addr : readGPR s61.machine (r 11) = (scratch s).address := by
    rw [p61.arg1, r61, r60]
    change s59.registers .stack + 64#64 = _
    rw [p59.stack]; rfl
  have len : readGPR s61.machine (r 12) = BitVec.ofNat 64 (bindBytes .linux ep).length := by
    rw [p61.arg2, r61, r60, r59, r58]
    change state.registers .zero + state.registers .a0 = _
    rw [p57.zero, BitVec.zero_add, dest.1]
  have size : (bindBytes .linux ep).length ≤ 28 := by rw [bindExtent]; split <;> decide
  have count : (readGPR s61.machine (r 12)).toNat = (bindBytes .linux ep).length := by
    rw [len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have args : arguments place s61.machine .bind =
      request generic (scratch s) ep (allocated c.replies) .bind := by
    simp only [arguments]
    rw [mem, count, addr, len, dest.2, p61.arg0, p61.arg7, r61, r60, r59, r58]
    change Call.bind (state.registers .zero + 200#64) (state.registers .zero + state.registers .s4) _ _ _ = _
    simp only [p57.zero, fd, BitVec.zero_add]
    rfl
  have grant : trapLoan place s s61.machine .bind := by
    unfold trapLoan
    rw [addr, count]
    exact stackRead e 64 _ (by omega)
  obtain ⟨_, done, regs, _⟩ := p61.trap e .bind 62 rfl rfl
    (by change pc s + 174#64 + 4#64 = pc s + 178#64; rw [BitVec.add_assoc]; rfl) args grant
  exact ⟨_, done, by rw [regs, r61, r60, r59, r58]; exact fd, by rw [regs]; rfl⟩

def Bound (ep : UDPEndpoint) (c : Exchange) (place : Placement) (s : Machine) (rf : Registers) : Prop :=
  Configured ep c place s rf ∧ c.replies.bind = .ok () ∧
    ∃ u, Cursor ep c place s rf u 65 (initialized ep) (throughBind s ep c) 98 ∧
      u.registers .s4 = (allocated c.replies).fd

theorem boundOrFailed (e : Entry place ep s) (known : agrees s rf)
    (env : Available ep owner resources c) (config : Configured ep c place s rf) :
    Done ep c place s rf ∨ Bound ep c place s rf := by
  obtain ⟨_, p53, fd⟩ := config.2.2
  obtain ⟨_, start, keep⟩ := enterChild e p53
  obtain ⟨_, p57, dest, childFd⟩ := runChild e start
  obtain ⟨_, a, handle, raw⟩ := bindCall e p57 dest (childFd.trans (keep.trans fd))
  obtain ⟨mid, b, actual, retained⟩ := bindBranch e a raw
  have valid := env.ready.bind
  have resultReg := actual.trans raw
  cases reply : c.replies.bind with
  | error code =>
    rw [reply] at valid
    simp only [returned, reply, result] at b resultReg
    rw [if_pos (errorCase (err := code) valid).1] at b
    have exit := cleanup e known b (retained.trans handle) (errorWord code) resultReg (by decide)
    left
    obtain ⟨out, receiptEq⟩ := configuredResult config
    unfold Done
    rw [out, receiptEq]
    simp only [bindSocket, reply, afterBind, rollback, winsock, dropStartup,
      Bool.false_eq_true, ↓reduceIte, issue, Bool.false_and, List.map_cons, List.map_nil]
    rw [List.append_assoc] at exit
    exact exit
  | ok val =>
    cases val
    simp only [returned, reply, result] at b
    exact .inr ⟨config, reply, mid, b, retained.trans handle⟩

end Discv5.ShellOpen.RISCV64.Linux
