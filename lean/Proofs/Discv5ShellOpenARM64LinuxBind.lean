import Proofs.Discv5ShellOpenARM64LinuxSockaddr

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Exchange}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

theorem prepareAddress (e : Entry ep s) (p : Path s c t u (initial ep) 47 n effects) :
    ∃ z, Path s c t z (initial ep) 51 (n + 28) effects ∧ Destination s z ep ∧
      z.readReg64 (.gpr 22) = u.readReg64 (.gpr 22) := by
  have a47 := p.next (z := (p.state.writeReg64 .x0 (p.state.readReg64 (.gpr 19))).advancePC)
    e 48 (.logicalShift .W64 .ORR .x0 .xzr (.gpr 19) .LSL 0) (by decide +kernel) (by decide)
    (moved s.pc p.state .x0 (.gpr 19)) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have tag := a47.contextTag e 1 49 (by decide +kernel) (by decide) (.inr rfl)
  have a49 := tag.next (z := (tag.state.writeReg64 .x2 ((tag.state.readReg64 .sp) + 64#64)).advancePC)
    e 50 (.addSubImm .W64 .ADD .x2 .sp 64 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc tag.state .x2 .sp 64) rfl rfl rfl rfl rfl rfl rfl (by decide)
  let start := (a49.state.writeReg64 .lr (pcAt s.pc 51)).setPC (sockaddrBase s.pc)
  have step : (userProgram s.pc).evalInst (.bl (-680)) a49.state = start := by
    change (a49.state.writeReg64 .lr (a49.state.pc + 4#64)).setPC (a49.state.pc + (-680#64)) = _
    have pos : a49.state.pc = pcAt s.pc 50 := a49.pc
    rw [pos]
    simp only [start, pcAt, sockaddrBase, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have args : SockaddrInput s start ep :=
    ⟨rfl, rfl, p.work.inputAddr, rfl, by change u.sp + 64#64 = _; rw [p.work.stack]; rfl⟩
  have w : Working s start (initial ep) := a49.work.same rfl a49.work.running rfl rfl rfl rfl
  obtain ⟨last, adapter, value, keep⟩ := socketAdapter e w args c
  have one := retire (c := c) e a49.work.frame a49.pc a49.work.running (by decide +kernel) (by decide) step
    (progress := by
      have next := congrArg State.pc step
      exact next.symm)
  obtain ⟨_, initialRun, len⟩ := a49.run
  obtain ⟨_, childRun, childLen⟩ := adapter.run
  have replay := (initialRun.append one).append childRun
  rw [List.append_nil, List.append_nil] at replay
  exact ⟨last, ⟨adapter.work, adapter.pc, _, replay, by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩, value, keep⟩

theorem bindCall (e : Entry ep s) (p : Path s c t u (initial ep) 51 n effects)
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) (dest : Destination s u ep) :
    ∃ z, Path s c t z (initial ep) 56 (n + 5) (effects ++ [record s ep c .bind]) ∧
      z.readReg64 (.gpr 22) = (allocated c.replies).fd ∧ z.readReg64 .x0 = returned c.replies .bind := by
  have a51 := p.next (z := (p.state.writeReg64 .x2 (p.state.readReg64 .x0)).advancePC)
    e 52 (.logicalShift .W64 .ORR .x2 .xzr .x0 .LSL 0) (by decide +kernel) (by decide)
    (moved s.pc p.state .x2 .x0) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a52 := a51.next (z := (a51.state.writeReg64 .x0 (a51.state.readReg64 (.gpr 22))).advancePC)
    e 53 (.logicalShift .W64 .ORR .x0 .xzr (.gpr 22) .LSL 0) (by decide +kernel) (by decide)
    (moved s.pc a51.state .x0 (.gpr 22)) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a53 := a52.next (z := (a52.state.writeReg64 .x1 ((a52.state.readReg64 .sp) + 64#64)).advancePC)
    e 54 (.addSubImm .W64 .ADD .x1 .sp 64 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc a52.state .x1 .sp 64) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a54 := a53.next (z := (a53.state.writeReg64 (.gpr 8) 200).advancePC)
    e 55 (.moveWide .W64 .MOVZ (.gpr 8) 200 0) (by decide +kernel) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have length := bindExtent .linux ep
  have size : (bindBytes .linux ep).length ≤ 28 := by rw [length]; split <;> decide
  have count : (u.readReg64 .x0).toNat = (bindBytes .linux ep).length := by
    rw [dest.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have args : arguments a54.state .bind = request generic (scratch s) ep (allocated c.replies) .bind := by
    change Call.bind 200 (u.readReg64 (.gpr 22)) (u.sp + 64#64) (u.readReg64 .x0)
      ((List.range (u.readReg64 .x0).toNat).map fun i =>
        UInt8.ofBitVec (u.mem.read8 (u.sp + 64#64 + BitVec.ofNat 64 i))) = _
    rw [fd, count, p.work.stack, dest.1]
    exact congrArg (Call.bind 200 (allocated c.replies).fd (scratch s).address
      (BitVec.ofNat 64 (bindBytes .linux ep).length)) dest.2
  have loan : TrapLoan s a54.state .bind := by
    change ReadLoan s a54.state (u.sp + 64#64) (u.readReg64 .x0).toNat
    rw [p.work.stack, count]
    exact local_read_loan e a54.work.frame (off := 64) (by omega)
  exact ⟨_, Path.trap .bind a54 e 56 (by decide) args (by decide) loan, fd, rfl⟩

theorem configuredResult (config : Configured ep s c) :
    (reference .linux ep c.replies).output =
      (bindSocket .linux ep c.replies (allocated c.replies)).output ∧
    nativeTrace generic (scratch s) ep c = beforeBind s ep c ++
      (.bind :: afterBind c.replies : List Operation).map (record s ep c) := by
  obtain ⟨⟨h, got⟩, dual, _⟩ := config
  unfold reference nativeTrace beforeBind schedule record
  by_cases v6 : family ep = 6
  · simp only [winsock, darwin, Bool.false_eq_true, ↓reduceIte, got, acquire, issue, setFamily, v6,
      dual v6, setMode, allocated, afterAcquire, prefixOps, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, and_self]
  · simp only [winsock, darwin, Bool.false_eq_true, ↓reduceIte, got, acquire, issue, setFamily, v6,
      setMode, allocated, afterAcquire, prefixOps, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, and_self]

def throughBind (s : State) (ep : UDPEndpoint) (c : Exchange) :=
  beforeBind s ep c ++ [record s ep c .bind]

def Bound (ep : UDPEndpoint) (s : State) (c : Exchange) : Prop :=
  Configured ep s c ∧ c.replies.bind = .ok () ∧
    ∃ u, Path s c s u (initial ep) 58 82 (throughBind s ep c) ∧
      u.readReg64 (.gpr 22) = (allocated c.replies).fd

theorem boundOrFailed {owner : Nat} {r : ResourceState} (e : Entry ep s)
    (env : Available ep owner r c) (config : Configured ep s c) : Done ep s c ∨ Bound ep s c := by
  obtain ⟨u, p, fd⟩ := config.2.2
  obtain ⟨_, a, dest, keep⟩ := prepareAddress e p
  obtain ⟨mid, b, handle, raw⟩ := bindCall e a (keep.trans fd) dest
  have valid := env.ready.bind
  unfold returned at raw
  cases reply : c.replies.bind with
  | error code =>
    rw [reply] at raw valid
    have d := b.testError e 57 72 60 true (by decide +kernel) (by decide) (by decide +kernel)
      (by rw [raw]; exact errorTaken (code := code) valid) (by decide)
      (by change failed c.replies.bind = _; rw [reply]; rfl)
    have exit := cleanup e d handle (errorWord code) raw (bound := 160) (by decide)
    left
    obtain ⟨out, log⟩ := configuredResult config
    unfold Done
    rw [out, log]
    simp only [bindSocket, reply, afterBind, rollback, winsock, dropStartup,
      Bool.false_eq_true, ↓reduceIte, issue, Bool.false_and, List.map_cons, List.map_nil]
    rw [List.append_assoc] at exit
    exact exit
  | ok val =>
    cases val
    rw [reply] at raw
    have d := b.testError e 57 58 60 false (by decide +kernel) (by decide) (by decide +kernel)
      (by rw [raw]; change decide (2^64 ≤ (0#64).toNat + 4095) = false; decide +kernel) (by decide)
      (by change failed c.replies.bind = _; rw [reply]; rfl)
    exact .inr ⟨config, reply, d.state, d, handle⟩

end Discv5.ShellOpen.ARM64.Linux
