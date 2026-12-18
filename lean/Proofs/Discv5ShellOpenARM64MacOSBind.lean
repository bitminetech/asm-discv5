import Proofs.Discv5ShellOpenARM64MacOSSockaddr

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

open Discv5.ShellOpen.Linux (allocated)

theorem prepareAddress (e : Entry ep s) (p : Path s c t u (initial ep) 45 n effects) :
    ∃ z, Path s c t z (initial ep) 49 (n + 28) effects ∧ Destination s z ep ∧
      z.readReg64 (.gpr 22) = u.readReg64 (.gpr 22) ∧
      z.readReg64 (.gpr 24) = u.readReg64 (.gpr 24) := by
  have a47 := p.next (z := (p.state.writeReg64 .x0 (p.state.readReg64 (.gpr 19))).advancePC)
    e 46 (.logicalShift .W64 .ORR .x0 .xzr (.gpr 19) .LSL 0) (by decide +kernel) (by decide)
    (moved s.pc p.state .x0 (.gpr 19)) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have tag := a47.contextTag e 1 47 (by decide +kernel) (by decide) (.inr rfl)
  have a49 := tag.next (z := (tag.state.writeReg64 .x2 ((tag.state.readReg64 .sp) + 64#64)).advancePC)
    e 48 (.addSubImm .W64 .ADD .x2 .sp 64 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc tag.state .x2 .sp 64) rfl rfl rfl rfl rfl rfl rfl (by decide)
  let start := (a49.state.writeReg64 .lr (pcAt s.pc 49)).setPC (sockaddrBase s.pc)
  have step : (userProgram s.pc).evalInst (.bl (-688)) a49.state = start := by
    change (a49.state.writeReg64 .lr (a49.state.pc + 4#64)).setPC (a49.state.pc + (-688#64)) = _
    have pos : a49.state.pc = pcAt s.pc 48 := a49.pc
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

theorem bindCall (e : Entry ep s) (p : Path s c s u (initial ep) 49 n effects)
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) (dest : Destination s u ep)
    (tls : TLS u) (unused : .bind ∉ visited effects) :
    ∃ z, Path s c s z (initial ep) 53 (n + 17) (effects ++ [record s ep c .bind]) ∧
      z.readReg64 (.gpr 22) = (allocated c.replies).fd ∧ TLS z ∧
      z.readReg32 .x0 = (returned c.toExchange .bind).truncate 32 ∧
      z.mem.read32 host.tls = errno c.toExchange .bind := by
  have a51 := p.next (z := (p.state.writeReg64 .x2 (p.state.readReg64 .x0)).advancePC)
    e 50 (.logicalShift .W64 .ORR .x2 .xzr .x0 .LSL 0) (by decide +kernel) (by decide)
    (moved s.pc p.state .x2 .x0) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a52 := a51.next (z := (a51.state.writeReg64 .x0 ((a51.state.readReg32 (.gpr 22)).zeroExtend 64)).advancePC)
    e 51 (.logicalShift .W32 .ORR .x0 .xzr (.gpr 22) .LSL 0) (by decide +kernel) (by decide)
    (moved32 s.pc a51.state .x0 (.gpr 22)) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a53 := a52.next (z := (a52.state.writeReg64 .x1 ((a52.state.readReg64 .sp) + 64#64)).advancePC)
    e 52 (.addSubImm .W64 .ADD .x1 .sp 64 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc a52.state .x1 .sp 64) rfl rfl rfl rfl rfl rfl rfl (by decide)
  let g := gate s a53.state c .bind
  let len := (bindBytes .macos ep).length
  have length := bindExtent .macos ep
  have size : len ≤ 28 := by unfold len; rw [length]; split <;> decide
  have ptr : g.readReg64 .x1 = (scratch s).address :=
    (gate_saved s a53.state c .bind 1 (by decide)).trans (congrArg (· + 64#64) p.work.stack)
  have count : (g.readReg64 .x2).truncate 32 = BitVec.ofNat 32 len := by
    have arg : g.readReg64 .x2 = u.readReg64 .x0 := gate_saved s a53.state c .bind 2 (by decide)
    rw [arg, dest.1]
    simp [BitVec.truncate, len]
  have small : (BitVec.ofNat 32 len).toNat = len := Nat.mod_eq_of_lt (by omega)
  have bytes : (List.range len).map (fun i =>
      UInt8.ofBitVec (g.mem.read8 ((scratch s).address + BitVec.ofNat 64 i))) = bindBytes .macos ep := by
    refine Eq.trans ?_ dest.2
    apply List.map_congr_left
    intro i hi
    have inside : (frame s).Contains ((scratch s).address + BitVec.ofNat 64 i) :=
      local_span e (off := 64) (width := len) (by omega) i (List.mem_range.mp hi)
    have saved : g.mem.cells ((scratch s).address + BitVec.ofNat 64 i) = u.mem.cells _ :=
      gate_memory e a53.state c .bind inside
    simp only [Memory.read8, saved]
  have args : arguments g .bind = request (scratch s) ep (allocated c.replies) .bind := by
    have arg : g.readReg64 .x0 = ((u.readReg64 (.gpr 22)).truncate 32).zeroExtend 64 :=
      gate_saved s a53.state c .bind 0 (by decide)
    simp only [arguments, arg, fd, count, ptr, small, bytes, request]
    simp [len, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have loan : NativeLoan s g .bind := by
    change ReadLoan s g (g.readReg64 .x1) ((g.readReg64 .x2).truncate 32).toNat
    rw [ptr,count,small]
    exact local_read_loan e (gate_work e a53.work c .bind).frame (off := 64) (by omega)
  have run := Path.call .bind a53 e (allocated c.replies) unused args loan
  exact ⟨_, run, (finish_kept _ _ _ _ 22 (by decide)).trans fd,
    (finish_kept _ _ _ _ 24 (by decide)).trans tls, finish_result _ _ _ _, local_read32 _ _ _⟩

omit host in
theorem priorOps (s : State) (ep : UDPEndpoint) (c : Environment) :
    visited (beforeBind s ep c) = prefixOps ep := visited_receipts _ _ _ _ _

theorem configuredResult (config : Configured ep s c) :
    (reference .macos ep c.replies).output =
      (bindSocket .macos ep c.replies (allocated c.replies)).output ∧
    nativeTrace (scratch s) ep c.toExchange = beforeBind s ep c ++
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

def throughBind (s : State) (ep : UDPEndpoint) (c : Environment) :=
  beforeBind s ep c ++ [record s ep c .bind]

def Bound (ep : UDPEndpoint) (s : State) (c : Environment) : Prop :=
  Configured ep s c ∧ c.replies.bind = .ok () ∧
    ∃ u, Path s c s u (initial ep) 54 130 (throughBind s ep c) ∧
      u.readReg64 (.gpr 22) = (allocated c.replies).fd ∧ TLS u

theorem boundOrFailed {owner : Nat} {r : ResourceState} (e : Entry ep s)
    (_env : Available ep owner r c) (config : Configured ep s c) : Done ep s c ∨ Bound ep s c := by
  obtain ⟨u, p, fd, tls⟩ := config.2.2
  obtain ⟨_, a, dest, keep, saved⟩ := prepareAddress e p
  obtain ⟨mid, b, handle, live, raw, err⟩ := bindCall e a (keep.trans fd) dest (saved.trans tls)
    (by rw [priorOps]; unfold prefixOps; split <;> simp)
  unfold returned at raw
  cases reply : c.replies.bind with
  | error code =>
    have d := b.sign e 52 66 true (by decide +kernel)
      (by rw [raw,reply]; change (0xffffffff#32).getLsbD 31 = true; decide +kernel) (by decide)
      (by change failed c.replies.bind = _; rw [reply]; rfl)
    have exit := cleanup e d handle code live (err.trans (errno_failure (by simp [failureCode, reply, errorOf])))
      (by unfold beforeBind prefixOps; split <;> simp [visited, record, receipt, observed, request, Call.operation])
      (bound := 256) (by decide)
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
    have d := b.sign e 52 54 false (by decide +kernel)
      (by rw [raw,reply]; change (0#32).getLsbD 31 = false; decide +kernel) (by decide)
      (by change failed c.replies.bind = _; rw [reply]; rfl)
    exact .inr ⟨config, reply, d.state, d, handle, live⟩

end Discv5.ShellOpen.ARM64.MacOS
