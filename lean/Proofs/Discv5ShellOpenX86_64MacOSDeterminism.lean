import Proofs.Discv5ShellOpenX86_64MacOSDispatchUnique

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

open Discv5.ShellReceive.X86_64.Linux (fetch)

set_option maxRecDepth 5000

def nativeOffset (i : Slot) : Val := BitVec.ofNat 64 offsets[i.val]!

omit host in
theorem offsets_injective : ∀ i j : Slot, nativeOffset i = nativeOffset j → i = j := by
  decide +kernel

omit host in
theorem pcAt_injective (base : Val) {i j : Slot} (eq : pcAt base i = pcAt base j) : i = j :=
  offsets_injective i j ((BitVec.add_right_inj base).mp eq)

omit host in
private theorem slot_not_sockaddr : ∀ i : Slot, nativeOffset i ≠ (-(384 : Val)) := by decide +kernel
omit host in
private theorem slot_not_endpoint : ∀ i : Slot, nativeOffset i ≠ (-(240 : Val)) := by decide +kernel

omit host in
theorem ordinary_not_sockaddr {base : Val} {i : Slot} : pcAt base i ≠ sockaddrBase base := by
  intro eq
  rw [sockaddrBase, BitVec.sub_eq_add_neg] at eq
  exact slot_not_sockaddr i ((BitVec.add_right_inj base).mp eq)

omit host in
theorem ordinary_not_endpoint {base : Val} {i : Slot} : pcAt base i ≠ endpointBase base := by
  intro eq
  rw [endpointBase, BitVec.sub_eq_add_neg] at eq
  exact slot_not_endpoint i ((BitVec.add_right_inj base).mp eq)

omit host in
theorem sockaddr_not_endpoint {base : Val} : sockaddrBase base ≠ endpointBase base := by
  intro eq
  rw [sockaddrBase, endpointBase, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg] at eq
  exact (by decide : -(384 : Val) ≠ -(240 : Val)) ((BitVec.add_right_inj base).mp eq)

def entryDelta (op : Operation) := (route .pinned op).stub - linkBase .pinned

omit host in
private theorem separateStub : ∀ i : Slot, ∀ op : Operation, nativeOffset i ≠ entryDelta op := by
  intro i op; revert i; cases op <;> decide +kernel

omit host in
theorem ordinary_not_stub {base : Val} {i : Slot} {op : Operation} : pcAt base i ≠ stub base op :=
  fun eq => separateStub i op ((BitVec.add_right_inj base).mp eq)

omit host in
theorem sockaddr_not_stub {base : Val} {op : Operation} : sockaddrBase base ≠ stub base op := by
  intro eq
  rw [sockaddrBase, BitVec.sub_eq_add_neg] at eq
  have bad : -(384 : Val) = entryDelta op := (BitVec.add_right_inj base).mp eq
  exact (show ∀ a : Operation, -(384 : Val) ≠ entryDelta a by intro a; cases a <;> decide +kernel) op bad

omit host in
theorem endpoint_not_stub {base : Val} {op : Operation} : endpointBase base ≠ stub base op := by
  intro eq
  rw [endpointBase, BitVec.sub_eq_add_neg] at eq
  have bad : -(240 : Val) = entryDelta op := (BitVec.add_right_inj base).mp eq
  exact (show ∀ a : Operation, -(240 : Val) ≠ entryDelta a by intro a; cases a <;> decide +kernel) op bad

omit host in
theorem stub_unique {base : Val} {a b : Operation} (eq : stub base a = stub base b) : a = b := by
  have separate : ∀ a b : Operation, entryDelta a = entryDelta b → a = b := by
    intro a b; cases a <;> cases b <;> decide +kernel
  exact separate _ _ ((BitVec.add_right_inj base).mp eq)

variable {c : Exchange} {flags : Clobbers} {base stop originalSP : Val}
  {s t u : Cpu} {trace other : List Observation} {effects actual : List Receipt}

theorem Replay.extend (a : Replay c flags base stop originalSP s trace effects t)
    (b : Replay c flags base stop originalSP s other actual u) (atU : u.rip = stop) :
    ∃ suffix rest, other = trace ++ suffix ∧ actual = effects ++ rest ∧
      Replay c flags base stop originalSP t suffix rest u := by
  induction a generalizing u other actual with
  | done => exact ⟨other, actual, rfl, rfl, b⟩
  | ordinary i instr live running pc bytes decoded retired tail ih =>
    cases b with
    | done => exact (running atU).elim
    | ordinary j instr' _ _ pc' bytes' decoded' retired' tail' =>
      have eq := pcAt_injective base (pc.symm.trans pc')
      subst j
      have equal := Option.some.inj (decoded.symm.trans decoded')
      subst instr'
      rw [retired] at retired'
      rw [← retired'] at tail'
      obtain ⟨suffix, rest, eq, logs, run⟩ := ih tail' atU
      exact ⟨suffix, rest, by rw [eq]; rfl, logs, run⟩
    | sockaddr pc' => exact (ordinary_not_sockaddr (pc.symm.trans pc')).elim
    | endpoint pc' => exact (ordinary_not_endpoint (pc.symm.trans pc')).elim
    | native _ pc' => exact (ordinary_not_stub (pc.symm.trans pc')).elim
  | sockaddr pc running link stack completed tail ih =>
    cases b with
    | done => exact (running atU).elim
    | ordinary _ _ _ _ pc' => exact (ordinary_not_sockaddr (pc'.symm.trans pc)).elim
    | endpoint pc' => exact (sockaddr_not_endpoint (pc.symm.trans pc')).elim
    | sockaddr _ _ _ _ completed' tail' =>
      obtain ⟨childState, childTrace⟩ := completed.unique completed'
      rw [← childState] at tail'
      obtain ⟨suffix, rest, eq, logs, run⟩ := ih tail' atU
      exact ⟨suffix, rest, by rw [← childTrace, eq, List.append_assoc], logs, run⟩
    | native _ pc' => exact (sockaddr_not_stub (pc.symm.trans pc')).elim
  | endpoint pc running link stack completed tail ih =>
    cases b with
    | done => exact (running atU).elim
    | ordinary _ _ _ _ pc' => exact (ordinary_not_endpoint (pc'.symm.trans pc)).elim
    | sockaddr pc' => exact (sockaddr_not_endpoint (pc'.symm.trans pc)).elim
    | endpoint _ _ _ _ completed' tail' =>
      obtain ⟨childState, childTrace⟩ := completed.unique completed'
      rw [← childState] at tail'
      obtain ⟨suffix, rest, eq, logs, run⟩ := ih tail' atU
      exact ⟨suffix, rest, by rw [← childTrace, eq, List.append_assoc], logs, run⟩
    | native _ pc' => exact (endpoint_not_stub (pc.symm.trans pc')).elim
  | native op pc running dispatch live target stack tail ih =>
    cases b with
    | done => exact (running atU).elim
    | ordinary _ _ _ _ pc' => exact (ordinary_not_stub (pc'.symm.trans pc)).elim
    | sockaddr pc' => exact (sockaddr_not_stub (pc'.symm.trans pc)).elim
    | endpoint pc' => exact (endpoint_not_stub (pc'.symm.trans pc)).elim
    | native op' pc' _ dispatch' _ _ _ tail' =>
      cases stub_unique (pc.symm.trans pc')
      obtain ⟨rfl,rfl⟩ := dispatch.unique dispatch'
      obtain ⟨suffix, rest, eq, logs, run⟩ := ih tail' atU
      exact ⟨suffix,rest,by rw [eq,List.append_assoc,List.cons_append], by rw [logs]; rfl,run⟩

theorem Replay.atReturn (run : Replay c flags base stop originalSP s trace effects t)
    (ret : s.rip = stop) : s = t ∧ trace = [] ∧ effects = [] := by
  cases run with
  | done => exact ⟨rfl, rfl, rfl⟩
  | ordinary _ _ _ live | sockaddr _ live | endpoint _ live | native _ _ live => exact (live ret).elim

theorem Finished.unique (first : Finished c flags s t trace effects)
    (second : Finished c flags s u other actual) :
    u = t ∧ other = trace ∧ actual = effects := by
  obtain ⟨_, _, tr, logs, run⟩ := first.1.extend second.1 second.2
  obtain ⟨same, rfl, rfl⟩ := run.atReturn first.2
  exact ⟨same.symm, tr.trans (List.append_nil _), logs.trans (List.append_nil _)⟩

end Discv5.ShellOpen.X86_64.MacOS
