
import Proofs.Discv5ShellReceiveX86_64LinuxReplay
import Proofs.Discv5ShellNowX86_64LinuxDeterminism

namespace Discv5.ShellReceive.X86_64.Linux

open X86

set_option maxRecDepth 4096

def nativeOffset (i : Slot) : Val := BitVec.ofNat 64 offsets[i.val]!

theorem offsets_injective : ∀ i j : Slot, nativeOffset i = nativeOffset j → i = j := by
  decide +kernel

theorem pcAt_injective (base : Val) {i j : Slot} (eq : pcAt base i = pcAt base j) : i = j :=
  offsets_injective i j ((BitVec.add_right_inj base).mp eq)

private theorem slot_not_clock : ∀ i : Slot, nativeOffset i ≠ (-(0x2a0 : Val)) := by decide +kernel
private theorem slot_not_endpoint : ∀ i : Slot, nativeOffset i ≠ (-(0x320 : Val)) := by decide +kernel

theorem ordinary_not_clock {base : Val} {i : Slot} : pcAt base i ≠ clockBase base := by
  intro eq
  rw [clockBase, BitVec.sub_eq_add_neg] at eq
  exact slot_not_clock i ((BitVec.add_right_inj base).mp eq)

theorem ordinary_not_endpoint {base : Val} {i : Slot} : pcAt base i ≠ endpointBase base := by
  intro eq
  rw [endpointBase, BitVec.sub_eq_add_neg] at eq
  exact slot_not_endpoint i ((BitVec.add_right_inj base).mp eq)

theorem clock_not_endpoint {base : Val} : clockBase base ≠ endpointBase base := by
  intro eq
  rw [clockBase, endpointBase, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg] at eq
  exact (by decide : -(0x2a0 : Val) ≠ -(0x320 : Val)) ((BitVec.add_right_inj base).mp eq)

private theorem user_not_poll {base : Val} {i : Slot} {insn : Instr}
    (native : instruction i = .user insn) : pcAt base i ≠ base + pollSite := by
  intro eq
  have idx : i = ⟨32, by decide⟩ := pcAt_injective base eq
  subst i
  exact Native.noConfusion native

private theorem user_not_receive {base : Val} {i : Slot} {insn : Instr}
    (native : instruction i = .user insn) : pcAt base i ≠ base + receiveSite := by
  intro eq
  have idx : i = ⟨54, by decide⟩ := pcAt_injective base eq
  subst i
  exact Native.noConfusion native

private theorem poll_not_receive {base : Val} : base + pollSite ≠ base + receiveSite := by
  intro eq
  exact (by decide : pollSite ≠ receiveSite) ((BitVec.add_right_inj base).mp eq)

private theorem fetched_user {s : Cpu} {i : Slot} {insn : Instr}
    (bytes : fetch s widths[i.val]! = bytesAt i)
    (decoded : decode (fetch s widths[i.val]!) = some (.user insn)) :
    instruction i = .user insn := by
  rw [bytes, image_decode] at decoded
  exact Option.some.inj decoded

/-- A deterministic caller prefix extends using the rest of the native
completion sequence in a finished replay. -/
theorem Replay.extend {base stop : Val} {s t u : Cpu}
    {trace other : List Observation} {effects rest actual : List Effect}
    (a : Replay base stop originalSP s trace effects t) (b : Replay base stop originalSP s other actual u)
    (joined : actual = effects ++ rest) (atU : u.rip = stop) :
    ∃ remaining, other = trace ++ remaining ∧ Replay base stop originalSP t remaining rest u := by
  induction a generalizing u other actual with
  | done =>
    cases joined
    exact ⟨other, rfl, b⟩
  | ordinary i instr live running pc bytes decoded retired tail ih =>
    have native := fetched_user bytes decoded
    cases b with
    | done => exact (running atU).elim
    | ordinary j instr' _ _ pc' bytes' decoded' retired' tail' =>
      have eq := pcAt_injective base (pc.symm.trans pc')
      subst j
      have equal := Native.user.inj (native.symm.trans (fetched_user bytes' decoded'))
      subst instr'
      rw [retired] at retired'
      rw [← retired'] at tail'
      obtain ⟨remaining, eq, run⟩ := ih tail' joined atU
      exact ⟨remaining, by rw [eq]; rfl, run⟩
    | clock _ pc' => exact (ordinary_not_clock (pc.symm.trans pc')).elim
    | endpoint pc' => exact (ordinary_not_endpoint (pc.symm.trans pc')).elim
    | poll _ _ _ pc' => exact (user_not_poll native (pc.symm.trans pc')).elim
    | recv _ _ _ pc' => exact (user_not_receive native (pc.symm.trans pc')).elim
  | clock completion pc running link stack completed tail ih =>
    cases b with
    | ordinary i _ _ _ pc' => exact (ordinary_not_clock (pc'.symm.trans pc)).elim
    | done => exact (running atU).elim
    | clock next _ _ _ _ completed' tail' =>
      injection joined with first joined
      injection first with same
      subst next
      obtain ⟨childState, childTrace⟩ :=
        Discv5.ShellNow.X86_64.Linux.Replay.unique completed.1 completed'.1 completed.2 completed'.2
      rw [← childState] at tail'
      obtain ⟨remaining, eq, run⟩ := ih tail' joined atU
      exact ⟨remaining, by rw [← childTrace, eq, List.append_assoc], run⟩
    | endpoint pc' => exact (clock_not_endpoint (pc.symm.trans pc')).elim
    | poll _ _ _ pc' =>
      exact (ordinary_not_clock (i := ⟨32, by decide⟩) (pc'.symm.trans pc)).elim
    | recv _ _ _ pc' =>
      exact (ordinary_not_clock (i := ⟨54, by decide⟩) (pc'.symm.trans pc)).elim
  | endpoint pc running link stack completed tail ih =>
    cases b with
    | done => exact (running atU).elim
    | ordinary _ _ _ _ pc' => exact (ordinary_not_endpoint (pc'.symm.trans pc)).elim
    | clock _ pc' => exact (clock_not_endpoint (pc'.symm.trans pc)).elim
    | endpoint _ _ _ _ completed' tail' =>
      obtain ⟨childState, childTrace⟩ := completed.unique completed'
      rw [← childState] at tail'
      obtain ⟨remaining, eq, run⟩ := ih tail' joined atU
      exact ⟨remaining, by rw [← childTrace, eq, List.append_assoc], run⟩
    | poll _ _ _ pc' =>
      exact (ordinary_not_endpoint (i := ⟨32, by decide⟩) (pc'.symm.trans pc)).elim
    | recv _ _ _ pc' =>
      exact (ordinary_not_endpoint (i := ⟨54, by decide⟩) (pc'.symm.trans pc)).elim
  | poll completion live running pc bytes number tail ih =>
    cases b with
    | done => exact (running atU).elim
    | clock _ pc' =>
      exact (ordinary_not_clock (i := ⟨32, by decide⟩) (pc.symm.trans pc')).elim
    | recv _ _ _ pc' => exact (poll_not_receive (pc.symm.trans pc')).elim
    | ordinary i _ _ _ pc' bytes' decoded' =>
      exact (user_not_poll (fetched_user bytes' decoded') (pc'.symm.trans pc)).elim
    | endpoint pc' =>
      exact (ordinary_not_endpoint (i := ⟨32, by decide⟩) (pc.symm.trans pc')).elim
    | poll next _ _ _ _ _ tail' =>
      injection joined with first joined
      injection first with same
      subst next
      obtain ⟨remaining, eq, run⟩ := ih tail' joined atU
      exact ⟨remaining, by rw [eq]; rfl, run⟩
  | recv completion live running pc bytes number tail ih =>
    cases b with
    | done => exact (running atU).elim
    | clock _ pc' =>
      exact (ordinary_not_clock (i := ⟨54, by decide⟩) (pc.symm.trans pc')).elim
    | poll _ _ _ pc' => exact (poll_not_receive (pc'.symm.trans pc)).elim
    | ordinary i _ _ _ pc' bytes' decoded' =>
      exact (user_not_receive (fetched_user bytes' decoded') (pc'.symm.trans pc)).elim
    | endpoint pc' =>
      exact (ordinary_not_endpoint (i := ⟨54, by decide⟩) (pc.symm.trans pc')).elim
    | recv next _ _ _ _ _ tail' =>
      injection joined with first joined
      injection first with same
      subst next
      obtain ⟨remaining, eq, run⟩ := ih tail' joined atU
      exact ⟨remaining, by rw [eq]; rfl, run⟩

/-- A finished replay determines the unique architectural state and trace
for the supplied ordered native clock, poll, and receive completions. -/
theorem Replay.unique {base stop : Val} {s t u : Cpu}
    {trace other : List Observation} {effects : List Effect}
    (a : Replay base stop originalSP s trace effects t) (b : Replay base stop originalSP s other effects u)
    (atT : t.rip = stop) (atU : u.rip = stop) : t = u ∧ trace = other := by
  obtain ⟨remaining, equalTrace, restRun⟩ := a.extend b (List.append_nil effects).symm atU
  cases restRun with
  | done => exact ⟨rfl, by simpa using equalTrace.symm⟩
  | ordinary _ _ _ running => exact (running atT).elim
  | endpoint _ running => exact (running atT).elim

inductive Receipt where
  | clock (c : Discv5.ShellNow.X86_64.Linux.ClockCompletion)
  | poll (c : PollCompletion)
  | receive (c : ReceiveCompletion)

def Effect.receipt : Effect → Receipt
  | .clock c => .clock c
  | .poll _ c => .poll c
  | .receive _ c => .receive c

/-- The native receipt sequence uniquely determines the full architectural
trace, including the call arguments computed by the decoded instructions. -/
theorem Replay.unique_receipts {base stop : Val} {s t u : Cpu}
    {trace other : List Observation} {effects actual : List Effect}
    (a : Replay base stop originalSP s trace effects t) (b : Replay base stop originalSP s other actual u)
    (joined : effects.map Effect.receipt = actual.map Effect.receipt)
    (atT : t.rip = stop) (atU : u.rip = stop) :
    t = u ∧ trace = other ∧ effects = actual := by
  induction a generalizing u other actual with
  | done =>
    cases b with
    | done => exact ⟨rfl, rfl, rfl⟩
    | ordinary _ _ _ running => exact (running atT).elim
    | endpoint _ running => exact (running atT).elim
    | clock | poll | recv => simp [List.map] at joined
  | ordinary i instr live running pc bytes decoded retired tail ih =>
    have native := fetched_user bytes decoded
    cases b with
    | done => exact (running atU).elim
    | ordinary j instr' _ _ pc' bytes' decoded' retired' tail' =>
      have eq := pcAt_injective base (pc.symm.trans pc')
      subst j
      have equal := Native.user.inj (native.symm.trans (fetched_user bytes' decoded'))
      subst instr'
      rw [retired] at retired'
      rw [← retired'] at tail'
      obtain ⟨out, eq, account⟩ := ih tail' joined atT atU
      exact ⟨out, by rw [eq], by rw [account]⟩
    | clock _ pc' => exact (ordinary_not_clock (pc.symm.trans pc')).elim
    | endpoint pc' => exact (ordinary_not_endpoint (pc.symm.trans pc')).elim
    | poll _ _ _ pc' => exact (user_not_poll native (pc.symm.trans pc')).elim
    | recv _ _ _ pc' => exact (user_not_receive native (pc.symm.trans pc')).elim
  | clock completion pc running link stack completed tail ih =>
    cases b with
    | ordinary i _ _ _ pc' => exact (ordinary_not_clock (pc'.symm.trans pc)).elim
    | done => exact (running atU).elim
    | clock next _ _ _ _ completed' tail' =>
      simp only [List.map_cons, List.cons.injEq, Effect.receipt] at joined
      obtain ⟨first, joined⟩ := joined
      injection first with same
      subst next
      obtain ⟨childState, childTrace⟩ :=
        Discv5.ShellNow.X86_64.Linux.Replay.unique completed.1 completed'.1 completed.2 completed'.2
      rw [← childState] at tail'
      obtain ⟨out, eq, account⟩ := ih tail' joined atT atU
      exact ⟨out, by rw [childTrace, eq], by rw [account]⟩
    | endpoint pc' => exact (clock_not_endpoint (pc.symm.trans pc')).elim
    | poll _ _ _ pc' =>
      exact (ordinary_not_clock (i := ⟨32, by decide⟩) (pc'.symm.trans pc)).elim
    | recv _ _ _ pc' =>
      exact (ordinary_not_clock (i := ⟨54, by decide⟩) (pc'.symm.trans pc)).elim
  | endpoint pc running link stack completed tail ih =>
    cases b with
    | done => exact (running atU).elim
    | ordinary _ _ _ _ pc' => exact (ordinary_not_endpoint (pc'.symm.trans pc)).elim
    | clock _ pc' => exact (clock_not_endpoint (pc'.symm.trans pc)).elim
    | endpoint _ _ _ _ completed' tail' =>
      obtain ⟨childState, childTrace⟩ := completed.unique completed'
      rw [← childState] at tail'
      obtain ⟨out, eq, account⟩ := ih tail' joined atT atU
      exact ⟨out, by rw [childTrace, eq], by rw [account]⟩
    | poll _ _ _ pc' =>
      exact (ordinary_not_endpoint (i := ⟨32, by decide⟩) (pc'.symm.trans pc)).elim
    | recv _ _ _ pc' =>
      exact (ordinary_not_endpoint (i := ⟨54, by decide⟩) (pc'.symm.trans pc)).elim
  | poll completion live running pc bytes number tail ih =>
    cases b with
    | done => exact (running atU).elim
    | clock _ pc' =>
      exact (ordinary_not_clock (i := ⟨32, by decide⟩) (pc.symm.trans pc')).elim
    | recv _ _ _ pc' => exact (poll_not_receive (pc.symm.trans pc')).elim
    | ordinary i _ _ _ pc' bytes' decoded' =>
      exact (user_not_poll (fetched_user bytes' decoded') (pc'.symm.trans pc)).elim
    | endpoint pc' =>
      exact (ordinary_not_endpoint (i := ⟨32, by decide⟩) (pc.symm.trans pc')).elim
    | poll next _ _ _ _ _ tail' =>
      simp only [List.map_cons, List.cons.injEq, Effect.receipt] at joined
      obtain ⟨first, joined⟩ := joined
      injection first with same
      subst next
      obtain ⟨out, eq, account⟩ := ih tail' joined atT atU
      exact ⟨out, by rw [eq], by rw [account]⟩
  | recv completion live running pc bytes number tail ih =>
    cases b with
    | done => exact (running atU).elim
    | clock _ pc' =>
      exact (ordinary_not_clock (i := ⟨54, by decide⟩) (pc.symm.trans pc')).elim
    | poll _ _ _ pc' => exact (poll_not_receive (pc'.symm.trans pc)).elim
    | ordinary i _ _ _ pc' bytes' decoded' =>
      exact (user_not_receive (fetched_user bytes' decoded') (pc'.symm.trans pc)).elim
    | endpoint pc' =>
      exact (ordinary_not_endpoint (i := ⟨54, by decide⟩) (pc.symm.trans pc')).elim
    | recv next _ _ _ _ _ tail' =>
      simp only [List.map_cons, List.cons.injEq, Effect.receipt] at joined
      obtain ⟨first, joined⟩ := joined
      injection first with same
      subst next
      obtain ⟨out, eq, account⟩ := ih tail' joined atT atU
      exact ⟨out, by rw [eq], by rw [account]⟩

end Discv5.ShellReceive.X86_64.Linux
