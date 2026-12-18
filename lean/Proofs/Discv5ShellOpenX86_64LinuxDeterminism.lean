import Proofs.Discv5ShellOpenX86_64LinuxPublish

namespace Discv5.ShellOpen.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Linux

open Discv5.ShellReceive.X86_64.Linux (fetch Native)

set_option maxRecDepth 5000

def nativeOffset (i : Slot) : Val := BitVec.ofNat 64 offsets[i.val]!

theorem offsets_injective : ∀ i j : Slot, nativeOffset i = nativeOffset j → i = j := by
  decide +kernel

theorem pcAt_injective (base : Val) {i j : Slot} (eq : pcAt base i = pcAt base j) : i = j :=
  offsets_injective i j ((BitVec.add_right_inj base).mp eq)

private theorem slot_not_sockaddr : ∀ i : Slot, nativeOffset i ≠ (-(416 : Val)) := by decide +kernel
private theorem slot_not_endpoint : ∀ i : Slot, nativeOffset i ≠ (-(272 : Val)) := by decide +kernel

theorem ordinary_not_sockaddr {base : Val} {i : Slot} : pcAt base i ≠ sockaddrBase base := by
  intro eq
  rw [sockaddrBase, BitVec.sub_eq_add_neg] at eq
  exact slot_not_sockaddr i ((BitVec.add_right_inj base).mp eq)

theorem ordinary_not_endpoint {base : Val} {i : Slot} : pcAt base i ≠ endpointBase base := by
  intro eq
  rw [endpointBase, BitVec.sub_eq_add_neg] at eq
  exact slot_not_endpoint i ((BitVec.add_right_inj base).mp eq)

theorem sockaddr_not_endpoint {base : Val} : sockaddrBase base ≠ endpointBase base := by
  intro eq
  rw [sockaddrBase, endpointBase, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg] at eq
  exact (by decide : -(416 : Val) ≠ -(272 : Val)) ((BitVec.add_right_inj base).mp eq)

def trapSlot : Operation → Slot
  | .socket => 32
  | .setOption => 45
  | .bind => 56
  | .name => 64
  | .close => 76

theorem trapPC (base : Val) (op : Operation) :
    base + BitVec.ofNat 64 (trapOffset op) = pcAt base (trapSlot op) := by cases op <;> rfl

theorem trapUnique {a b : Operation} (eq : trapSlot a = trapSlot b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

private theorem distinct {base : Val} {i : Slot} {op : Operation} {insn : Instr}
    (native : instruction i = .user insn) : pcAt base i ≠ pcAt base (trapSlot op) := by
  intro eq
  cases pcAt_injective base eq
  cases op <;> cases native

private theorem fetched_user {s : Cpu} {i : Slot} {insn : Instr}
    (bytes : fetch s widths[i.val]! = bytesAt i)
    (decoded : decode (fetch s widths[i.val]!) = some (.user insn)) :
    instruction i = .user insn := by
  rw [bytes, image_decode] at decoded
  exact Option.some.inj decoded

variable {c : Exchange} {flags : Operation → Val} {base stop originalSP : Val}
  {s t u : Cpu} {trace other : List Observation} {effects actual : List Receipt}

theorem Replay.extend (a : Replay c flags base stop originalSP s trace effects t)
    (b : Replay c flags base stop originalSP s other actual u) (atU : u.rip = stop) :
    ∃ suffix rest, other = trace ++ suffix ∧ actual = effects ++ rest ∧
      Replay c flags base stop originalSP t suffix rest u := by
  induction a generalizing u other actual with
  | done => exact ⟨other, actual, rfl, rfl, b⟩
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
      obtain ⟨suffix, rest, eq, logs, run⟩ := ih tail' atU
      exact ⟨suffix, rest, by rw [eq]; rfl, logs, run⟩
    | sockaddr pc' => exact (ordinary_not_sockaddr (pc.symm.trans pc')).elim
    | endpoint pc' => exact (ordinary_not_endpoint (pc.symm.trans pc')).elim
    | trap op _ _ pc' => exact (distinct native (pc.symm.trans (pc'.trans (trapPC _ op)))).elim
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
    | trap op _ _ pc' => exact (ordinary_not_sockaddr ((pc'.trans (trapPC _ op)).symm.trans pc)).elim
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
    | trap op _ _ pc' => exact (ordinary_not_endpoint ((pc'.trans (trapPC _ op)).symm.trans pc)).elim
  | trap op live running pc bytes tail ih =>
    rw [trapPC] at pc
    cases b with
    | done => exact (running atU).elim
    | ordinary _ _ _ _ pc' bytes' decoded' =>
      exact (distinct (fetched_user bytes' decoded') (pc'.symm.trans pc)).elim
    | sockaddr pc' => exact (ordinary_not_sockaddr (pc.symm.trans pc')).elim
    | endpoint pc' => exact (ordinary_not_endpoint (pc.symm.trans pc')).elim
    | trap op' _ _ pc' _ tail' =>
      rw [trapPC] at pc'
      cases trapUnique (pcAt_injective _ (pc.symm.trans pc'))
      obtain ⟨suffix, rest, eq, logs, run⟩ := ih tail' atU
      exact ⟨suffix, rest, by rw [eq]; rfl, by rw [logs]; rfl, run⟩

theorem Replay.atReturn (run : Replay c flags base stop originalSP s trace effects t)
    (ret : s.rip = stop) : s = t ∧ trace = [] ∧ effects = [] := by
  cases run with
  | done => exact ⟨rfl, rfl, rfl⟩
  | ordinary _ _ _ live | sockaddr _ live | endpoint _ live | trap _ _ live => exact (live ret).elim

theorem Finished.unique (first : Finished c flags s t trace effects)
    (second : Finished c flags s u other actual) :
    u = t ∧ other = trace ∧ actual = effects := by
  obtain ⟨_, _, tr, logs, run⟩ := first.1.extend second.1 second.2
  obtain ⟨same, rfl, rfl⟩ := run.atReturn first.2
  exact ⟨same.symm, tr.trans (List.append_nil _), logs.trans (List.append_nil _)⟩

end Discv5.ShellOpen.X86_64.Linux
