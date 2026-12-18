import Proofs.Discv5ShellOpenX86_64WindowsSeparation

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellOpen.Linux (allocated)

open Discv5.ShellClose.Windows (ResourceState cleanupOutcome)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellReceive.X86_64.Linux (lea load store)
variable {owner : Nat} {r : ResourceState} {old : Option UInt32}

set_option maxRecDepth 5000

variable {origin : Cpu} {last final : Option UInt32}
  {trace other : List Observation} {effects actual : List Receipt}

theorem Runs.extend (e : Entry g ep origin)
    (a : Runs c flags origin s trace effects t old last)
    (b : Runs c flags origin s other actual u old final) (atU : u.rip = continuation origin) :
    ∃ suffix rest, other = trace ++ suffix ∧ actual = effects ++ rest ∧
      Runs c flags origin t suffix rest u last final := by
  induction a generalizing u other actual with
  | done => exact ⟨other, actual, rfl, rfl, b⟩
  | ordinary i instr live running pc bytes decoded retired tail ih =>
    cases b with
    | done => exact (running atU).elim
    | ordinary j instr' _ _ pc' bytes' decoded' retired' tail' =>
      cases pcAt_injective _ (pc.symm.trans pc')
      cases Option.some.inj (decoded.symm.trans decoded')
      cases retired.symm.trans retired'
      obtain ⟨suffix, rest, eq, logs, run⟩ := ih tail' atU
      exact ⟨suffix, rest, by rw [eq]; rfl, logs, run⟩
    | sockaddr pc' => exact (ordinary_not_sockaddr (pc.symm.trans pc')).elim
    | endpoint pc' => exact (ordinary_not_endpoint (pc.symm.trans pc')).elim
    | thunk _ _ _ pc' => exact (ordinary_not_stub (pc.symm.trans pc')).elim
    | native _ _ _ pc' => exact (ordinary_not_native e (pc.symm.trans pc')).elim
  | sockaddr pc running link stack completed tail ih =>
    cases b with
    | done => exact (running atU).elim
    | ordinary _ _ _ _ pc' => exact (ordinary_not_sockaddr (pc'.symm.trans pc)).elim
    | sockaddr pc' _ _ _ completed' tail' =>
      obtain ⟨childState, childTrace⟩ := completed.unique completed'
      rw [← childState] at tail'
      obtain ⟨suffix, rest, eq, logs, run⟩ := ih tail' atU
      exact ⟨suffix, rest, by rw [← childTrace, eq, List.append_assoc], logs, run⟩
    | endpoint pc' => exact (sockaddr_not_endpoint (pc.symm.trans pc')).elim
    | thunk _ _ _ pc' => exact (sockaddr_not_stub (pc.symm.trans pc')).elim
    | native _ _ _ pc' => exact (sockaddr_not_native e (pc.symm.trans pc')).elim
  | endpoint pc running link stack completed tail ih =>
    cases b with
    | done => exact (running atU).elim
    | ordinary _ _ _ _ pc' => exact (ordinary_not_endpoint (pc'.symm.trans pc)).elim
    | sockaddr pc' => exact (sockaddr_not_endpoint (pc'.symm.trans pc)).elim
    | endpoint pc' _ _ _ completed' tail' =>
      obtain ⟨childState, childTrace⟩ := completed.unique completed'
      rw [← childState] at tail'
      obtain ⟨suffix, rest, eq, logs, run⟩ := ih tail' atU
      exact ⟨suffix, rest, by rw [← childTrace, eq, List.append_assoc], logs, run⟩
    | thunk _ _ _ pc' => exact (endpoint_not_stub (pc.symm.trans pc')).elim
    | native _ _ _ pc' => exact (endpoint_not_native e (pc.symm.trans pc')).elim
  | thunk op live running pc bytes decoded retired tail ih =>
    cases b with
    | done => exact (running atU).elim
    | ordinary _ _ _ _ pc' => exact (ordinary_not_stub (pc'.symm.trans pc)).elim
    | sockaddr pc' => exact (sockaddr_not_stub (pc'.symm.trans pc)).elim
    | endpoint pc' => exact (endpoint_not_stub (pc'.symm.trans pc)).elim
    | thunk op' _ _ pc' _ _ retired' tail' =>
      cases stub_unique (pc.symm.trans pc')
      cases retired.symm.trans retired'
      obtain ⟨suffix, rest, eq, logs, run⟩ := ih tail' atU
      exact ⟨suffix, rest, by rw [eq]; rfl, logs, run⟩
    | native _ _ _ pc' => exact (stub_not_native e (pc.symm.trans pc')).elim
  | native op live running pc stack license tail ih =>
    cases b with
    | done => exact (running atU).elim
    | ordinary _ _ _ _ pc' => exact (ordinary_not_native e (pc'.symm.trans pc)).elim
    | sockaddr pc' => exact (sockaddr_not_native e (pc'.symm.trans pc)).elim
    | endpoint pc' => exact (endpoint_not_native e (pc'.symm.trans pc)).elim
    | thunk _ _ _ pc' => exact (stub_not_native e (pc'.symm.trans pc)).elim
    | native op' _ _ pc' _ _ tail' =>
      cases e.distinct _ _ (pc.symm.trans pc')
      obtain ⟨suffix, rest, eq, logs, run⟩ := ih tail' atU
      exact ⟨suffix, rest, by rw [eq]; rfl, by rw [logs]; rfl, run⟩

theorem Runs.atReturn (run : Runs c flags origin s trace effects t old last)
    (ret : s.rip = continuation origin) : s = t ∧ trace = [] ∧ effects = [] := by
  cases run with
  | done => exact ⟨rfl, rfl, rfl⟩
  | ordinary _ _ _ live | sockaddr _ live | endpoint _ live | thunk _ _ live | native _ _ live =>
    exact (live ret).elim

theorem Finished.unique (e : Entry g ep s) (first : Finished c flags s t trace effects)
    (second : Finished c flags s u other actual) :
    u = t ∧ other = trace ∧ actual = effects := by
  obtain ⟨_, _, tr, logs, run⟩ := first.1.choose_spec.extend e second.1.choose_spec second.2
  obtain ⟨same, rfl, rfl⟩ := run.atReturn first.2
  exact ⟨same.symm, tr.trans (List.append_nil _), logs.trans (List.append_nil _)⟩


end Discv5.ShellOpen.X86_64.Windows
