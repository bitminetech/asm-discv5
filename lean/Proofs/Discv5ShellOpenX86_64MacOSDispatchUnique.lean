import Proofs.Discv5ShellOpenX86_64MacOSPublish

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

variable {trace other : List Observation} {base stop sp : Val}

omit host in
theorem LoaderRun.unique {ns ks} (a : LoaderRun stop ns s trace t) (b : LoaderRun stop ks s other u)
    (same : ns = ks) : t = u ∧ trace = other := by
  induction a generalizing ks other u with
  | done =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | next => contradiction
  | next ins _ live running decoded retired tail ih =>
    cases b with
    | done => contradiction
    | next instr _ _ _ decoded' retired' tail' =>
      obtain ⟨width,rest⟩ := List.cons.inj same
      rw [← width,decoded] at decoded'
      cases Option.some.inj decoded'
      rw [retired] at retired'
      rw [← retired'] at tail'
      obtain ⟨rfl,rfl⟩ := ih tail' rest
      exact ⟨rfl,rfl⟩

theorem Dispatch.unique (a : Dispatch base stop sp flags op s trace t)
    (b : Dispatch base stop sp flags op s other u) : t = u ∧ trace = other := by
  cases a with
  | bound ready run =>
    cases b with
    | bound _ run' => exact run.unique run' rfl
    | lazy pending => rw [ready] at pending; contradiction
  | lazy pending run attached =>
    cases b with
    | bound ready => rw [ready] at pending; contradiction
    | lazy _ run' =>
      obtain ⟨rfl,rfl⟩ := run.unique run' rfl
      exact ⟨rfl,rfl⟩

end Discv5.ShellOpen.X86_64.MacOS
