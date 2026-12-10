import Proofs.Discv5SessionPutRISCV64Deterministic
import Requirements.Discv5SessionPutRISCV64Boundary

namespace Discv5.SessionPut.RISCV64

open LeanRV64D
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.StoreBE.RISCV64 (patchRAM)

/-- Evidence attached to each actual ISA transition of a chosen execution. -/
inductive PatchWalk (p : Placement) (initial : Machine) (base : Address) :
    Machine → List Access → Machine → Prop where
  | done (s : Machine) : PatchWalk p initial base s [] s
  | next {s t u : Machine} {e : Access} {tail : List Access}
      (original : Replay base (link initial) s [e] t)
      (patched : ∀ phys value, Peer p initial base phys →
        Replay base (link initial) (patchRAM s phys value) [e] (patchRAM t phys value))
      (rest : PatchWalk p initial base t tail u) :
      PatchWalk p initial base s (e :: tail) u

theorem PatchWalk.one {p : Placement} {initial s t : Machine} {base : Address} {e : Access}
    (original : Replay base (link initial) s [e] t)
    (patched : ∀ phys value, Peer p initial base phys →
      Replay base (link initial) (patchRAM s phys value) [e] (patchRAM t phys value)) :
    PatchWalk p initial base s [e] t :=
  .next original patched (.done _)

theorem PatchWalk.append {p : Placement} {initial s t u : Machine}
    {base : Address} {head tail : List Access}
    (first : PatchWalk p initial base s head t) (second : PatchWalk p initial base t tail u) :
    PatchWalk p initial base s (head ++ tail) u := by
  induction first with
  | done => exact second
  | next raw patched _ ih => exact .next raw patched (ih second)

theorem PatchWalk.raw {p : Placement} {initial s t : Machine} {base : Address} {events : List Access}
    (walk : PatchWalk p initial base s events t) :
    Replay base (link initial) s events t := by
  induction walk with
  | done => exact .done _
  | next raw _ _ rest => exact raw.append rest

theorem PatchWalk.patch_all {p : Placement} {initial s t : Machine} {base phys : Address}
    {events : List Access} (walk : PatchWalk p initial base s events t)
    (peer : Peer p initial base phys) (value : BitVec 8) :
    Replay base (link initial) (patchRAM s phys value) events (patchRAM t phys value) := by
  induction walk with
  | done => exact .done _
  | next _ patched _ rest => exact (patched _ _ peer).append rest

theorem PatchWalk.patch_drop {p : Placement} {initial s t u : Machine} {base phys : Address}
    {events head : List Access} (walk : PatchWalk p initial base s events t)
    (finished : t.regs.get? .PC = some (link initial))
    (prefixRun : Replay base (link initial) s head u) (peer : Peer p initial base phys) (value : BitVec 8) :
    Replay base (link initial) (patchRAM u phys value) (events.drop head.length) (patchRAM t phys value) := by
  induction walk generalizing head u with
  | done s =>
    cases prefixRun with
    | done => exact .done _
    | next running => exact (running finished).elim
  | @next s before final e tail raw patched rest ih =>
    cases prefixRun with
    | done => exact (patched _ _ peer).append (rest.patch_all peer value)
    | @next s u final e head running step left =>
      cases raw with
      | next originalRunning original restRaw =>
        cases restRaw
        obtain ⟨rfl, rfl⟩ := original.unique step
        exact ih finished left

end Discv5.SessionPut.RISCV64
