import Proofs.Discv5ShellCloseLinuxRISCV64Patch

namespace Discv5.ShellClose.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.ShellClose.Linux
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (Registers pc link)

/-- Each native edge carries the same edge with a disjoint peer byte changed.
Recording the relation edge-by-edge permits a peer action at any instruction. -/
inductive Tracked (place : Placement) (initial : Machine) (c : Completion) :
    Machine → List Observation → Machine → Prop where
  | done (s : Machine) : Tracked place initial c s [] s
  | next {s t u : Machine} {event : Observation} {tail : List Observation}
      (native : Replay c (pc initial) (link initial) s [event] t)
      (patched : ∀ a byte, Peer place initial a →
        Replay c (pc initial) (link initial) (patch s a byte) [event] (patch t a byte))
      (rest : Tracked place initial c t tail u) :
      Tracked place initial c s (event :: tail) u

theorem Tracked.append {place : Placement} {initial s t u : Machine} {c : Completion}
    {xs ys : List Observation} (left : Tracked place initial c s xs t) (right : Tracked place initial c t ys u) :
    Tracked place initial c s (xs ++ ys) u := by
  induction left with
  | done => exact right
  | next native patched rest ih => exact .next native patched (ih right)

theorem Tracked.replay {place : Placement} {initial s t : Machine} {c : Completion}
    {events : List Observation} (tracked : Tracked place initial c s events t) :
    Replay c (pc initial) (link initial) s events t := by
  induction tracked with
  | done => exact .done _
  | next native patched rest ih => exact native.append ih

theorem Tracked.commute {place : Placement} {initial s t : Machine} {c : Completion}
    {events : List Observation} (tracked : Tracked place initial c s events t)
    (a : Address) (byte : BitVec 8) (peer : Peer place initial a) :
    Replay c (pc initial) (link initial) (patch s a byte) events (patch t a byte) := by
  induction tracked with
  | done => exact .done _
  | next native patched rest ih => exact (patched a byte peer).append ih

theorem tracked_next {place : Placement} {c : Completion} {initial s updated : Machine}
    {owned : Option Socket} {table : DescriptorTable}
    (entry : Entry place owned table initial) (i : Slot) (rf : Registers) (atSite : Cursor place initial i rf s)
    (ordinary : i ≠ 6) (target : Address)
    (effect : (executeScalar (siteAt i).scalar).run (put s .nextPC (straight (pc initial) i)) =
      .ok (.Retire_Success ()) updated)
    (nextPC : updated.regs.get? .nextPC = some target)
    (independent : ∀ a byte, Peer place initial a →
      (executeScalar (siteAt i).scalar).run (put (patch s a byte) .nextPC (straight (pc initial) i)) =
      .ok (.Retire_Success ()) (patch updated a byte)) :
    Tracked place initial c s [observe (pc initial) i s] (put updated .PC target) := by
  refine .next (replay_next entry i rf atSite ordinary target effect nextPC) ?_ (.done _)
  intro a byte peer
  exact replay_next entry i rf (patch_cursor atSite byte peer) ordinary target (independent a byte peer) nextPC

end Discv5.ShellClose.LinuxRISCV64
