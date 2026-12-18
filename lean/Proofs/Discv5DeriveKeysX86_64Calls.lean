import Proofs.Discv5DeriveKeysX86_64CopyPublic

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

variable {t : Cpu} {b : Authority}
  {l : Resources layout s a} {k : Resources layout t b}

structure Followup where
  salt : List Discv5.Copy.X86_64.Observation
  extract : List Crypto.X86_64.Event
  label : List Discv5.Copy.X86_64.Observation
  ids : List Discv5.Copy.X86_64.Observation
  expand : List Crypto.X86_64.Event

def Success.followup (path : Success l u) : Followup :=
  ⟨path.saltEvents, path.extractEvents, path.labelEvents, path.idEvents, path.expandEvents⟩

def Route.calls {z : Cpu} : Route l u z → Option Followup
  | .reject .. => none
  | .publish path _ => some path.followup

def Sequence.calls (run : Sequence l u) :=
  (run.ecdhEvents, run.route.calls)

theorem Sequence.calls_public (one : Sequence l u) (two : Sequence k v)
    (p : Public s t) : one.calls = two.calls := by
  obtain ⟨initial, status⟩ := one.publicECDH two p
  refine Prod.ext initial ?_
  change one.route.calls = two.route.calls
  cases one.route with
  | reject bad _ _ _ =>
    cases two.route with
    | reject => rfl
    | publish right _ => exact (bad (status.trans right.scalarOK)).elim
  | publish left _ =>
    cases two.route with
    | reject bad _ _ _ => exact (bad (status.symm.trans left.scalarOK)).elim
    | publish right _ =>
      obtain ⟨salt, label, ids⟩ := left.copies_public right p
      simp only [Route.calls, Success.followup, salt, label, ids, left.extract_public right p,
        left.expand_public right p]

end Discv5.DeriveKeys.X86_64
