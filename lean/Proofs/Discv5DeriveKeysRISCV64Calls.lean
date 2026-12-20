import Proofs.Discv5DeriveKeysRISCV64CopyPublic

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

variable {t : CPU}
  {l : Resources layout s} {k : Resources layout t}

structure Followup where
  salt : List Discv5.Copy.RISCV64.Access
  extract : List (List Crypto.RISCV64.Access)
  label : List Discv5.Copy.RISCV64.Access
  ids : List Discv5.Copy.RISCV64.Access
  expand : List (List Crypto.RISCV64.Access)

def Success.followup (path : Success l u) : Followup :=
  ⟨path.saltEvents, path.extractEvents, path.labelEvents, path.idEvents, path.expandEvents⟩

def Route.calls {z : CPU} : Route l u z → Option Followup
  | .reject .. => none
  | .publish path _ => some path.followup

def Sequence.calls (run : Sequence l u) :=
  (run.ecdhEvents, run.route.calls)

theorem Sequence.calls_public (one : Sequence l u) (two : Sequence k v)
    (p : Public s t) {machine : RegisterMachine}
    (profile : Discv5.Reseed.RISCV64.UserDecodeProfile machine) : one.calls = two.calls := by
  obtain ⟨initial, status⟩ := one.publicECDH two p profile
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

end Discv5.DeriveKeys.RISCV64
