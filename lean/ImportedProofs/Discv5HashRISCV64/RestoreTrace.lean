import ImportedProofs.Discv5HashRISCV64.Exit

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Access restoreValue)

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

def restoredStates (base : Address) (saved : Nat → Address) (m : Machine) : Nat → Machine
  | 0 => m
  | i + 1 =>
    let next := restorePC base (i + 1)
    put (restoreValue (put (restoredStates base saved m i) .nextPC next) i (saved i)) .PC next

theorem restored_pc (base : Address) (saved : Nat → Address) (m : Machine)
    (initial : m.regs.get? .PC = some (restorePC base 0)) (i : Nat) :
    (restoredStates base saved m i).regs.get? .PC = some (restorePC base i) := by
  cases i with
  | zero => exact initial
  | succ i => exact read_put _ _ _

private def restoreTrace (linked : LinkedImage) (base : Address) (saved : Nat → Address) (m : Machine)
    (i n : Nat) : List Access :=
  match n with
  | 0 => []
  | rem + 1 =>
    if fit : i < 13 then
      observeSite base (restoredStates base saved m i) (restoreSite linked i fit) ::
        restoreTrace linked base saved m (i + 1) rem
    else []

theorem replay_restore_all {linked : LinkedImage} {m : Machine} {base : Address}
    (saved : Nat → Address) (initial : m.regs.get? .PC = some (restorePC base 0))
    (rights : ∀ i < 13, FetchRights linked base (restoredStates base saved m i))
    (reads : ∀ i < 13, let ready := put (restoredStates base saved m i) .nextPC (restorePC base (i + 1))
      (vmem_read (.Regidx 2) ((BitVec.ofNat 12 (8 * i)).signExtend 64) 8 (.Load .Data)
        false false false).run ready = .ok (.Ok (saved i)) ready) :
    LocalReplay linked base m (restoreTrace linked base saved m 0 13) (restoredStates base saved m 13) := by
  have walk (i n : Nat) (geometry : i + n ≤ 13) :
      LocalReplay linked base (restoredStates base saved m i) (restoreTrace linked base saved m i n)
        (restoredStates base saved m (i + n)) := by
    induction n generalizing i with
    | zero => exact .done _
    | succ n ih =>
      have fit : i < 13 := by omega
      have one := replay_restore i fit (rights i fit) (restored_pc base saved m initial i) (reads i fit)
      change LocalReplay linked base (restoredStates base saved m i) _
        (restoredStates base saved m (i+1)) at one
      have after := ih (i+1) (by omega)
      rw [show (i+1)+n = i+(n+1) by omega] at after
      simpa only [restoreTrace, dif_pos fit, List.singleton_append] using one.append after
  exact walk 0 13 (by decide)

end Discv5.Hash.RISCV64
