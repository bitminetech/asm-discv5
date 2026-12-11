import Proofs.Discv5NodeAddRISCV64RootPeer

namespace Discv5.NodeAdd.RISCV64

open Discv5.Baseline
open Discv5.Bucket.RISCV64 (Access)

inductive StackDepthPath (delta : Access → Address) : Nat → List Access → Nat → Prop where
  | done {n} (bounded : n ≤ 256) : StackDepthPath delta n [] n
  | next {n m endDepth e tail} (bounded : n ≤ 256)
      (motion : -(BitVec.ofNat 64 n) + delta e = -(BitVec.ofNat 64 m))
      (rest : StackDepthPath delta m tail endDepth) : StackDepthPath delta n (e :: tail) endDepth

theorem StackDepthPath.append {delta : Access → Address} {n m z : Nat} {front tail : List Access}
    (first : StackDepthPath delta n front m) (second : StackDepthPath delta m tail z) :
    StackDepthPath delta n (front ++ tail) z := by
  induction first with
  | done => exact second
  | next bound motion _ ih => exact .next bound motion (ih second)

theorem StackDepthPath.fixed {delta : Access → Address} {n : Nat} {trace : List Access}
    (bounded : n ≤ 256) (unchanged : ∀ e ∈ trace, delta e = 0#64) :
    StackDepthPath delta n trace n := by
  induction trace with
  | nil => exact .done bounded
  | cons e tail ih =>
    exact .next bounded (by rw [unchanged e List.mem_cons_self,BitVec.add_zero])
      (ih (fun f found => unchanged f (List.mem_cons_of_mem _ found)))

theorem StackDepthPath.startBound {delta : Access → Address} {n m : Nat} {trace : List Access}
    (path : StackDepthPath delta n trace m) : n ≤ 256 := by
  cases path <;> assumption

theorem StackDepthPath.split {delta : Access → Address} {n z : Nat} {front tail : List Access}
    (path : StackDepthPath delta n (front ++ tail) z) :
    ∃ m, StackDepthPath delta n front m ∧ StackDepthPath delta m tail z := by
  induction front generalizing n with
  | nil => exact ⟨n,.done path.startBound,path⟩
  | cons event front ih =>
    cases path with
    | next bound motion rest =>
      obtain ⟨m,first,second⟩ := ih rest
      exact ⟨m,.next bound motion first,second⟩

theorem StackDepthPath.fixedEnd {delta : Access → Address} {n z : Nat} {trace : List Access}
    (path : StackDepthPath delta n trace z) (unchanged : ∀ e ∈ trace, delta e = 0#64) :
    z = n := by
  induction path with
  | done => rfl
  | @next n m z e tail bound motion rest ih =>
    rw [unchanged e List.mem_cons_self,BitVec.add_zero] at motion
    have bounds := rest.startBound
    have eq : m = n := by
      have values := congrArg (fun v : Address => (-v).toNat) motion
      simpa only [BitVec.neg_neg,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
        Nat.mod_eq_of_lt (show m < 2^64 by omega)] using values.symm
    exact (ih (fun f seen => unchanged f (List.mem_cons_of_mem _ seen))).trans eq

theorem stack_path_register {a d : Address} {n m : Nat}
    (motion : -(BitVec.ofNat 64 n) + d = -(BitVec.ofNat 64 m)) :
    (a - BitVec.ofNat 64 n) + d = a - BitVec.ofNat 64 m := by
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,motion,BitVec.sub_eq_add_neg]

theorem stack_depth_next_alignment {n m : Nat} {delta : Address}
    (nin : n ≤ 256) (min : m ≤ 256) (aligned : n % 8 = 0) (step : delta.toNat % 8 = 0)
    (moves : -(BitVec.ofNat 64 n) + delta = -(BitVec.ofNat 64 m)) : m % 8 = 0 := by
  have eq := congrArg (fun address : Address => address.toNat % 8) moves
  change ((-(BitVec.ofNat 64 n) + delta).toNat % 8) = (-(BitVec.ofNat 64 m)).toNat % 8 at eq
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)] at eq
  rw [Nat.add_mod,step,Nat.add_zero,Nat.mod_mod] at eq
  simp only [BitVec.toNat_neg,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2^64 by omega),Nat.mod_eq_of_lt (show m < 2^64 by omega)] at eq
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)] at eq
  omega

end Discv5.NodeAdd.RISCV64
