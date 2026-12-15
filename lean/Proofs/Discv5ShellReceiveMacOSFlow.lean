import Proofs.Discv5ShellReceiveMacOSArm64Linked
import Proofs.Discv5ShellReceiveMacOSX86Linked

namespace Discv5.ShellReceive.MacOS.Flow

set_option maxRecDepth 4096

open Discv5.ShellReceive.MacOS

/-- The wrapper count advances when local instructions retire. A synchronous
call's successor is its actual continuation after completion. Native waiting
and nested execution are accounted for by their separate boundaries. -/
def armSuccessors (site : Nat) (ins : Arm64.Instr) : List Nat :=
  let target := fun (d : BitVec 64) => (Int.ofNat site + d.toInt).toNat
  match ins with
  | .b d => if site = 924 then [] else [target d]
  | .bCond _ d | .cbz _ _ _ d | .tbz _ _ _ _ d => [site + 4, target d]
  | .ret _ => []
  | _ => [site + 4]

def x86Successors (site : Nat) (ins : X86.Instr) : List Nat :=
  let next := site + ins.len
  let target := fun (d : BitVec 64) => (Int.ofNat next + d.toInt).toNat
  match ins.op with
  | .jmp (.rel d) => if site = 937 then [] else [target d]
  | .jcc _ d => [next, target d]
  | .repstrop .rep .stos .b => [site, next]
  | .ret => []
  | _ => [next]

def armRanks : List Nat :=
  [185, 184, 183, 182, 181, 180, 179, 178, 177, 176, 175, 174, 173, 172, 171, 170,
   169, 168, 167, 166, 165, 164, 163, 162, 161, 160, 159, 158, 157, 156, 155, 154,
   153, 152, 151, 150, 149, 148, 147, 146, 145, 144, 143, 142, 141, 140, 139, 138,
   137, 136, 135, 134, 133, 132, 131, 130, 129, 128, 127, 126, 125, 124, 123, 122,
   121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106,
   105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90,
   89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74,
   73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58,
   57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 46, 45, 44, 43,
   48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 13,
   12, 42, 41, 40, 39, 38, 44, 43, 43, 42, 41, 40, 39, 38, 37, 36,
   35, 34, 13, 12, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22,
   21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6,
   5, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 9,
   8, 7, 6, 5, 4, 3, 2, 1]

def x86Ranks : List Nat :=
  [160, 159, 158, 157, 156, 155, 154, 153, 152, 151, 150, 149, 148, 147, 146, 145,
   144, 143, 142, 141, 140, 139, 138, 137, 136, 135, 134, 133, 132, 131, 130, 129,
   128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113,
   112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97,
   96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81,
   80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65,
   64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49,
   48, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38,
   13, 46, 45, 44, 43, 49, 48, 48, 47, 46, 45, 44, 43, 42, 41, 40,
   39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24,
   23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 14, 13,
   12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 9, 8, 7, 6,
   5, 4, 3, 2, 1]

def armRank (offset : Nat) : Nat :=
  if offset % 4 = 0 then armRanks[offset / 4]?.getD 0 else 0

def x86Rank (offset : Nat) : Nat :=
  x86Ranks[(X86_64.linkedInstructionOffsets.idxOf offset)]?.getD 0

def armCharge (source to : Nat) : Nat :=
  if source = 832 ∧ to = 820 then 1 else 0

def x86Charge (source to : Nat) : Nat :=
  if source = 862 ∧ to = 862 then 1 else 0

def certifiedEdge (weight : Nat) (rank : Nat → Nat) (charge : Nat → Nat → Nat) (source to : Nat) : Bool :=
  decide (0 < rank to ∧ rank to + 1 ≤ rank source + weight * charge source to)

def armFlowCheck : Bool :=
  ARM64.Linked.words.zipIdx |>.all fun (word, i) =>
    match Arm64.decode word with
    | none => false
    | some ins => (armSuccessors (i * 4) ins).all (certifiedEdge 4 armRank armCharge (i * 4))

def x86FlowCheck : Bool :=
  (X86_64.linkedInstructionOffsets.zip X86_64.linkedSites).all fun (offset, _, ins) =>
    (x86Successors offset ins).all (certifiedEdge 1 x86Rank x86Charge offset)

set_option maxRecDepth 4096 in
theorem arm_checked : armFlowCheck = true := by decide +kernel

theorem x86_checked : x86FlowCheck = true := by decide +kernel

theorem arm_edge {word : BitVec 32} {index target : Nat} {ins : Arm64.Instr}
    (present : (word, index) ∈ ARM64.Linked.words.zipIdx)
    (decoded : Arm64.decode word = some ins)
    (successor : target ∈ armSuccessors (index * 4) ins) :
    certifiedEdge 4 armRank armCharge (index * 4) target = true := by
  have row := List.all_eq_true.mp arm_checked (word, index) present
  change (match Arm64.decode word with
    | none => false
    | some i => (armSuccessors (index * 4) i).all (certifiedEdge 4 armRank armCharge (index * 4))) = true at row
  rw [decoded] at row
  exact List.all_eq_true.mp row target successor

theorem x86_edge {offset target : Nat} {bytes : List UInt8} {ins : X86.Instr}
    (present : (offset, bytes, ins) ∈ X86_64.linkedInstructionOffsets.zip X86_64.linkedSites)
    (successor : target ∈ x86Successors offset ins) :
    certifiedEdge 1 x86Rank x86Charge offset target = true :=
  List.all_eq_true.mp (List.all_eq_true.mp x86_checked (offset, bytes, ins) present) target successor

inductive Path (weight : Nat) (rank : Nat → Nat) (charge : Nat → Nat → Nat) :
    Nat → Nat → Nat → Prop
  | endHere (site left : Nat) : Path weight rank charge site left 0
  | advance {source to left rest count : Nat}
      (edge : certifiedEdge weight rank charge source to = true)
      (budget : left = rest + charge source to)
      (next : Path weight rank charge to rest count) : Path weight rank charge source left (count + 1)

theorem path_bound {weight rank charge site left count} (path : Path weight rank charge site left count) :
    count ≤ rank site + weight * left := by
  induction path with
  | endHere => exact Nat.zero_le _
  | advance edge budget _ ih =>
    have decreases := (of_decide_eq_true edge).2
    rw [budget, Nat.mul_add]
    omega

theorem arm_start_bound {count : Nat} (path : Path 4 armRank armCharge 0 7 count) : count ≤ 213 :=
  Nat.le_trans (path_bound path) (by decide)

theorem x86_start_bound {count : Nat} (path : Path 1 x86Rank x86Charge 0 7 count) : count ≤ 167 :=
  Nat.le_trans (path_bound path) (by decide)

/-- This in-symbol call shares the cleanup callback with normal close.
Its native free/close calls are accounted for by separate receipts. -/
theorem arm_cleanup_call : Arm64.decode ARM64.Linked.words[616 / 4]! = some (.bl 276) := by
  decide +kernel

theorem x86_cleanup_call :
    (X86_64.linkedSites[(X86_64.linkedInstructionOffsets.idxOf 635)]!).2 =
      ⟨.call (.rel 276), 5⟩ := by decide +kernel

theorem arm_cleanup_bound {count : Nat} (path : Path 4 armRank armCharge 892 0 count) :
    count ≤ 9 := Nat.le_trans (path_bound path) (by decide)

theorem x86_cleanup_bound {count : Nat} (path : Path 1 x86Rank x86Charge 916 0 count) :
    count ≤ 9 := Nat.le_trans (path_bound path) (by decide)

end Discv5.ShellReceive.MacOS.Flow
