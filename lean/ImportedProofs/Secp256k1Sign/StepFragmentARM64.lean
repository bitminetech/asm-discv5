import ImportedProofs.Secp256k1Sign.StepCapacityARM64
import Proofs.ARM64.LinkedExecution

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000


open Crypto.Poly1305.ARM64 (checkStraightLine localInstruction sequential fragment_replay
  checkStraightLine_permitted local_running_before decodeAt)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)

def straight : List Instr → Bool
  | [] => true
  | i :: rest => localInstruction i && (rest.isEmpty || sequential i) && straight rest

variable {l : LinkLayout} {base : Word} {s : State} {xs ys : List Instr}

theorem check_slice (l : LinkLayout) (i : Nat) (xs : List Instr)
    (eq : ((instructions l).drop i).take xs.length = xs) (ok : straight xs = true) :
    checkStraightLine (image l) (4 * i) xs = true := by
  induction xs generalizing i with
  | nil => rfl
  | cons op rest ih =>
    have index := congrArg (fun a : List Instr => a[0]?) eq
    simp only [List.length_cons,List.getElem?_take,List.getElem?_drop,Nat.zero_lt_succ,
      if_true,Nat.add_zero,List.getElem?_cons_zero] at index
    have lt : i < (instructions l).length := by
      by_contra! h
      rw [List.getElem?_eq_none h] at index
      contradiction
    have len := (decoded l).1
    have fit : 4 * i < 2^64 := by unfold extent at len; omega
    have head := beq_iff_eq.mp (List.all_eq_true.mp (decoded l).2 i (List.mem_range.mpr lt))
    rw [index] at head
    have tail := congrArg (List.drop 1) eq
    simp only [List.length_cons,List.drop_take,List.drop_drop,Nat.add_sub_cancel,
      List.drop_succ_cons,List.drop_zero] at tail
    rw [straight,Bool.and_eq_true,Bool.and_eq_true] at ok
    have later := ih (i+1) tail ok.2
    rw [Nat.mul_add,Nat.mul_one] at later
    simp only [checkStraightLine,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨head,fit⟩,ok.1.1⟩,ok.1.2⟩,later⟩

abbrev Run (l : LinkLayout) (base : Word) :=
  LinkedExecution (fun _ : Unit => image l base)

structure Fragment (l : LinkLayout) (base : Word) (s : State) (xs : List Instr) : Prop where
  allowed : xs.all localInstruction = true
  run : (image l base).CodeLoaded s.mem → (runDecoded xs s).status = .Running →
    Run l base s (decodedEvents xs s) (runDecoded xs s)

theorem Fragment.atIndex (l : LinkLayout) (i : Nat) (xs : List Instr)
    (eq : ((instructions l).drop i).take xs.length = xs) (ok : straight xs = true)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i)) : Fragment l base s xs := by
  have valid := check_slice l i xs eq ok
  have allowed := checkStraightLine_permitted valid
  refine ⟨allowed,fun loaded done => ?_⟩
  obtain ⟨_,run⟩ := fragment_replay valid pc loaded done
  rw [← run.decoded_events]
  exact replay_linked (imageAt := fun _ : Unit => image l base) (routine := ()) run allowed

theorem Fragment.before (h : Fragment l base s xs) (live : (runDecoded xs s).status = .Running) :
    s.status = .Running := by
  have ok := h.allowed
  clear h
  induction xs generalizing s with
  | nil => exact live
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    exact local_running_before op ok.1 s (ih (s := execute op s) live ok.2)

theorem Fragment.append (h : Fragment l base s xs) (k : Fragment l base (runDecoded xs s) ys) :
    Fragment l base s (xs ++ ys) := by
  refine ⟨by rw [List.all_append,h.allowed,k.allowed]; rfl,fun loaded done => ?_⟩
  rw [run_append] at done
  have start := h.run loaded (k.before done)
  rw [decodedEvents_append,run_append]
  exact start.append (k.run (start.keeps_code loaded) done)

theorem Fragment.empty : Fragment l base s [] := ⟨rfl,fun _ live => .nil _ live⟩

end Discv5.Step.ARM64
