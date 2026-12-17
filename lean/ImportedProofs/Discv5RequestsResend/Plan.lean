import ImportedProofs.Discv5RequestDispatch.Table
import Reference.Discv5ByteEqual

namespace Discv5.RequestsResend
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open Discv5.Reference (byteEqual byteEqual_eq_one_iff)
open NodesPack (after)

def bytes (m : Memory) (q : Word) (k : Nat) := m.read8 (q+BitVec.ofNat 64 k)
def compare (m : Memory) (a b : Word) := byteEqual (bytes m a) (bytes m b) 32

def eligible (m : Memory) (l : Layout) (original : Word) (j : Nat) : Bool :=
  let q := (record l j).base
  q != original && marker m l j == 1 && compare m q original == 1 &&
    compare m (q+72) (original+72) == 1

def queue (m : Memory) (l : Layout) (original : Word) :=
  (List.range 32).filter (eligible m l original)

structure Emission where
  index : Nat
  input : Input
  result : SendMessage.Result

def send (m : Memory) (l : Layout) (i : Input) (j : Nat) : Emission :=
  let packet := (wireAt m l j).packet i
  ⟨j,packet,SendMessage.reference packet⟩

/-- Later requests see the new generator cursor, session sequence,
    and remaining queue space produced by all earlier sends. -/
def run (m : Memory) (l : Layout) (i : Input) : List Nat → List Emission
  | [] => []
  | j::js =>
    let e := send m l i j
    e :: run m l (after e.input) js

def reference (m : Memory) (l : Layout) (i : Input) (original : Word) :=
  run m l i (queue m l original)

variable {l : Layout} {m n : Memory} {i : Input} {a b original : Word} {j k : Nat}

theorem compared (m : Memory) (a b : Word) :
    compare m a b = 0 ∨ compare m a b = 1 := by
  unfold compare byteEqual
  split <;> simp

theorem match_iff :
    eligible m l original j = true ↔ (record l j).base ≠ original ∧ marker m l j = 1 ∧
      (∀ k < 32, bytes m (record l j).base k = bytes m original k) ∧
      (∀ k < 32, bytes m ((record l j).base+72) k = bytes m (original+72) k) := by
  simp only [eligible,compare,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,byteEqual_eq_one_iff,and_assoc]

theorem match_node (h : eligible m l original j = true) (d : Node m original i) :
    Node m (record l j).base i := by
  obtain ⟨_,_,id,ep⟩ := match_iff.mp h
  constructor
  · intro k hk
    simp only [Vector.length_toList] at hk
    exact (id k hk).trans (d.peer k (by simpa using hk))
  · intro k
    exact (ep k.val k.isLt).trans (d.endpoint k)

theorem compare_stable (left : ∀ k < 32, bytes n a k = bytes m a k)
    (right : ∀ k < 32, bytes n b k = bytes m b k) : compare n a b = compare m a b := by
  have iff : compare n a b = 1 ↔ compare m a b = 1 := by
    rw [compare,compare,byteEqual_eq_one_iff,byteEqual_eq_one_iff]
    exact ⟨fun h k hk => (left k hk).symm.trans ((h k hk).trans (right k hk)),
      fun h k hk => (left k hk).trans ((h k hk).trans (right k hk).symm)⟩
  rcases compared n a b with z|o
  · rcases compared m a b with z'|o'
    · exact z.trans z'.symm
    · have bad := iff.mpr o'
      rw [z] at bad
      contradiction
  · exact o.trans (iff.mp o).symm

theorem index_order (m : Memory) (l : Layout) (i : Input) (js : List Nat) :
    (run m l i js).map Emission.index = js := by
  induction js generalizing i with
  | nil => rfl
  | cons j js ih => rw [run,List.map_cons,ih]; rfl

theorem exact_queue :
    (reference m l i original).map Emission.index = (List.range 32).filter (eligible m l original) :=
  index_order m l i _

theorem selected_iff :
    j ∈ (reference m l i original).map Emission.index ↔ j < 32 ∧ eligible m l original j = true := by
  rw [exact_queue,List.mem_filter,List.mem_range]

theorem ordered :
    ((reference m l i original).map Emission.index).Pairwise (· < ·) := by
  rw [exact_queue]
  exact List.Pairwise.filter _ (List.pairwise_lt_range)

theorem bounded : (reference m l i original).length ≤ 32 := by
  rw [← List.length_map (f := Emission.index),exact_queue]
  exact (List.length_filter_le _ _).trans (by simp)

theorem no_self (h : j ∈ (reference m l i original).map Emission.index) :
    (record l j).base ≠ original := (match_iff.mp (selected_iff.mp h).2).1

end Discv5.RequestsResend
