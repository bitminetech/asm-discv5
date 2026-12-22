import ImportedProofs.Secp256k1Sign.StepInspectionRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


def CursorFixed (op : Operation) :=
  ∀ s : CPU, (op.step s).reg 2 = s.reg 2 ∧ (op.step s).reg 22 = s.reg 22

def CursorRead (n : Nat) (op : Operation) :=
  (∀ s, (op.accesses s).tail = []) ∨
  ∃ off : Nat, off+8 ≤ n ∧ ∀ s, (op.accesses s).tail = [Access.read (s.reg 22 + BitVec.ofNat 64 off) .double]

def CursorBlock (n : Nat) (ops : List Operation) :=
  ∀ op ∈ ops, CursorFixed op ∧ CursorRead n op

variable {xs ys : List Operation} {m : Nat}

theorem CursorBlock.append (a : CursorBlock n xs) (d : CursorBlock n ys) :
    CursorBlock n (xs ++ ys) := by
  intro op h
  exact (List.mem_append.mp h).elim (a op) (d op)

theorem CursorBlock.widen (a : CursorBlock m xs) (le : m ≤ n) : CursorBlock n xs := by
  intro op ho
  obtain ⟨fixed,data⟩ := a op ho
  refine ⟨fixed,?_⟩
  rcases data with none | ⟨off,fit,eq⟩
  · exact .inl none
  · exact .inr ⟨off,fit.trans le,eq⟩

theorem CursorBlock.nil (n : Nat) : CursorBlock n [] :=
  fun _ h => by cases h

theorem CursorBlock.cons {op : Operation} (fixed : CursorFixed op) (data : CursorRead n op)
    (rest : CursorBlock n xs) : CursorBlock n (op :: xs) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | h
  · exact ⟨fixed,data⟩
  · exact rest _ h

end Discv5.Step.RISCV64
