import ImportedProofs.Secp256k1Sign.StepInspectionARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


def CursorFixed (op : Instr) :=
  ∀ s : State, (execInstWithSvc noSyscalls op s).sp = s.sp ∧ position (execInstWithSvc noSyscalls op s) = position s

def CursorRead (n : Nat) (op : Instr) :=
  (∀ s, dataAccesses op s = []) ∨
  ∃ off : Nat, off+8 ≤ n ∧ ∀ s, dataAccesses op s = [⟨false,position s + BitVec.ofNat 64 off,8⟩]

def CursorBlock (n : Nat) (ops : List Instr) :=
  ∀ op ∈ ops, CursorFixed op ∧ CursorRead n op

variable {xs ys : List Instr} {m : Nat}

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

theorem CursorBlock.cons {op : Instr} (fixed : CursorFixed op) (data : CursorRead n op)
    (rest : CursorBlock n xs) : CursorBlock n (op :: xs) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | h
  · exact ⟨fixed,data⟩
  · exact rest _ h

end Discv5.Step.ARM64
