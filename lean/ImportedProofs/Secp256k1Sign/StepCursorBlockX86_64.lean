import ImportedProofs.Secp256k1Sign.StepInspectionX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.ChaCha20.X86_64 (fromReg)

def CursorFixed (op : Instr) :=
  ∀ s : Cpu, (step op s).regs.rsp = s.regs.rsp ∧ position (step op s) = position s

def CursorRead (n : Nat) (op : Instr) :=
  (∀ s, localAccesses s op = some []) ∨
  (∀ s, localAccesses s op = some [⟨false,s.regs.rsp,8⟩]) ∨
  ∃ off : Nat, off+8 ≤ n ∧ ∀ s, localAccesses s op = some [⟨false,position s + BitVec.ofNat 64 off,8⟩]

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
  rcases data with none | slot | ⟨off,fit,eq⟩
  · exact .inl none
  · exact .inr (.inl slot)
  · exact .inr (.inr ⟨off,fit.trans le,eq⟩)

theorem CursorBlock.nil (n : Nat) : CursorBlock n [] :=
  fun _ h => by cases h

theorem CursorBlock.cons {op : Instr} (fixed : CursorFixed op) (data : CursorRead n op)
    (rest : CursorBlock n xs) : CursorBlock n (op :: xs) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | h
  · exact ⟨fixed,data⟩
  · exact rest _ h

end Discv5.Step.X86_64
