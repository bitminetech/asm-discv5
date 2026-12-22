import ImportedProofs.Secp256k1Sign.StepCursorBlockRISCV64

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


def cursorData : List Operation → CPU → List (List Access)
  | [], _ => []
  | i :: xs, s => (i.accesses s).tail :: cursorData xs (i.step s)

def ValidRead (ptr : Word) (n : Nat) (d : List Access) :=
  d = [] ∨
  ∃ k : Nat, k+8 ≤ n ∧ d = [Access.read (ptr + BitVec.ofNat 64 k) .double]

variable {xs : List Operation}

theorem CursorBlock.inside (h : CursorBlock n xs) (s : CPU) :
    ∀ d ∈ cursorData xs s, ValidRead (s.reg 22) n d := by
  induction xs generalizing s with
  | nil => simp [cursorData]
  | cons i xs ih =>
    obtain ⟨fixed,data⟩ := h i (List.mem_cons_self ..)
    have rest := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (i.step s)
    rw [(fixed s).2] at rest
    intro d mem
    rw [cursorData] at mem
    rcases List.mem_cons.mp mem with rfl | later
    · rcases data with empty | ⟨k,fit,eq⟩
      · exact .inl (empty s)
      · exact .inr ⟨k,fit,eq s⟩
    · exact rest _ later

theorem CursorBlock.same (h : CursorBlock n xs)
    (stack : s.reg 2 = t.reg 2) (ptr : s.reg 22 = t.reg 22) :
    cursorData xs s = cursorData xs t := by
  induction xs generalizing s t with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨fixed,data⟩ := h i (List.mem_cons_self ..)
    rw [cursorData,cursorData]
    refine congrArg₂ List.cons ?_ (ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      ((fixed s).1.trans (stack.trans (fixed t).1.symm))
      ((fixed s).2.trans (ptr.trans (fixed t).2.symm)))
    rcases data with empty | ⟨k,_,eq⟩
    · rw [empty s,empty t]
    · rw [eq s,eq t,ptr]

end Discv5.Step.RISCV64
