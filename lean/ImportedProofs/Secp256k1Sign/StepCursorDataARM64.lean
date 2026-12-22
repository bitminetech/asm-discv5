import ImportedProofs.Secp256k1Sign.StepCursorBlockARM64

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


def cursorData : List Instr → State → List (List DataAccess)
  | [], _ => []
  | i :: xs, s => dataAccesses i s :: cursorData xs (execInstWithSvc noSyscalls i s)

def ValidRead (ptr : Word) (n : Nat) (d : List DataAccess) :=
  d = [] ∨
  ∃ k : Nat, k+8 ≤ n ∧ d = [⟨false,ptr + BitVec.ofNat 64 k,8⟩]

variable {xs : List Instr}

theorem CursorBlock.inside (h : CursorBlock n xs) (s : State) :
    ∀ d ∈ cursorData xs s, ValidRead (position s) n d := by
  induction xs generalizing s with
  | nil => simp [cursorData]
  | cons i xs ih =>
    obtain ⟨fixed,data⟩ := h i (List.mem_cons_self ..)
    have rest := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (execInstWithSvc noSyscalls i s)
    rw [(fixed s).2] at rest
    intro d mem
    rw [cursorData] at mem
    rcases List.mem_cons.mp mem with rfl | later
    · rcases data with empty | ⟨k,fit,eq⟩
      · exact .inl (empty s)
      · exact .inr ⟨k,fit,eq s⟩
    · exact rest _ later

theorem CursorBlock.same (h : CursorBlock n xs)
    (stack : s.sp = t.sp) (ptr : position s = position t) :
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

theorem decoded_cursor_data (xs : List Instr) (s : State) :
    cursorData xs s = (decodedEvents xs s).map (·.accesses) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [cursorData,ih]
    rfl

end Discv5.Step.ARM64
