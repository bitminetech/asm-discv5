import ImportedProofs.Secp256k1Sign.StepCursorBlockX86_64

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

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

def cursorData : List Instr → Cpu → List (Option (List DataAccess))
  | [], _ => []
  | i :: xs, s => localAccesses s i :: cursorData xs (step i s)

def ValidRead (stack ptr : Word) (n : Nat) (d : Option (List DataAccess)) :=
  d = some [] ∨ d = some [⟨false,stack,8⟩] ∨
  ∃ k : Nat, k+8 ≤ n ∧ d = some [⟨false,ptr + BitVec.ofNat 64 k,8⟩]

variable {xs : List Instr}

theorem CursorBlock.inside (h : CursorBlock n xs) (s : Cpu) :
    ∀ d ∈ cursorData xs s, ValidRead s.regs.rsp (position s) n d := by
  induction xs generalizing s with
  | nil => simp [cursorData]
  | cons i xs ih =>
    obtain ⟨fixed,data⟩ := h i (List.mem_cons_self ..)
    have rest := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (step i s)
    rw [(fixed s).1,(fixed s).2] at rest
    intro d mem
    rw [cursorData] at mem
    rcases List.mem_cons.mp mem with rfl | later
    · rcases data with empty | slot | ⟨k,fit,eq⟩
      · exact .inl (empty s)
      · exact .inr (.inl (slot s))
      · exact .inr (.inr ⟨k,fit,eq s⟩)
    · exact rest _ later

theorem CursorBlock.same (h : CursorBlock n xs)
    (stack : s.regs.rsp = t.regs.rsp) (ptr : position s = position t) :
    cursorData xs s = cursorData xs t := by
  induction xs generalizing s t with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨fixed,data⟩ := h i (List.mem_cons_self ..)
    rw [cursorData,cursorData]
    refine congrArg₂ List.cons ?_ (ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      ((fixed s).1.trans (stack.trans (fixed t).1.symm))
      ((fixed s).2.trans (ptr.trans (fixed t).2.symm)))
    rcases data with empty | slot | ⟨k,_,eq⟩
    · rw [empty s,empty t]
    · rw [slot s,slot t,stack]
    · rw [eq s,eq t,ptr]

theorem Replay.cursor_data {tr} (h : Replay A s xs tr t) :
    cursorData xs s = tr.map (fun e => some e.2.2) := by
  induction h with
  | nil => rfl
  | next _ _ _ seen _ _ ih => rw [cursorData,seen,ih,List.map_cons]

end Discv5.Step.X86_64
