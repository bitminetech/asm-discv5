import Proofs.Discv5ShellReceiveMacOSX86TableStep

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSend.X86_64.Linux (patch_outside)

namespace Binding

variable {stack : Val} {i : Image UInt8} {edits : ByteEdits}

theorem stores_member {p v : Val} {n : Nat} {w}
    (h : w ∈ stores p v n) : ∃ j < n, w.1 = p + BitVec.ofNat 64 j := by
  induction n generalizing p v with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact ⟨0,by omega,by simp⟩
    obtain ⟨j,hj,eq⟩ := ih tail
    refine ⟨1+j,by omega,?_⟩
    rw [eq,BitVec.add_assoc,BitVec.ofNat_add]
    rfl

def SlotByte (base : Val) (a : Val) :=
  ∃ i ∈ intelImages, i.eager = false ∧ ∃ j < 8, a = rebaseAddress base i.pointerSlot + BitVec.ofNat 64 j

def ScratchByte (stack : Val) (a : Val) :=
  (∃ j < 8, a = stack-8 + BitVec.ofNat 64 j) ∨
    ∃ j < 8, a = stack-16 + BitVec.ofNat 64 j

/-- The cleanup callback saves two words before entering the nested free stub. -/
def LoaderByte (base stack : Val) (a : Val) :=
  SlotByte base a ∨ ScratchByte stack a ∨ ScratchByte (stack-16) a

theorem binding_writes_mem (member : i ∈ intelImages) (api : Val) (pending : Bool)
    (lazy : pending = true → i.eager = false) :
    ∀ w ∈ bindingWrites base stack api i pending, SlotByte base w.1 ∨ ScratchByte stack w.1 := by
  intro w hw
  cases pending with
  | false => contradiction
  | true =>
    rcases List.mem_append.mp hw with first | last
    · rcases List.mem_append.mp first with left | right
      · exact .inr (.inl (stores_member left))
      exact .inr (.inr (stores_member right))
    exact .inl ⟨i,member,lazy rfl,stores_member last⟩

def Supported (base stack : Val) (edits : ByteEdits) :=
  ∀ w ∈ edits, LoaderByte base stack w.1

theorem Supported.step (h : Supported base stack edits) (member : i ∈ intelImages)
    (api : Val) (pending : Bool) (lazy : pending = true → i.eager = false) :
    Supported base stack (edits ++ bindingWrites base stack api i pending) :=
  fun w m => (List.mem_append.mp m).elim (h w) (fun write =>
    (binding_writes_mem member api pending lazy w write).elim Or.inl (fun slot => .inr (.inl slot)))

theorem Supported.outside (h : Supported base stack edits) (s : Cpu) {a : Val}
    (away : ¬ LoaderByte base stack a) : (changeBytes edits s).mem.read a = s.mem.read a := by
  refine ByteEdits.preserve (P := fun v : Cpu => v.mem.read a = s.mem.read a) rfl ?_
  intro v prev w m
  have ne : a ≠ w.1 := fun eq => away (eq.symm ▸ h w m)
  exact (patch_outside _ _ _ _ ne).trans prev

end Binding

end Discv5.ShellReceive.MacOS.X86_64
