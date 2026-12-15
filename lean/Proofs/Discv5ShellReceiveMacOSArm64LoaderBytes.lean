import Proofs.Discv5ShellReceiveMacOSArm64TableStep

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.Zero.ARM64 (Within)

namespace Binding

variable {slide stack : Address} {i : Image (BitVec 32)} {edits : ByteEdits}

theorem stores_member {p : Address} {bs : List (BitVec 8)} {w}
    (h : w ∈ stores p bs) : Within p bs.length w.1 := by
  induction bs generalizing p with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact ⟨0,by simp,by simp⟩
    obtain ⟨j,hj,eq⟩ := ih tail
    refine ⟨1+j,by simp; omega,?_⟩
    rw [eq,BitVec.add_assoc,BitVec.ofNat_add]
    rfl

def SlotByte (slide : Address) (a : Address) :=
  ∃ i ∈ armImages, i.eager = false ∧ Within (i.pointerSlot+slide) 8 a

def ScratchByte (stack : Address) (a : Address) :=
  Within (stack-16) 8 a ∨ Within (stack-16+8) 8 a

/-- The cleanup callback saves two words before entering the nested free stub. -/
def LoaderByte (slide stack : Address) (a : Address) :=
  SlotByte slide a ∨ ScratchByte stack a ∨ ScratchByte (stack-16) a

theorem binding_writes_mem (member : i ∈ armImages) (api : Address) (pending : Bool)
    (lazy : pending = true → i.eager = false) :
    ∀ w ∈ bindingWrites slide stack api i pending, SlotByte slide w.1 ∨ ScratchByte stack w.1 := by
  intro w hw
  cases pending with
  | false => contradiction
  | true =>
    rcases List.mem_append.mp hw with first | last
    · rcases List.mem_append.mp first with left | right
      · exact .inr (.inl (stores_member left))
      exact .inr (.inr (stores_member right))
    exact .inl ⟨i,member,lazy rfl,stores_member last⟩

def Supported (slide stack : Address) (edits : ByteEdits) :=
  ∀ w ∈ edits, LoaderByte slide stack w.1

theorem Supported.step (h : Supported slide stack edits) (member : i ∈ armImages)
    (api : Address) (pending : Bool) (lazy : pending = true → i.eager = false) :
    Supported slide stack (edits ++ bindingWrites slide stack api i pending) :=
  fun w m => (List.mem_append.mp m).elim (h w) (fun write =>
    (binding_writes_mem member api pending lazy w write).elim Or.inl (fun slot => .inr (.inl slot)))

theorem Supported.outside (h : Supported slide stack edits) (s : State) {a : Address}
    (away : ¬ LoaderByte slide stack a) : (changeBytes edits s).mem.cells a = s.mem.cells a := by
  refine ByteEdits.preserve (P := fun v : State => v.mem.cells a = s.mem.cells a) rfl ?_
  intro v prev w m
  have ne : a ≠ w.1 := fun eq => away (eq.symm ▸ h w m)
  simp only [patch,State.setMem,Memory.write8,if_neg ne,prev]

end Binding

end Discv5.ShellReceive.MacOS.ARM64
