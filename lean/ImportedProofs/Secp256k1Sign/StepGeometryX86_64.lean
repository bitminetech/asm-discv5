import ImportedProofs.Secp256k1Sign.StepServicesX86_64
import ImportedProofs.Secp256k1Sign.StepStorage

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

variable {capacity : Nat}

def stackTop (s : Cpu) := (s.regs.rsp).toNat + 8

def storage (base : Word) (s : Cpu) (i : Input) (capacity : Nat) : Storage :=
  ⟨⟨s.regs.rdi.toNat,245392⟩,⟨s.regs.rsi.toNat,40⟩,⟨s.regs.rdx.toNat,capacity⟩,
   ⟨s.regs.rcx.toNat,i.scratch⟩,⟨s.regs.r8.toNat,i.capacity⟩,
   ⟨stackTop s - stackProfile.limit,stackProfile.limit⟩,⟨base.toNat,extent⟩⟩

structure Geometry (base : Word) (s : Cpu) (i : Input) (capacity : Nat) : Prop where
  bounds : (storage base s i capacity).good
  apart : (storage base s i capacity).separated
  room : stackProfile.limit ≤ stackTop s
  aligned : stackTop s % 16 = 0
  stream : 65536 ≤ i.scratch →
    s.regs.rdx.toNat + 24 ≤ (start (testedScratch s)).toNat ∧
    (start (testedScratch s)).toNat + i.count ≤ s.regs.rdx.toNat + capacity

theorem Geometry.loans (h : Geometry base s i capacity) :
    Loans (storage base s i capacity).scope s i := by
  let g := storage base s i capacity
  obtain ⟨state,tick,events,work,actions,stack,_,minWork,minOut,minEvents⟩ := h.bounds
  change 8 ≤ i.scratch at minWork
  change 24 ≤ i.capacity at minOut
  change 24 ≤ capacity at minEvents
  have room := h.room
  change 4616 ≤ (s.regs.rsp).toNat + 8 at room
  have saved : ∀ q, g.stack.holds q → g.scope.exclusive q :=
    fun _ x => .inr (.inr (.inr x))
  have survey : SurveyLoan g.scope s i := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · apply Storage.write g.stack stack saved <;>
        simp only [g,storage,Extent.endAt,stackTop,stackProfile,BitVec.toNat_sub,
          show (80 : Word).toNat = 80 from rfl] <;> omega
    · apply SpanLoan.read
      apply Storage.write g.stack stack saved <;>
        simp only [g,storage,Extent.endAt,stackTop,stackProfile] <;> omega
    · apply SpanLoan.read
      exact Storage.write g.scratch work (fun _ x => .inr (.inl x)) (Nat.le_refl _)
        (Nat.add_le_add_left minWork _)
    · intro _
      exact Storage.read g.events events (fun _ x => .inr (.inl x)) (Nat.le_refl _)
        (Nat.add_le_add_left minEvents _)
    · intro ok
      have edge := h.stream ok
      exact Storage.read g.events events (fun _ x => .inr (.inl x))
        (Nat.le_trans (Nat.le_add_right _ _) edge.1) edge.2
    · intro _
      apply SpanLoan.read
      exact Storage.write g.actions actions (fun _ x => .inr (.inr (.inl x))) (Nat.le_refl _)
        (Nat.add_le_add_left (Nat.le_trans (by decide : 8 ≤ 24) minOut) _)
  refine ⟨survey,?_⟩
  intro es ok
  have big := ((ready_iff _ _).mp ok).1
  refine ⟨survey,?_,?_,?_,?_⟩
  · exact Storage.read g.tick tick (fun _ x => .inl x) (Nat.le_refl _)
      (Nat.add_le_add_left (by decide : 8 ≤ 40) _)
  · have full : SpanLoan g.scope true s.regs.rdi 245392 :=
      Storage.write g.state state (fun _ x => .inl x) (Nat.le_refl _) (Nat.le_refl _)
    exact full.slice 152 (by decide)
  · exact Storage.write g.scratch work (fun _ x => .inr (.inl x)) (Nat.le_refl _)
      (Nat.add_le_add_left (Nat.le_trans (by decide : 32 ≤ 65536) big) _)
  · exact Storage.write g.actions actions (fun _ x => .inr (.inr (.inl x))) (Nat.le_refl _)
      (Nat.add_le_add_left minOut _)

namespace Example

theorem geometry (secret : Bool) : Geometry 2097152 (cpu secret) (input secret) 24 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Storage.good Extent.good Extent.endAt
    cases secret <;> decide +kernel
  · simp [Storage.separated,List.pairwise_cons,Extent.apart,Extent.endAt]
    cases secret <;> decide +kernel
  · cases secret <;> decide +kernel
  · cases secret <;> decide +kernel
  · intro room
    exact False.elim ((by decide : ¬65536 ≤ (8 : Nat)) room)

end Example

end Discv5.Step.X86_64
