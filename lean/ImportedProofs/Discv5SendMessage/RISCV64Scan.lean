import ImportedProofs.Discv5SendMessage.RISCV64Stage

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

open Discv5.SessionFind.RISCV64
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {base : Address} {prior : Machine}

theorem find_stack (v : l.Valid i) (a : l.isa = .riscv64)
    (ptr : SessionFind.RISCV64.stackPointer s = l.childSP) :
    ∀ q, (SessionFind.RISCV64.stack s).Contains q → l.frame.stack.Contains q := by
  have fit : 112 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  unfold SessionFind.RISCV64.stack
  rw [ptr]
  exact (draw_stack v fit).2

theorem find_shape (v : l.Valid i) (data : Lookup (ramView p s) l i)
    (args : FindArgs s l) :
    scratch s = l.scratch.base ∧ needle s = l.target.base ∧ endpoint s = l.endpoint.base ∧
    statePointer p s = l.state ∧ table p s = l.sessionArea.base ∧
    (needleLoan s).Valid ∧ (endpointLoan s).Valid ∧
    (∀ q, (needleLoan s).Contains q → l.target.Contains q) ∧
    (∀ q, (endpointLoan s).Contains q → l.endpoint.Contains q) ∧
    (∀ q, (contextLoan s).Contains q → l.scratch.Contains q) ∧
    (∀ q, (tableLoan p s).Contains q → l.stateArea.Contains q) := by
  obtain ⟨r0,r1,r2⟩ := args
  have work : scratch s = l.scratch.base := by unfold scratch; rw [r0]; rfl
  have idReg : needle s = l.target.base := by unfold needle; rw [r1]; rfl
  have ep : endpoint s = l.endpoint.base := by unfold endpoint; rw [r2]; rfl
  have root : statePointer p s = l.state := by
    unfold statePointer context
    rw [work,← view_word]
    exact data.state
  have tab : table p s = l.sessionArea.base := by
    unfold table
    rw [root]
    rfl
  obtain ⟨_,_,word,_,_,needleSize,epSize⟩ := lookup_areas v
  have idValid := (Layout.target_read v).well.1
  have epValid := (Layout.endpoint_read v).well.1
  unfold Crypto.Baseline.Region.Valid at idValid epValid
  rw [needleSize] at idValid
  rw [epSize] at epValid
  refine ⟨work,idReg,ep,root,tab,?_,?_,?_,?_,?_,?_⟩
  · unfold needleLoan
    rw [idReg]
    exact idValid
  · unfold endpointLoan
    rw [ep]
    exact epValid
  · unfold needleLoan Crypto.Baseline.Region.Contains
    rw [idReg,needleSize]
    exact fun _ h => h
  · unfold endpointLoan Crypto.Baseline.Region.Contains
    rw [ep,epSize]
    exact fun _ h => h
  · unfold contextLoan context
    rw [work]
    exact word.2
  · unfold tableLoan
    rw [tab]
    exact (Layout.session_inside v).2

end Discv5.SendMessage.RISCV64
