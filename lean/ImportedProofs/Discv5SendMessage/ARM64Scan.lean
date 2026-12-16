import ImportedProofs.Discv5SendMessage.ARM64Stage

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Discv5.SessionFind.ARM64
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {base : Address} {prior : State}

theorem find_stack (v : l.Valid i) (a : l.isa = .arm64)
    (ptr : s.sp = l.childSP) :
    ∀ q, (SessionFind.ARM64.stack s).Contains q → l.frame.stack.Contains q := by
  have fit : 96 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  unfold SessionFind.ARM64.stack
  rw [ptr]
  exact (draw_stack v fit).2

theorem find_shape (v : l.Valid i) (data : Lookup s.mem l i)
    (args : FindArgs s l) :
    s.readReg64 .x0 = l.scratch.base ∧ needle s = l.target.base ∧ endpoint s = l.endpoint.base ∧
    s.mem.read64 (context s) = l.state ∧ table s = l.sessionArea.base ∧
    (needleLoan s).Valid ∧ (endpointLoan s).Valid ∧
    (∀ q, (needleLoan s).Contains q → l.target.Contains q) ∧
    (∀ q, (endpointLoan s).Contains q → l.endpoint.Contains q) ∧
    (∀ q, (contextLoan s).Contains q → l.scratch.Contains q) ∧
    (∀ q, (tableLoan s).Contains q → l.stateArea.Contains q) := by
  obtain ⟨r0,r1,r2⟩ := args
  have work : s.readReg64 .x0 = l.scratch.base := r0
  have idReg : needle s = l.target.base := r1
  have ep : endpoint s = l.endpoint.base := r2
  have root : s.mem.read64 (context s) = l.state := by
    unfold context
    rw [work]
    exact data.state
  have tab : table s = l.sessionArea.base := by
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

end Discv5.SendMessage.ARM64
