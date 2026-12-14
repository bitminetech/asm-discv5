import ImportedProofs.Discv5PacketDecode.RISCV64.CtrGeometry
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ChildPermission

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Crypto.Baseline (Region BorrowScope)
open Crypto.AES128CTR.RISCV64 hiding constantRegion
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Reference (ByteList)
open EthLibPacket.Networking.Discv5 (NodeId)
open Discv5.MessageDecrypt.RISCV64 (childView child_scoped)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def ctrLoan (linked : LinkedImage) (child : CPU) : BorrowScope where
  shared p := (expandInputRegion child).Contains p ∨ (ctrCounterRegion child).Contains p ∨
    (wrapperInputRegion child 520).Contains p ∨ (constantRegion linked).Contains p ∨
    ∃ routine, (ctrRegion linked routine).Contains p
  exclusive p := (wrapperAllocation child).Contains p ∨ (wrapperOutputRegion child 520).Contains p

noncomputable abbrev borrowedCtr (linked : LinkedImage) (child : CPU) : CPU :=
  childView (ctrLoan linked child) child

theorem ctr_loan_stable (linked : LinkedImage) (cpu : CPU) :
    ctrLoan linked (borrowedCtr linked cpu) = ctrLoan linked cpu := rfl

theorem ctr_loan_parent {linked : LinkedImage} {initial child : CPU} {packet : ByteList} {node : NodeId}
    (entry : Entry linked initial packet node) (regs : CtrRegisters initial child) :
    (∀ p, (ctrLoan linked child).protected p → (scope linked initial packet.size).protected p) ∧
    (∀ p, (ctrLoan linked child).exclusive p → (scope linked initial packet.size).exclusive p) ∧
    (∀ p, (ctrLoan linked child).exclusive p → ¬(ctrLoan linked child).shared p) := by
  obtain ⟨_,_,_,_,k,iv⟩ := ctr_region_addresses regs
  obtain ⟨_,allocation,_,readInput,writeOutput,_,_,aApart,_,ioApart⟩ := ctr_stack_parts entry regs
  have keyInside p (h : (expandInputRegion child).Contains p) : (nodeIdBuffer initial).Contains p :=
    regionSlice_inside _ 0 16 entry.nodeIdAccess.valid (by change 0 + 16 ≤ 32; decide) p (k ▸ h)
  have ivInside p (h : (ctrCounterRegion child).Contains p) : (headerBuffer initial).Contains p :=
    regionSlice_inside _ 0 16 entry.headerAccess.valid (by change 0 + 16 ≤ 1064; decide) p (iv ▸ h)
  have exclusive p (h : (ctrLoan linked child).exclusive p) : (stackBuffer initial).Contains p :=
    h.elim (allocation p) (writeOutput p)
  refine ⟨?_, fun p h => .inr (exclusive p h), ?_⟩
  · intro p h
    rcases h with (key | counter | input | const | code) | own
    · exact .inl (.inr (.inl (keyInside p key)))
    · exact .inr (.inl (ivInside p counter))
    · exact .inr (.inr (readInput p input))
    · exact .inl (.inr (.inr (.inr (.inl const))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr code)))))))
    · exact .inr (.inr (exclusive p own))
  · intro p own other
    have stack := exclusive p own
    have parent := entry.exclusive p (.inr stack)
    rcases other with key | counter | input | const | code
    · exact parent (.inr (.inl (keyInside p key)))
    · exact entry.headerStack p ⟨ivInside p counter, stack⟩
    · exact own.elim (fun h => aApart p ⟨h,input⟩) (fun h => ioApart p ⟨input,h⟩)
    · exact parent (.inr (.inr (.inr (.inl const))))
    · exact parent (.inr (.inr (.inr (.inr (.inr (.inr (.inr code)))))))

end Discv5.PacketDecode.RISCV64
