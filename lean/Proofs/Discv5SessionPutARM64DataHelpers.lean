import Proofs.Discv5SessionPutARM64PolicyEvents
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem find_entry_region_eq {base : Address} {a va : State}
    (sp : va.sp = (Discv5.Bucket.ARM64.stack a).base)
    (a0 : va.readReg64 .x0 = a.readReg64 .x0)
    (a1 : va.readReg64 .x1 = a.readReg64 .x1)
    (a2 : va.readReg64 .x2 = a.readReg64 .x2)
    (table : Discv5.SessionFind.ARM64.table (linkedFind va) = Discv5.SessionFind.ARM64.table a) :
    Discv5.SessionFind.ARM64.ReadRegion (linkedFind va) = Discv5.SessionFind.ARM64.ReadRegion (findEntryProxy base a) ∧
    Discv5.SessionFind.ARM64.stack (linkedFind va) = Discv5.SessionFind.ARM64.stack (findEntryProxy base a) := by
  have stackEq : Discv5.SessionFind.ARM64.stack (linkedFind va) = Discv5.SessionFind.ARM64.stack (findEntryProxy base a) := by
    simp [linkedFind,findEntryProxy,Discv5.SessionFind.ARM64.stack,State.setPC,State.writeReg64,sp]
  have ctxEq : Discv5.SessionFind.ARM64.context (linkedFind va) = Discv5.SessionFind.ARM64.context (findEntryProxy base a) := by
    change va.readReg64 .x0 + 8#64 = a.readReg64 .x0 + 8#64
    rw [a0]
  have needleEq : Discv5.SessionFind.ARM64.needle (linkedFind va) = Discv5.SessionFind.ARM64.needle (findEntryProxy base a) := by
    change va.readReg64 .x1 = a.readReg64 .x1
    exact a1
  have endpointEq : Discv5.SessionFind.ARM64.endpoint (linkedFind va) = Discv5.SessionFind.ARM64.endpoint (findEntryProxy base a) := by
    change va.readReg64 .x2 = a.readReg64 .x2
    exact a2
  have tableEq : Discv5.SessionFind.ARM64.table (linkedFind va) = Discv5.SessionFind.ARM64.table (findEntryProxy base a) := by
    change Discv5.SessionFind.ARM64.table (linkedFind va) = Discv5.SessionFind.ARM64.table a
    exact table
  constructor
  · funext x
    unfold Discv5.SessionFind.ARM64.ReadRegion Discv5.SessionFind.ARM64.contextLoan
      Discv5.SessionFind.ARM64.needleLoan Discv5.SessionFind.ARM64.endpointLoan Discv5.SessionFind.ARM64.tableLoan
    rw [stackEq,ctxEq,needleEq,endpointEq,tableEq]
  · exact stackEq

theorem copy_entry_loan_region {va : State} {dstAddr srcAddr : Address} {off : BitVec 64} {e : Access}
    (dst : va.readReg64 .x0 = dstAddr) (src : va.readReg64 .x1 = srcAddr)
    (size : va.readReg64 .x2 = 32#64)
    (grant : CopyLoanGranted ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+off)) e)
    (p : Address) (w : Nat) (access : e.read = some (p,w) ∨ e.write = some (p,w)) (i : Nat) (hi : i < w) :
    Discv5.Copy.ARM64.Within srcAddr 32 (p+BitVec.ofNat 64 i) ∨
    Discv5.Copy.ARM64.Within dstAddr 32 (p+BitVec.ofNat 64 i) := by
  rcases access with read | write
  · have h := grant.2.1 p w read i hi
    left
    change Discv5.Copy.ARM64.Within (va.readReg64 .x1) (va.readReg64 .x2).toNat (p+BitVec.ofNat 64 i) ∧ _ at h
    rw [src,size] at h
    exact h.1
  · have h := grant.2.2 p w write i hi
    right
    change Discv5.Copy.ARM64.Within (va.readReg64 .x0) (va.readReg64 .x2).toNat (p+BitVec.ofNat 64 i) ∧ _ at h
    rw [dst,size] at h
    exact h.1
end Discv5.SessionPut.ARM64
