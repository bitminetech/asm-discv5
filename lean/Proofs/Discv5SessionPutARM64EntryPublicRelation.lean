import Proofs.Discv5SessionPutARM64RawPrologue
import Proofs.Discv5SessionPutARM64RawEquivalence
import Proofs.Discv5SessionPutARM64PublicRelation
import Proofs.Discv5SessionPutARM64EntryFindTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- Two original entries agree on public addresses and lookup fields. Key bytes
are unrestricted except where they coincide with these public fields. -/
structure EntryPublicEq (base : Address) (a b : State) : Prop where
  lookup : RawFindPublicEq (findEntryProxy base a) (findEntryProxy base b)
  sp : a.sp = b.sp
  x0 : a.readReg64 .x0 = b.readReg64 .x0
  x1 : a.readReg64 .x1 = b.readReg64 .x1
  x2 : a.readReg64 .x2 = b.readReg64 .x2
  x3 : a.readReg64 .x3 = b.readReg64 .x3
  x4 : a.readReg64 .x4 = b.readReg64 .x4

theorem call_public_from_entry_views {base : Address} {a b va vb : State}
    (pub : EntryPublicEq base a b)
    (viewA : RawFindPublicEq (findEntryProxy base a) (linkedFind va))
    (viewB : RawFindPublicEq (findEntryProxy base b) (linkedFind vb))
    (spA : va.sp = (Discv5.Bucket.ARM64.stack a).base)
    (spB : vb.sp = (Discv5.Bucket.ARM64.stack b).base)
    (a28 : va.readReg64 (.gpr 28) = a.readReg64 .x0) (b28 : vb.readReg64 (.gpr 28) = b.readReg64 .x0)
    (a19 : va.readReg64 (.gpr 19) = a.readReg64 .x1) (b19 : vb.readReg64 (.gpr 19) = b.readReg64 .x1)
    (a20 : va.readReg64 (.gpr 20) = a.readReg64 .x2) (b20 : vb.readReg64 (.gpr 20) = b.readReg64 .x2)
    (a21 : va.readReg64 (.gpr 21) = a.readReg64 .x3) (b21 : vb.readReg64 (.gpr 21) = b.readReg64 .x3)
    (a22 : va.readReg64 (.gpr 22) = a.readReg64 .x4) (b22 : vb.readReg64 (.gpr 22) = b.readReg64 .x4) :
    CallPublicEq va vb := by
  refine ⟨viewA.symm.trans (pub.lookup.trans viewB),?_,?_⟩
  · simpa [Discv5.Bucket.ARM64.stack,pub.sp] using spA.trans (by simpa [Discv5.Bucket.ARM64.stack,pub.sp] using spB.symm)
  · exact entry_argument_public_registers a28 b28 a19 b19 a20 b20 a21 b21 a22 b22 pub.x0 pub.x1 pub.x2 pub.x3 pub.x4
end Discv5.SessionPut.ARM64
