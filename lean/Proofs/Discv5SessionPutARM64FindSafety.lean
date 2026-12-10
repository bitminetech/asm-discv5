import Proofs.Discv5SessionPutARM64FindView
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- Separation of the outer frame and both linked lookup images, stated using
the original stack pointer and public image base. -/
structure FindSafety (base : Address) (s : State) : Prop where
  caller : ∀ (i : Discv5.SessionFind.ARM64.Site) j, j < 4 →
    ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (Discv5.SessionFind.ARM64.sitePC (findEntryProxy base s).pc i+BitVec.ofNat 64 j)
  callee : ∀ i, i < Discv5.Model.ByteEqual.Image.arm64Words.length → ∀ j < 4,
    ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (Discv5.SessionFind.ARM64.target (findEntryProxy base s).pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j)
  put : ∀ (i : Site) (j : Nat), j < 4 →
    ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains (sitePC base i + BitVec.ofNat 64 j)
end Discv5.SessionPut.ARM64
