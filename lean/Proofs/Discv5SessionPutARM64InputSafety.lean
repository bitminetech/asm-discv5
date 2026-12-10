import Proofs.Discv5SessionPutARM64CopyView
import Proofs.Discv5SessionPutARM64FindView
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- Stability and nonaliasing of public inputs and the two secret keys through
the checked calls and scalar stores. Key contents do not occur in this policy. -/
structure InputSafety (base : Address) (s : State) : Prop where
  id : ∀ i < 32, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x1+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains (s.readReg64 .x1+BitVec.ofNat 64 i)
  endpoint : ∀ i < 32, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x2+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains (s.readReg64 .x2+BitVec.ofNat 64 i)
  writeKey : ∀ i < 16, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x3+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains (s.readReg64 .x3+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 64 (s.readReg64 .x3+BitVec.ofNat 64 i)
  readKey : ∀ i < 16, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x4+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains (s.readReg64 .x4+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 64 (s.readReg64 .x4+BitVec.ofNat 64 i)
  clock : ∀ i < 8, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x0+24#64+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains (s.readReg64 .x0+24#64+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 64 (s.readReg64 .x0+24#64+BitVec.ofNat 64 i)
  keyWrites : ∀ j < 2, ∀ k < 8, ∀ off ∈ [72,80], ¬Discv5.Zero.ARM64.Within (selectedAtEntry s+BitVec.ofNat 64 off) 8 (s.readReg64 .x4+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)
  clockWrites : ∀ k < 8, ∀ off ∈ [72,80,88,96,104], ¬Discv5.Zero.ARM64.Within (selectedAtEntry s+BitVec.ofNat 64 off) 8 (s.readReg64 .x0+24#64+BitVec.ofNat 64 k)
end Discv5.SessionPut.ARM64
