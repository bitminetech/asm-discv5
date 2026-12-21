import ImportedProofs.Secp256k1Sign.InitHashARM64
import ImportedProofs.Secp256k1Sign.InitLeafARM64

namespace Discv5.Init.ARM64.HashCall

open Discv5.Hash.ARM64
open Arm64

set_option maxRecDepth 34000
set_option maxHeartbeats 2400000

variable {s t u : State} {f : Frame} {l : LinkLayout}

variable {base copy sha keccak : BitVec 64} {calls : CallWords}

def Return (base copy sha keccak : BitVec 64) (calls : CallWords) (s t : State) (tr : CallTrace) :=
  Completed base copy sha keccak calls s t tr ∧ t.status = .Running ∧
    t.pc = s.readReg64 .lr ∧ tr.length ≤ instructionBound s

theorem pair (a : Entry base copy sha keccak calls s) (b : Entry base copy sha keccak calls u)
    (pub : PublicEq s u) :
    ∃ t v tr, Return base copy sha keccak calls s t tr ∧ Return base copy sha keccak calls u v tr := by
  have eq := _root_.ARM64.discv5_hash.equal
  obtain ⟨t,tr,left⟩ := eq.termination _ _ _ _ _ _ a
  obtain ⟨v,ts,right⟩ := eq.termination _ _ _ _ _ _ b
  have same := eq.publicTrace _ _ _ _ _ _ _ _ _ _ _ a b pub left.1 right.1
  subst ts
  exact ⟨t,v,tr,left,right⟩

theorem Return.resume {tr} (h : At f s (site .hash))
    (entry : Entry base copy sha keccak calls (invoke l f .hash s))
    (r : Return base copy sha keccak calls (invoke l f .hash s) t tr) :
    After f .hash t := by
  obtain ⟨pc,abi⟩ := _root_.ARM64.discv5_hash.equal.abi _ _ _ _ _ _ _ _ entry r.1
  exact ⟨⟨r.2.1,abi.stack.trans h.stack,(congrFun abi.nonvolatile 1).trans h.config,
    (congrFun abi.nonvolatile 2).trans h.stage,(congrFun abi.nonvolatile 3).trans h.output⟩,
    pc.trans (h.link (l := l))⟩

end Discv5.Init.ARM64.HashCall
