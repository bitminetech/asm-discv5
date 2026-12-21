import ImportedProofs.Secp256k1Sign.InitHashX86_64
import ImportedProofs.Secp256k1Sign.InitLeafX86_64

namespace Discv5.Init.X86_64.HashCall

open Discv5.Hash.X86_64
open X86

set_option maxRecDepth 34000
set_option maxHeartbeats 2400000

variable {s t u : Cpu} {f : Frame} {l : LinkLayout}

variable {base sha keccak : Val} {sw kw : UInt32} {a b : Crypto.Baseline.Authority}

def Return (base sha keccak : Val) (sw kw : UInt32) (s t : Cpu) (tr : List Crypto.X86_64.Event) :=
  Completed base sha keccak sw kw s t 64 tr ∧ t.ms = none ∧
    t.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    (allEvents base sha keccak s 64 tr).length ≤ instructionBound s

theorem pair (one : Entry base sha keccak sw kw s 64 a) (two : Entry base sha keccak sw kw u 64 b)
    (pub : SamePublic s u) :
    ∃ t v tr ts, Return base sha keccak sw kw s t tr ∧ Return base sha keccak sw kw u v ts ∧
      allEvents base sha keccak s 64 tr = allEvents base sha keccak u 64 ts := by
  have eq := _root_.X86_64.discv5_hash.equal
  obtain ⟨t,tr,left⟩ := eq.termination.1 _ _ _ _ _ _ _ _ one
  obtain ⟨v,ts,right⟩ := eq.termination.1 _ _ _ _ _ _ _ _ two
  exact ⟨t,v,tr,ts,left,right,eq.publicTrace _ _ _ _ _ _ _ _ _ _ _ _ pub left.1 right.1⟩

theorem Return.resume {tr} (h : At f s (site .hash))
    (entry : Entry base sha keccak sw kw (invoke l f .hash s) 64 a)
    (r : Return base sha keccak sw kw (invoke l f .hash s) t tr) :
    After f .hash t := by
  obtain ⟨pc,stack,regs,platform⟩ := _root_.X86_64.discv5_hash.equal.abi _ _ _ _ _ _ _ _ _ _ entry r.1
  have dir := congrArg (fun a => a.2.2.2.2.2) platform
  change t.regs.get .rsp = s.regs.get .rsp - 8#64 + 8#64 at stack
  rw [h.stack,BitVec.sub_add_cancel] at stack
  exact ⟨⟨r.2.1,dir.trans h.direction,stack,(regs 0).trans h.config,
    (regs 1).trans h.stage,(regs 2).trans h.output⟩,pc.trans (pushed l .hash f s)⟩

end Discv5.Init.X86_64.HashCall
