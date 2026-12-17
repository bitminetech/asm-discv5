import ImportedProofs.Discv5RequestEnd.ARM64RemoveApply
namespace Discv5.RequestEnd.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem remove_return {u : State} {ys} (entry : Requirements.NodeRemove.ARM64.Entry u)
    (run : Requirements.NodeRemove.ARM64.Completed u t ys) : Returned u t := by
  obtain ⟨pc,keep,sp⟩ := ARM64.discv5_node_remove.equal.abi u t ys entry run
  refine ⟨pc,sp,(congrArg State.status keep.ambientEq).trans entry.call.start.live,?_,?_⟩
  · intro r lo hi
    have kept : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat ≤ 30 →
        ¬ Model.NodeRemove.ARM64.clobbered k := by
      unfold Model.NodeRemove.ARM64.clobbered
      decide +kernel
    have notLast : r ≠ 31#5 := by intro eq; subst r; exact (by decide : ¬ (31#5).toNat ≤ 30) hi
    simpa [State.readReg64,notLast] using keep.registers r (kept r lo hi)
  · have vec := congrArg State.vregs keep.ambientEq
    have fp := congrArg State.fpsr keep.ambientEq
    have tp := congrArg State.tpidrEl0 keep.ambientEq
    exact Prod.ext vec (Prod.ext fp (Prod.ext tp (keep.registers 18 (by unfold Model.NodeRemove.ARM64.clobbered; decide))))

end Discv5.RequestEnd.ARM64
