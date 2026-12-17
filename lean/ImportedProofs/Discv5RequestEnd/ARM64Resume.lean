import ImportedProofs.Discv5RequestEnd.ARM64SearchEntry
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

theorem find_return {u : State} {ys} (entry : NodeFind.ARM64.Entry u)
    (run : NodeFind.ARM64.Completed u t ys) : Returned u t := by
  have abi := ARM64.discv5_node_find.equal.abi u t ys entry run
  obtain ⟨pc,sp,machine,reg⟩ := abi
  refine ⟨pc,sp,run.2.2,?_,PacketEncode.ARM64.platform_of_kept machine (reg 18 (by decide))⟩
  intro r lo hi
  have keep : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat ≤ 30 →
      NodeFind.ARM64.preservedRegister k = true := by decide +kernel
  exact reg r (keep r lo hi)

theorem search_return {u : State} {ys} (entry : CandidateFind.ARM64.Entry u)
    (run : CandidateFind.ARM64.Completed u t ys) : Returned u t := by
  have abi := ARM64.discv5_candidate_find.equal.abi u t ys entry run
  obtain ⟨pc,sp,live,reg⟩ := abi
  have machine := (CandidateFind.ARM64.post ARM64.discv5_equal.equal entry run).2.1.preserved.ambient
  refine ⟨pc,sp,live,?_,PacketEncode.ARM64.platform_of_kept machine (reg 18 (by decide))⟩
  intro r lo hi
  have keep : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat ≤ 30 →
      CandidateFind.ARM64.preserveReg k = true := by decide +kernel
  exact reg r (keep r lo hi)

end Discv5.RequestEnd.ARM64
