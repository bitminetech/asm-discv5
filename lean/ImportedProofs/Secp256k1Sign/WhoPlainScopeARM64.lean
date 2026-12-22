import ImportedProofs.Secp256k1Sign.WhoSearchScopeARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

theorem PlainArgs.inside {e : Edge} (a : PlainArgs l e)
    (ip : t.pc = s.pc + BitVec.ofNat 64 (offset (.args e))) :
    bounded s i (invokeEvents l e t) := by
  obtain ⟨pc,_,_,trace⟩ := a t _ ip
  rw [invokeEvents,trace,call_events _ _ _ _ pc,pc,ip]
  have fit : offset (.args e) + (block l (.args e)).length * 4 ≤ 584 ∧ site e + 4 ≤ 584 := by
    cases e <;> cases l <;> decide +kernel
  have line (ops : List Instr) (d : Nat) (small : d + ops.length * 4 ≤ 584) :
      contained s i (linear (s.pc + BitVec.ofNat 64 d) t.sp (ops.map fun _ => [])) := by
    induction ops generalizing d with
    | nil => simp [linear,contained]
    | cons op ops ih =>
      rw [List.map_cons,linear,BitVec.add_assoc,show (4 : Address) = BitVec.ofNat 64 4 from rfl,
        ← BitVec.ofNat_add]
      simp only [List.length_cons] at small
      intro b hit
      rcases List.mem_cons.mp hit with rfl | later
      · simp only [observation,covered_add,BitVec.toNat_ofNat,List.not_mem_nil,false_implies,
          implies_true,and_true]
        omega
      · exact ih _ (by omega) _ later
  intro b hit
  rcases List.mem_cons.mp hit with rfl | later
  · exact line _ _ fit.1
  · obtain rfl := List.mem_singleton.mp later
    simp only [contained,List.mem_singleton,forall_eq,observation,covered_add,
      BitVec.toNat_ofNat,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem AtDerive.inside {pt x y es fs} (a : AtDerive l s i j pt v x y es fs) :
    bounded s i (identityEvents l v x y) := by
  rw [identityEvents,bounded_append,bounded_append]
  exact ⟨⟨(plain_copy_local l).inside a.start.pc,(plain_copy_remote l).inside a.copies.first.pc⟩,
    (plain_derive l).inside a.copies.pc⟩

end Discv5.OnWhoareyou.ARM64
