import ImportedProofs.Secp256k1Sign.WhoSearchScopeX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view Protected protect)
open Discv5.RecordBuild.X86_64 (parent_append Covered covered_add covered_self reported EventsSafe)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

theorem PlainArgs.inside {e : Edge} (a : PlainArgs l e)
    (ip : t.rip = s.rip + BitVec.ofNat 64 (offset (.args e)))
    (top : t.regs.rsp = s.regs.rsp - 56) (live : t.ms = none) :
    bounded s i (invokeEvents l e t) := by
  obtain ⟨pc,stack,_,_,trace⟩ := a t _ live ip
  have sp : (execute (block l (.args e)) t).regs.rsp = t.regs.rsp := stack
  rw [invokeEvents,trace,call_events,pc,sp,top,ip]
  have fit : offset (.args e) + ((block l (.args e)).map Instr.len).sum ≤ 608 ∧ site e + 5 ≤ 608 := by
    cases e <;> cases l <;> decide +kernel
  have line (ops : List Instr) (d : Nat) (small : d + (ops.map Instr.len).sum ≤ 608) :
      contained s i (plainTrace ops (s.rip + BitVec.ofNat 64 d)) := by
    induction ops generalizing d with
    | nil => simp [plainTrace,contained]
    | cons op ops ih =>
      rw [plainTrace,BitVec.add_assoc,← BitVec.ofNat_add]
      simp only [List.map_cons,List.sum_cons] at small
      intro b hit
      rcases List.mem_cons.mp hit with rfl | later
      · simp only [covered_add,BitVec.toNat_ofNat,List.not_mem_nil,false_implies,implies_true,and_true]
        omega
      · exact ih _ (by omega) _ later
  intro b hit
  rcases List.mem_cons.mp hit with rfl | later
  · exact line _ _ fit.1
  · obtain rfl := List.mem_singleton.mp later
    intro event mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨?_,?_⟩
    · simp only [callInstruction,covered_add,BitVec.toNat_ofNat]
      omega
    · intro d seen
      obtain rfl := List.mem_singleton.mp seen
      exact .inr (.inl ((covered_self _ _ _).mpr (by exact Nat.le_refl 8)))

theorem AtDerive.inside {g pt x y es fs} (h : AtDerive g l s i j pt v x y es fs) :
    bounded s i (identityEvents l v x y) := by
  have first := h.copies.first
  rw [identityEvents,bounded_append,bounded_append]
  exact ⟨⟨(plain_copy_local l).inside h.start.pc h.start.active.stack h.start.active.live,
    (plain_copy_remote l).inside first.pc first.next.stack first.next.live⟩,
    (plain_derive l).inside h.copies.pc h.copies.next.stack h.copies.next.live⟩

end Discv5.OnWhoareyou.X86_64
