import Proofs.Discv5RequestMessageRISCV64Scalar
import Proofs.Discv5BucketRISCV64Adjust

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement put_replace)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def jumpTo (s : Machine) (next : Address) : Machine :=
  put (put s .nextPC next) .PC next

theorem site_aligned {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (i : Fin 71) : Sail.BitVec.access (sitePC base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have even := (geometry (site_mem i)).1
  have fit := (geometry (site_mem i)).2.1
  change (siteAt i).offset + 2 ≤ 182 at fit
  have bounded := entry.codeValid (callerCode base) (by simp [code])
  change base.toNat + 184 ≤ 2^64 at bounded
  have aligned := entry.alignment
  unfold sitePC
  have offSmall : (siteAt i).offset < 2^64 := by omega
  have sumSmall : base.toNat + (siteAt i).offset < 2^64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offSmall, Nat.mod_eq_of_lt sumSmall]
  omega

def branchTest (unsignedGreater : Bool) (lhs rhs : Address) : Bool :=
  if unsignedGreater then Functions.zopz0zKzJ_u lhs rhs else lhs != rhs

private theorem run_branch {s : Machine} (lhs rhs : Gpr) (left right before next : Address) (imm : BitVec 13)
    (unsignedGreater : Bool) (l : lhs.read s = some left) (r : rhs.read s = some right)
    (pc : s.regs.get? .PC = some before)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (choice : if branchTest unsignedGreater left right then before + imm.signExtend 64 = next else True)
    (aligned : Sail.BitVec.access next 0 = 0#1) :
    (executeScalar (.BTYPE (imm, .Regidx rhs.number, .Regidx lhs.number,
      if unsignedGreater then .BGEU else .BNE))).run s =
      .ok (.Retire_Success ()) (if branchTest unsignedGreater left right then put s .nextPC next else s) := by
  have readL := lhs.run_read s left l
  have readR := rhs.run_read s right r
  have off : sign_extend (m := 64) imm = imm.signExtend 64 := rfl
  have goes (same : before + imm.signExtend 64 = next) :
      (jump_to (before + imm.signExtend 64)).run s = .ok (.Retire_Success ()) (put s .nextPC next) := by
    rw [same]
    exact permit_jump s _ aligned compressed
  by_cases taken : branchTest unsignedGreater left right = true
  · have same := goes (by simpa only [taken, if_true] using choice)
    cases unsignedGreater <;>
      simp [branchTest] at taken <;>
      simp [executeScalar, MsgFinish.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar,
        Discv5.LogDistance.RISCV64.executeScalar, execute_BTYPE, run_bind, run_pure,
        readL, readR, branchTest, taken, off, run_read s .PC before pc, same]
  · have skipped : branchTest unsignedGreater left right = false := Bool.eq_false_iff.mpr taken
    cases unsignedGreater <;>
      simp [branchTest] at skipped <;>
      simp [executeScalar, MsgFinish.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar,
        Discv5.LogDistance.RISCV64.executeScalar, execute_BTYPE, run_bind, run_pure,
        readL, readR, branchTest, skipped, RETIRE_SUCCESS]

theorem Cursor.branchAt {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 71}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (lhs rhs : Gpr) (left right : Address)
    (unsignedGreater taken : Bool) (imm : BitVec 13)
    (knownL : lhs.read (prepared base i s) = some left)
    (knownR : rhs.read (prepared base i s) = some right)
    (op : (siteAt i).scalar = .BTYPE (imm, .Regidx rhs.number, .Regidx lhs.number,
      if unsignedGreater then .BGEU else .BNE))
    (test : branchTest unsignedGreater left right = taken)
    (dest : BitVec.ofNat 64 (siteAt i).offset +
        (if taken then imm.signExtend 64 else BitVec.ofNat 64 (siteAt i).encoding.width) =
      BitVec.ofNat 64 (siteAt j).offset) :
    CallerReplay base (link initial) s [event base i] (jumpTo s (sitePC base j)) ∧
      Cursor p initial base j (jumpTo s (sitePC base j)) := by
  let u := prepared base i s
  let fall := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
  have f : Frame p initial u := c.frame.put .nextPC fall rfl
  have pc : u.regs.get? .PC = some (sitePC base i) := (read_put_other _ _ _ _ (by decide)).trans c.pc
  have edge : sitePC base i + (if taken then imm.signExtend 64 else BitVec.ofNat 64 (siteAt i).encoding.width)
      = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, dest]
  have native := run_branch lhs rhs left right (sitePC base i) (sitePC base j) imm unsignedGreater knownL knownR pc
    (entry.platform.profile u f.stable.1).1 (by
      rw [test]
      cases taken
      · trivial
      · exact edge) (site_aligned entry j)
  rw [test] at native
  have effect : (executeScalar (siteAt i).scalar).run u =
      .ok (.Retire_Success ()) (put s .nextPC (sitePC base j)) := by
    rw [op]
    cases taken
    · have fallEq : fall = sitePC base j := edge
      change _ = EStateM.Result.ok (ExecutionResult.Retire_Success ()) u at native
      change _ = EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (sitePC base j))
      rw [← fallEq]
      exact native
    · simpa only [u, prepared, put_replace, if_pos rfl] using native
  have path := retire_at entry c.frame (site_mem i) c.pc effect (read_put _ _ _)
  have obs : observed s (base + BitVec.ofNat 64 (siteAt i).offset) (siteAt i) = event base i := by
    have noData : effectiveAddress s (siteAt i) = 0 := by simp [effectiveAddress, op]
    simp only [observed, noData, event, sitePC]
  rw [obs] at path
  exact ⟨path, ⟨(c.frame.put .nextPC _ rfl).put .PC _ rfl, read_put _ _ _,
    (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans c.stack), c.memory⟩⟩

theorem Cursor.jumpAt {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 71}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (imm : BitVec 21)
    (op : (siteAt i).scalar = .JAL (imm, .Regidx 0))
    (dest : BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 = BitVec.ofNat 64 (siteAt j).offset) :
    CallerReplay base (link initial) s [event base i] (jumpTo s (sitePC base j)) ∧
      Cursor p initial base j (jumpTo s (sitePC base j)) := by
  let u := prepared base i s
  let fall := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
  have f : Frame p initial u := c.frame.put .nextPC fall rfl
  have pc : u.regs.get? .PC = some (sitePC base i) := (read_put_other _ _ _ _ (by decide)).trans c.pc
  have edge : sitePC base i + imm.signExtend 64 = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, dest]
  have effect : (executeScalar (siteAt i).scalar).run u =
      .ok (.Retire_Success ()) (put s .nextPC (sitePC base j)) := by
    rw [op]
    simp only [executeScalar, MsgFinish.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
      execute_JAL, get_next_pc, run_bind, run_read u .nextPC fall (read_put _ _ _),
      run_read u .PC _ pc, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, edge,
      permit_jump u _ (site_aligned entry j) (entry.platform.profile u f.stable.1).1]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put u .nextPC (sitePC base j)) = _
    rw [show u = put s .nextPC fall from rfl, put_replace]
  have path := retire_at entry c.frame (site_mem i) c.pc effect (read_put _ _ _)
  have obs : observed s (base + BitVec.ofNat 64 (siteAt i).offset) (siteAt i) = event base i := by
    have noData : effectiveAddress s (siteAt i) = 0 := by simp [effectiveAddress, op]
    simp only [observed, noData, event, sitePC]
  rw [obs] at path
  exact ⟨path, ⟨(c.frame.put .nextPC _ rfl).put .PC _ rfl, read_put _ _ _,
    (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans c.stack), c.memory⟩⟩

end Discv5.RequestMessage.RISCV64
