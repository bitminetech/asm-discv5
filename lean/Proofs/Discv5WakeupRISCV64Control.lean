import Proofs.Discv5WakeupRISCV64Scalar
import Proofs.Discv5BucketRISCV64Adjust

namespace Discv5.Wakeup.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement put_replace)

set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

def jumpTo (s : Machine) (next : Address) : Machine := put (put s .nextPC next) .PC next

theorem site_aligned {p : Placement} {initial : Machine} {base : Address}
    (entry : FrameEntry p initial base) (i : Index) : Sail.BitVec.access (sitePC base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  obtain ⟨even, fit⟩ := geometry (site_mem i)
  have bounded := entry.callerValid
  change base.toNat + 142 ≤ 2^64 at bounded
  have aligned := entry.alignment
  unfold sitePC
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show (siteAt i).offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (siteAt i).offset < 2^64 by omega)]
  omega

private theorem run_branch {s : Machine} (reg : Gpr) (value before next : Address) (imm : BitVec 13)
    (sense : Bool) (known : reg.read s = some value) (pc : s.regs.get? .PC = some before)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (choice : if (value == 0#64) == sense then before + imm.signExtend 64 = next else True)
    (aligned : Sail.BitVec.access next 0 = 0#1) :
    (executeScalar (.BTYPE (imm, .Regidx 0, .Regidx reg.number, if sense then .BEQ else .BNE))).run s =
      .ok (.Retire_Success ()) (if (value == 0#64) == sense then put s .nextPC next else s) := by
  have read := reg.run_read s value known
  have zero : (rX_bits (.Regidx 0#5)).run s = .ok 0#64 s := rfl
  have off : sign_extend (m := 64) imm = imm.signExtend 64 := rfl
  have goes (same : before + imm.signExtend 64 = next) :
      (jump_to (before + imm.signExtend 64)).run s = .ok (.Retire_Success ()) (put s .nextPC next) := by
    rw [same]
    exact permit_jump s _ aligned compressed
  by_cases same : value = 0#64
  · cases sense
    · simp [executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
        execute_BTYPE, run_bind, run_pure, read, zero, same, RETIRE_SUCCESS]
    · have atTarget : before + imm.signExtend 64 = next := by simpa [same] using choice
      simp [executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
        execute_BTYPE, run_bind, run_pure, read, zero, same, off, run_read s .PC before pc, goes atTarget]
  · cases sense
    · have atTarget : before + imm.signExtend 64 = next := by simpa [same] using choice
      simp [executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
        execute_BTYPE, run_bind, run_pure, read, zero, same, off, run_read s .PC before pc, goes atTarget]
    · simp [executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
        execute_BTYPE, run_bind, run_pure, read, zero, same, RETIRE_SUCCESS]

theorem Cursor.branchAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base i s) (reg : Gpr) (value : Address)
    (sense taken : Bool) (imm : BitVec 13)
    (known : reg.read (prepared base i s) = some value)
    (opcode : (siteAt i).scalar = .BTYPE (imm, .Regidx 0, .Regidx reg.number, if sense then .BEQ else .BNE))
    (test : ((value == 0#64) == sense) = taken)
    (dest : BitVec.ofNat 64 (siteAt i).offset +
        (if taken then imm.signExtend 64 else BitVec.ofNat 64 (siteAt i).encoding.width) =
      BitVec.ofNat 64 (siteAt j).offset) :
    Replay base (link initial) s [event base i] (jumpTo s (sitePC base j)) ∧
      Cursor p initial base j (jumpTo s (sitePC base j)) := by
  let u := prepared base i s
  have f : Frame p initial u := cursor.frame.put .nextPC (fallthrough base i) rfl
  have pc : u.regs.get? .PC = some (sitePC base i) := (read_put_other _ _ _ _ (by decide)).trans cursor.pc
  have edge : sitePC base i + (if taken then imm.signExtend 64 else BitVec.ofNat 64 (siteAt i).encoding.width)
      = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, dest]
  have native := run_branch reg value (sitePC base i) (sitePC base j) imm sense known pc
    (entry.platform.profile u f.stable).1 (by
      rw [test]
      cases taken
      · trivial
      · exact edge) (site_aligned entry j)
  rw [test] at native
  have effect : (executeScalar (siteAt i).scalar).run u =
      .ok (.Retire_Success ()) (put s .nextPC (sitePC base j)) := by
    rw [opcode]
    cases taken
    · have fallEq : fallthrough base i = sitePC base j := edge
      change _ = EStateM.Result.ok (ExecutionResult.Retire_Success ()) u at native
      rw [← fallEq]
      exact native
    · simpa only [u, prepared, put_replace, if_pos rfl] using native
  have path := cursor.one entry effect (sitePC base j) (read_put _ _ _)
  have obs : observed s (sitePC base i) (siteAt i) = event base i := by simp [observed, event, effectiveAddress, opcode]
  rw [obs] at path
  exact ⟨path, (cursor.frame.put .nextPC _ rfl).put .PC _ rfl, read_put _ _ _⟩

def called (base : Address) (s : Machine) : Machine :=
  put (put (put s .nextPC (target base)) .x1 (resume base)) .PC (target base)

theorem call_action {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 33 s)
    (aligned : Sail.BitVec.access (target base) 0 = 0#1) :
    Replay base (link initial) s [event base 33] (called base s) ∧ Frame p initial (called base s) := by
  let u := prepared base 33 s
  have f : Frame p initial u := cursor.frame.put .nextPC (fallthrough base 33) rfl
  have site : sitePC base 33 = base + 102#64 := rfl
  have fall : fallthrough base 33 = resume base := resume_at_call base
  have pc : u.regs.get? .PC = some (base + 102#64) := by
    rw [← site]
    exact (read_put_other _ _ _ _ (by decide)).trans cursor.pc
  have next : u.regs.get? .nextPC = some (resume base) := by rw [← fall]; exact read_put _ _ _
  let imm : BitVec 21 := -10742
  have lands : base + 102#64 + imm.signExtend 64 = target base := target_at_call base
  have effect : (executeScalar (siteAt 33).scalar).run u =
      .ok (.Retire_Success ()) (put (put s .nextPC (target base)) .x1 (resume base)) := by
    have run := Discv5.Bucket.RISCV64.jump_link imm _ _ pc next (lands.symm ▸ aligned)
      (entry.platform.profile u f.stable).1
    change (Discv5.Bucket.RISCV64.executeScalar (.JAL (-10742, .Regidx 1))).run _ = _
    rw [lands] at run
    simpa only [u, prepared, put_replace] using run
  have nextPC : (put (put s .nextPC (target base)) .x1 (resume base)).regs.get? .nextPC = some (target base) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact ⟨cursor.one entry effect _ nextPC, ((cursor.frame.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩

theorem return_path {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 41 s)
    (known : s.regs.get? .x1 = some (link initial)) :
    Replay base (link initial) s [event base 41] (jumpTo s (link initial)) ∧ Frame p initial (jumpTo s (link initial)) := by
  let u := prepared base 41 s
  have f : Frame p initial u := cursor.frame.put .nextPC _ rfl
  have input : u.regs.get? .x1 = some (link initial) := (read_put_other _ _ _ _ (by decide)).trans known
  obtain ⟨compressed, pads⟩ := entry.platform.profile u f.stable
  have effect : (executeScalar (siteAt 41).scalar).run u =
      .ok (.Retire_Success ()) (put s .nextPC (link initial)) := by
    have run := run_link_return u _ _ input (read_put _ _ _)
      (halfword_aligned_of_toNat _ entry.linkAligned) compressed pads
    change (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run u = _
    simpa only [u, prepared, put_replace] using run
  exact ⟨cursor.one entry effect _ (read_put _ _ _), (cursor.frame.put .nextPC _ rfl).put .PC _ rfl⟩

end Discv5.Wakeup.RISCV64
