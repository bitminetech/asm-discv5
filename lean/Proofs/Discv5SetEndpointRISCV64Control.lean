import Proofs.Discv5SetEndpointRISCV64Scalar
import Proofs.Discv5BucketRISCV64Adjust

namespace Discv5.SetEndpoint.RISCV64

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
    (entry : Entry p initial base) (i : SiteIndex) : Sail.BitVec.access (sitePC base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have even := (geometry (listed i)).1
  have fit := (geometry (listed i)).2
  have positive : 0 < (siteAt i).encoding.width := by
    cases (siteAt i).encoding <;> simp [Discv5.LogDistance.RISCV64.Encoding.width]
  have len : image.length = 204 := by decide +kernel
  have valid := entry.textValid (callerCode base) (by simp [codeRegions])
  have bounded : base.toNat + 204 ≤ 2^64 := valid
  have aligned := entry.alignment
  unfold sitePC
  have offSmall : (siteAt i).offset < 2^64 := by omega
  have sumSmall : base.toNat + (siteAt i).offset < 2^64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offSmall, Nat.mod_eq_of_lt sumSmall]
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
    · simp [executeScalar, Discv5.CandidateFind.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
        execute_BTYPE, run_bind, run_pure, read, zero, same, RETIRE_SUCCESS]
    · have atTarget : before + imm.signExtend 64 = next := by simpa [same] using choice
      simp [executeScalar, Discv5.CandidateFind.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
        execute_BTYPE, run_bind, run_pure, read, zero, same, off, run_read s .PC before pc, goes atTarget]
  · cases sense
    · have atTarget : before + imm.signExtend 64 = next := by simpa [same] using choice
      simp [executeScalar, Discv5.CandidateFind.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
        execute_BTYPE, run_bind, run_pure, read, zero, same, off, run_read s .PC before pc, goes atTarget]
    · simp [executeScalar, Discv5.CandidateFind.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
        execute_BTYPE, run_bind, run_pure, read, zero, same, RETIRE_SUCCESS]

theorem Cursor.branchAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (reg : Gpr) (value : Address)
    (sense taken : Bool) (imm : BitVec 13)
    (known : reg.read (prepared base i s) = some value)
    (op : (siteAt i).scalar = .BTYPE (imm, .Regidx 0, .Regidx reg.number, if sense then .BEQ else .BNE))
    (test : ((value == 0#64) == sense) = taken)
    (dest : BitVec.ofNat 64 (siteAt i).offset +
        (if taken then imm.signExtend 64 else BitVec.ofNat 64 (siteAt i).encoding.width) =
      BitVec.ofNat 64 (siteAt j).offset) :
    Replay p base (link initial) s [.caller (observation s base i)] (jumpTo s (sitePC base j)) ∧
      Cursor p initial base j (jumpTo s (sitePC base j)) := by
  let u := prepared base i s
  let fall := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
  have f : Frame p initial u := c.frame.put .nextPC fall rfl
  have pc : u.regs.get? .PC = some (sitePC base i) := (read_put_other _ _ _ _ (by decide)).trans c.pc
  have edge : sitePC base i + (if taken then imm.signExtend 64 else BitVec.ofNat 64 (siteAt i).encoding.width)
      = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, dest]
  have native := run_branch reg value (sitePC base i) (sitePC base j) imm sense known pc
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
  have path := retire_at i entry c.frame c.pc effect (read_put _ _ _)
  exact ⟨path, ⟨(c.frame.put .nextPC _ rfl).put .PC _ rfl, read_put _ _ _,
    (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans c.stack)⟩⟩

theorem Cursor.orderAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (left right : Gpr) (a b : Address)
    (less taken : Bool) (imm : BitVec 13)
    (leftKnown : left.read (prepared base i s) = some a)
    (rightKnown : right.read (prepared base i s) = some b)
    (op : (siteAt i).scalar = .BTYPE (imm, .Regidx right.number, .Regidx left.number, if less then .BLTU else .BGEU))
    (test : (if less then decide (a.toNat < b.toNat) else decide (b.toNat ≤ a.toNat)) = taken)
    (dest : BitVec.ofNat 64 (siteAt i).offset +
        (if taken then imm.signExtend 64 else BitVec.ofNat 64 (siteAt i).encoding.width) =
      BitVec.ofNat 64 (siteAt j).offset) :
    Replay p base (link initial) s [.caller (observation s base i)] (jumpTo s (sitePC base j)) ∧
      Cursor p initial base j (jumpTo s (sitePC base j)) := by
  let u := prepared base i s
  let fall := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
  have f : Frame p initial u := c.frame.put .nextPC fall rfl
  have pc : u.regs.get? .PC = some (sitePC base i) := (read_put_other _ _ _ _ (by decide)).trans c.pc
  have edge : sitePC base i + (if taken then imm.signExtend 64 else BitVec.ofNat 64 (siteAt i).encoding.width)
      = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, dest]
  have rdLeft := left.run_read u a leftKnown
  have rdRight := right.run_read u b rightKnown
  have go (h : taken = true) : (jump_to (sitePC base i + imm.signExtend 64)).run u =
      .ok (.Retire_Success ()) (put u .nextPC (sitePC base j)) := by
    have jump : sitePC base i + imm.signExtend 64 = sitePC base j := by simpa [h] using edge
    rw [jump]
    exact permit_jump u _ (site_aligned entry j) (entry.platform.profile u f.stable.1).1
  have native : (executeScalar (.BTYPE (imm, .Regidx right.number, .Regidx left.number,
      if less then .BLTU else .BGEU))).run u =
      .ok (.Retire_Success ()) (if taken then put u .nextPC (sitePC base j) else u) := by
    cases less <;> cases taken
    all_goals
      simp [executeScalar, Discv5.CandidateFind.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
        execute_BTYPE, run_bind, run_pure, rdLeft, rdRight, RETIRE_SUCCESS, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt] at test ⊢
      try simp [test, run_bind, run_pure, run_read u .PC _ pc, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, go rfl]
    all_goals first | rw [if_neg (by omega)]; rfl | simp_all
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
  have path := retire_at i entry c.frame c.pc effect (read_put _ _ _)
  exact ⟨path, ⟨(c.frame.put .nextPC _ rfl).put .PC _ rfl, read_put _ _ _,
    (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans c.stack)⟩⟩

theorem Cursor.equalAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (left right : Gpr) (a b : Address)
    (taken : Bool) (imm : BitVec 13)
    (leftKnown : left.read (prepared base i s) = some a)
    (rightKnown : right.read (prepared base i s) = some b)
    (op : (siteAt i).scalar = .BTYPE (imm, .Regidx right.number, .Regidx left.number, .BEQ))
    (test : decide (a = b) = taken)
    (dest : BitVec.ofNat 64 (siteAt i).offset +
        (if taken then imm.signExtend 64 else BitVec.ofNat 64 (siteAt i).encoding.width) =
      BitVec.ofNat 64 (siteAt j).offset) :
    Replay p base (link initial) s [.caller (observation s base i)] (jumpTo s (sitePC base j)) ∧
      Cursor p initial base j (jumpTo s (sitePC base j)) := by
  let u := prepared base i s
  let fall := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
  have f : Frame p initial u := c.frame.put .nextPC fall rfl
  have pc : u.regs.get? .PC = some (sitePC base i) := (read_put_other _ _ _ _ (by decide)).trans c.pc
  have edge : sitePC base i + (if taken then imm.signExtend 64 else BitVec.ofNat 64 (siteAt i).encoding.width)
      = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, dest]
  have rdLeft := left.run_read u a leftKnown
  have rdRight := right.run_read u b rightKnown
  have go (h : taken = true) : (jump_to (sitePC base i + imm.signExtend 64)).run u =
      .ok (.Retire_Success ()) (put u .nextPC (sitePC base j)) := by
    have jump : sitePC base i + imm.signExtend 64 = sitePC base j := by simpa [h] using edge
    rw [jump]
    exact permit_jump u _ (site_aligned entry j) (entry.platform.profile u f.stable.1).1
  have native : (executeScalar (.BTYPE (imm, .Regidx right.number, .Regidx left.number,
      .BEQ))).run u =
      .ok (.Retire_Success ()) (if taken then put u .nextPC (sitePC base j) else u) := by
    by_cases eq : a = b
    · subst b
      have take : taken = true := by simpa using test.symm
      simp [take, executeScalar, Discv5.CandidateFind.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar,
        Discv5.LogDistance.RISCV64.executeScalar, execute_BTYPE, run_bind, run_pure,
        rdLeft, rdRight, RETIRE_SUCCESS, run_read u .PC _ pc,
        show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, go take]
    · have take : taken = false := by simpa [eq] using test.symm
      simp [take, eq, executeScalar, Discv5.CandidateFind.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar,
        Discv5.LogDistance.RISCV64.executeScalar, execute_BTYPE, run_bind, run_pure,
        rdLeft, rdRight, RETIRE_SUCCESS]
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
  have path := retire_at i entry c.frame c.pc effect (read_put _ _ _)
  exact ⟨path, ⟨(c.frame.put .nextPC _ rfl).put .PC _ rfl, read_put _ _ _,
    (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans c.stack)⟩⟩

theorem Cursor.notEqualAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (left right : Gpr) (a b : Address)
    (taken : Bool) (imm : BitVec 13)
    (leftKnown : left.read (prepared base i s) = some a)
    (rightKnown : right.read (prepared base i s) = some b)
    (op : (siteAt i).scalar = .BTYPE (imm, .Regidx right.number, .Regidx left.number, .BNE))
    (test : decide (a ≠ b) = taken)
    (dest : BitVec.ofNat 64 (siteAt i).offset +
        (if taken then imm.signExtend 64 else BitVec.ofNat 64 (siteAt i).encoding.width) =
      BitVec.ofNat 64 (siteAt j).offset) :
    Replay p base (link initial) s [.caller (observation s base i)] (jumpTo s (sitePC base j)) ∧
      Cursor p initial base j (jumpTo s (sitePC base j)) := by
  let u := prepared base i s
  let fall := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
  have f : Frame p initial u := c.frame.put .nextPC fall rfl
  have pc : u.regs.get? .PC = some (sitePC base i) := (read_put_other _ _ _ _ (by decide)).trans c.pc
  have edge : sitePC base i + (if taken then imm.signExtend 64 else BitVec.ofNat 64 (siteAt i).encoding.width)
      = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, dest]
  have rdLeft := left.run_read u a leftKnown
  have rdRight := right.run_read u b rightKnown
  have go (h : taken = true) : (jump_to (sitePC base i + imm.signExtend 64)).run u =
      .ok (.Retire_Success ()) (put u .nextPC (sitePC base j)) := by
    have jump : sitePC base i + imm.signExtend 64 = sitePC base j := by simpa [h] using edge
    rw [jump]
    exact permit_jump u _ (site_aligned entry j) (entry.platform.profile u f.stable.1).1
  have native : (executeScalar (.BTYPE (imm, .Regidx right.number, .Regidx left.number,
      .BNE))).run u =
      .ok (.Retire_Success ()) (if taken then put u .nextPC (sitePC base j) else u) := by
    by_cases eq : a = b
    · subst b
      have take : taken = false := by simpa using test.symm
      simp [take, executeScalar, Discv5.CandidateFind.RISCV64.executeScalar,
        Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
        execute_BTYPE, run_bind, run_pure, rdLeft, rdRight, RETIRE_SUCCESS]
    · have take : taken = true := by simpa [eq] using test.symm
      simp [take, eq, executeScalar, Discv5.CandidateFind.RISCV64.executeScalar,
        Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
        execute_BTYPE, run_bind, run_pure, rdLeft, rdRight, RETIRE_SUCCESS,
        run_read u .PC _ pc, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, go take]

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
  have path := retire_at i entry c.frame c.pc effect (read_put _ _ _)
  exact ⟨path, ⟨(c.frame.put .nextPC _ rfl).put .PC _ rfl, read_put _ _ _,
    (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans c.stack)⟩⟩

theorem Cursor.jumpAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (imm : BitVec 21)
    (op : (siteAt i).scalar = .JAL (imm, .Regidx 0))
    (dest : BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 = BitVec.ofNat 64 (siteAt j).offset) :
    Replay p base (link initial) s [.caller (observation s base i)] (jumpTo s (sitePC base j)) ∧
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
    simp only [executeScalar, Discv5.CandidateFind.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
      execute_JAL, get_next_pc, run_bind, run_read u .nextPC fall (read_put _ _ _),
      run_read u .PC _ pc, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, edge,
      permit_jump u _ (site_aligned entry j) (entry.platform.profile u f.stable.1).1]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put u .nextPC (sitePC base j)) = _
    rw [show u = put s .nextPC fall from rfl, put_replace]
  have path := retire_at i entry c.frame c.pc effect (read_put _ _ _)
  exact ⟨path, ⟨(c.frame.put .nextPC _ rfl).put .PC _ rfl, read_put _ _ _,
    (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans c.stack)⟩⟩

end Discv5.SetEndpoint.RISCV64
