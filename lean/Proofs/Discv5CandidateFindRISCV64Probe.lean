import Proofs.Discv5CandidateFindRISCV64ProbeSetup

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement advance advanceData put_replace)
open Discv5.Reference.CandidateFind hiding slotAddress

local notation "candidateAddress" => Discv5.Reference.CandidateFind.slotAddress

theorem jump_no_link {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : Entry p initial base) (start : Cursor p initial base i s) (d : BitVec 21)
    (instruction : (siteAt i).scalar = .JAL (d, .Regidx 0))
    (edge : sitePC base i + d.signExtend 64 = sitePC base j) (observeZero : effectiveAddress s (siteAt i) = 0) :
    let t := advance s (sitePC base j)
    Replay base (link initial) s [callerEvent base i] t ∧ Cursor p initial base j t := by
  apply start.branch entry observeZero
  let ready := put s .nextPC (fallPC base i)
  have current := prepared_read (fallPC base i) (by decide : Register.PC ≠ .nextPC) start.pc
  have frame := start.frame.put .nextPC (fallPC base i) rfl
  have jump := permit_jump ready _ (site_even entry j) (entry.platform.profile ready frame.stable).1
  rw [instruction]
  change (execute_JAL d (.Regidx 0)).run ready = _
  simp only [execute_JAL, get_next_pc, run_bind, run_read ready .PC _ current, run_read ready .nextPC _ (read_put _ _ _)]
  have address : sitePC base i + sign_extend (m := 64) d = sitePC base j := edge
  rw [address, jump]
  change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put ready .nextPC (sitePC base j)) = _
  rw [put_replace]

def childTrace (_p : Placement) (initial : Machine) (base : Address) (i : Nat) : List Event :=
  (Discv5.Model.ByteEqual.RISCV64.callTrace (target base) (candidateAddress (lookup initial) i)
    (needle initial) 32).map Event.child

def probeTrace (p : Placement) (s : Machine) (base : Address) (i : Nat) : List Event :=
  probeSetupTrace base ++ [callerEvent base 26] ++ childTrace p s base i ++ [callerEvent base 27] ++
  if idMatches (request p s) (slotData p s) i then [callerEvent base 30, callerEvent base 31]
  else [callerEvent base 28, callerEvent base 29]

theorem probe {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (callee : CheckedCompare) (entry : Entry p initial base) (start : LoopState p initial base 19 i s)
    (listed : i < count p initial) :
    ∃ t, Replay base (link initial) s (probeTrace p initial base i) t ∧
      if idMatches (request p initial) (slotData p initial) i then
        Cursor p initial base 33 t ∧ t.regs.get? .x10 = some (candidateAddress (lookup initial) i)
      else LoopState p initial base 17 (i + 1) t := by
  have fit := Nat.lt_of_lt_of_le listed entry.countLimit
  obtain ⟨u, setup, args⟩ := prepare_probe entry start fit
  obtain ⟨v, received, cursor, value, table, query, index, address⟩ :=
    invoke_compare callee entry args.state.cursor i fit args.leftReg args.rightReg args.lengthReg
  let output := Discv5.Reference.byteEqual (slotData p initial i) (request p initial) 32
  have head : Replay base (link initial) s (probeSetupTrace base ++ ([callerEvent base 26] ++ childTrace p initial base i)) v :=
    setup.append received
  have twoValues : output = 0#64 ∨ output = 1#64 := by unfold output Discv5.Reference.byteEqual; split <;> simp
  let ready := put v .nextPC (fallPC base 27)
  have valid := cursor.frame.put .nextPC (fallPC base 27) rfl
  have register := prepared_read (fallPC base 27) (by decide : Register.x10 ≠ .nextPC) value
  have rd : (rX_bits (.Regidx 10#5)).run ready = .ok output ready := by
    resolve_reg ready [.x10, register]
    rfl
  have pcR := prepared_read (fallPC base 27) (by decide : Register.PC ≠ .nextPC) cursor.pc
  have taken : (execute_BTYPE 6 (.Regidx 0#5) (.Regidx 10#5) .BNE).run ready =
    .ok (.Retire_Success ()) (if output != 0#64 then put ready .nextPC (sitePC base 30) else ready) := by
    simp only [execute_BTYPE, run_bind, run_pure, rd, show (rX_bits (.Regidx 0#5)).run ready = .ok 0#64 ready from rfl]
    by_cases nonzero : (output != 0#64) = true
    · simp only [nonzero, if_true, run_bind, run_read ready .PC _ pcR]
      change (jump_to (sitePC base 27 + 6#64)).run ready = _
      rw [jump_eq base 27 30 6#64 (by decide)]
      exact permit_jump ready _ (site_even entry 30) (entry.platform.profile ready valid.stable).1
    · simp [nonzero, RETIRE_SUCCESS]
  by_cases matchFound : idMatches (request p initial) (slotData p initial) i = true
  · have nonzero : (output != 0#64) = true := by
      rcases twoValues with z | one
      · change (output == 1#64) = true at matchFound
        rw [z] at matchFound
        contradiction
      · rw [one]
        decide
    have e : (executeScalar (siteAt 27).scalar).run ready =
        .ok (.Retire_Success ()) (put v .nextPC (sitePC base 30)) := by
      change (execute_BTYPE 6 (.Regidx 0#5) (.Regidx 10#5) .BNE).run ready = _
      rw [taken, if_pos nonzero]
      exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)
    let w := advance v (sitePC base 30)
    have p27 : Replay base (link initial) v [callerEvent base 27] w ∧ Cursor p initial base 30 w :=
      cursor.branch entry rfl e
    let result := candidateAddress (lookup initial) i
    let a := advanceData w (sitePC base 31) .x10 result
    have p30 : Replay base (link initial) w [callerEvent base 30] a ∧ Cursor p initial base 31 a :=
      p27.2.written entry .x10 result rfl (by decide) (by decide) rfl 0 rfl (by
        let step := put w .nextPC (sitePC base 31)
        have known : step.regs.get? .x20 = some result := prepared_read _ (by decide)
          (advanced_read _ (by decide) (by decide) (address.trans args.addressReg))
        have read : (rX_bits (.Regidx 20#5)).run step = .ok result step := by resolve_reg step [.x20, known]
        change (execute_RTYPE (.Regidx 20#5) (.Regidx 0#5) (.Regidx 10#5) .ADD).run step = _
        simp only [execute_RTYPE, run_bind, run_pure, read,
          show (rX_bits (.Regidx 0#5)).run step = .ok 0#64 step from rfl, BitVec.zero_add]
        rfl)
    have p31 := jump_no_link (j := 33) entry p30.2 4#21 rfl (jump_eq base 31 33 4#64 (by decide)) rfl
    refine ⟨advance a (sitePC base 33), ?_, ?_⟩
    · simpa only [probeTrace, if_pos matchFound, List.append_assoc] using head.append (p27.1.append (p30.1.append p31.1))
    · rw [if_pos matchFound]
      exact ⟨p31.2, advanced_read _ (by decide) (by decide) (written_value _ _ (by decide))⟩
  · have zero : output = 0#64 := twoValues.resolve_right (fun one => matchFound (by change (output == 1#64) = true; simp [one]))
    have e : (executeScalar (siteAt 27).scalar).run ready =
        .ok (.Retire_Success ()) (put v .nextPC (sitePC base 28)) := by
      change (execute_BTYPE 6 (.Regidx 0#5) (.Regidx 10#5) .BNE).run ready = _
      rw [taken, zero]
      change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put v .nextPC (fallPC base 27)) = _
      rw [fall_eq base 27 28 rfl]
    let w := advance v (sitePC base 28)
    have p27 : Replay base (link initial) v [callerEvent base 27] w ∧ Cursor p initial base 28 w :=
      cursor.branch entry rfl e
    let a := advanceData w (sitePC base 29) .x19 (BitVec.ofNat 64 (i + 1))
    have p28 : Replay base (link initial) w [callerEvent base 28] a ∧ Cursor p initial base 29 a :=
      p27.2.written entry .x19 _ rfl (by decide) (by decide) rfl 0 rfl (by
        let step := put w .nextPC (sitePC base 29)
        have known : step.regs.get? .x19 = some (BitVec.ofNat 64 i) := prepared_read _ (by decide)
          (advanced_read _ (by decide) (by decide) (index.trans args.state.indexReg))
        have read : (rX_bits (.Regidx 19#5)).run step = .ok (BitVec.ofNat 64 i) step := by resolve_reg step [.x19, known]
        change (executeScalar (.ITYPE (1, .Regidx 19, .Regidx 19, .ADDI))).run step = _
        exact add_immediate 1 (.Regidx 19) (.Regidx 19) _ read (by
          change (wX_bits (.Regidx 19) (BitVec.ofNat 64 i + 1#64)).run step = _
          rw [← BitVec.ofNat_add]
          rfl))
    have p29 := jump_no_link (j := 17) entry p28.2 (-38#21) rfl (jump_eq base 29 17 (-38#64) (by decide)) rfl
    refine ⟨advance a (sitePC base 17), ?_, ?_⟩
    · simpa only [probeTrace, if_neg matchFound, List.append_assoc] using head.append (p27.1.append (p28.1.append p29.1))
    · rw [if_neg matchFound]
      refine ⟨p29.2, ?_, ?_, advanced_read _ (by decide) (by decide) (written_value _ _ (by decide))⟩
      · unfold a w advance advanceData
        simp (config := {decide := true}) only [read_put_other, table, args.state.tableReg]
      · unfold a w advance advanceData
        simp (config := {decide := true}) only [read_put_other, query, args.state.queryReg]

end Discv5.CandidateFind.RISCV64
