import Proofs.Discv5DeriveKeysARM64Dependencies

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64
open Crypto.Poly1305.ARM64 (run_append)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {s t u v : State} {layout : LinkLayout} {h : Resources layout s} {k : Resources layout t}

private def reserve (s : State) := (s.writeReg64 .sp (s.sp - 752#64)).advancePC

private def allocate : Instr := .addSubImm .W64 .SUB .sp .sp 752 false

private theorem split_entry :
    entryCode = saveCode 96#64 ++ [allocate] ++ entryCode.drop 8 := rfl

private theorem allocate_effect (u : State) :
    runDecoded [allocate] u = reserve u := by
  simp [allocate, reserve, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg]
  change (u.writeReg64 .sp (AddWithCarry64 u.sp (~~~752#64) true).1).advancePC = _
  rw [addWithCarry64_sub]

private theorem adjust (u : State) (op : Instr) :
    instructionObservation op u =
      ⟨u.pc, (runDecoded [op] u).pc, u.sp, (runDecoded [op] u).sp, dataAccesses op u⟩ := rfl

private theorem initial (l : Resources layout s) :
    decodedEvents entryCode s =
      frameEnterEvents s.pc s.sp 96#64 ++
      [instructionObservation allocate (enteredState s 96#64)] ++
      decodedEvents (entryCode.drop 8) (reserve (enteredState s 96#64)) ∧
    (runDecoded (entryCode.drop 8) (reserve (enteredState s 96#64))).status = .Running := by
  have aligned : s.spAligned = true :=
    beq_iff_eq.mpr (Crypto.P256.ModPow.ARM64.mask_aligned _ l.geometry.aligned)
  have room : (s.sp - 96#64) &&& 15#64 = 0#64 := l.geometry.alignedFrame 96 (by decide) (by decide)
  have writes (i : Fin 12) :
      s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have slot := l.grants.writeFrame (752 + 8 * i.val) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc,
      show frameSP s + BitVec.ofNat 64 752 = s.sp - 96#64 by unfold frameSP; bv_omega] at slot
    exact slot
  have step := enter_code _ _ aligned room writes
  have live : (runDecoded entryCode s).status = .Running := l.opened.live.trans l.live
  rw [split_entry, run_append, run_append, step, allocate_effect] at live
  refine ⟨?_, live⟩
  rw [split_entry, decodedEvents_append, decodedEvents_append, save_code_events _ _ aligned room writes,
    run_append, step, allocate_effect]
  rfl

theorem Public.start (p : Public s t) (l : Resources layout s) (k : Resources layout t) :
    startEvents layout s = startEvents layout t := by
  have pc : (enteredState s 96#64).pc = (enteredState t 96#64).pc := congrArg (· + 28#64) p.pc
  have sp : (enteredState s 96#64).sp = (enteredState t 96#64).sp := congrArg (· - 96#64) p.stack
  have stack : (reserve (enteredState s 96#64)).sp = (reserve (enteredState t 96#64)).sp :=
    congrArg (· - 752#64) sp
  have init := post_save_check.agree (initial l).2 (initial k).2
    (congrArg (· + 4#64) pc) stack (by simp [RegistersAgree, State.readReg64, stack])
  have alloc : instructionObservation allocate (enteredState s 96#64) =
      instructionObservation allocate (enteredState t 96#64) := by
    rw [adjust, adjust (enteredState t 96#64), allocate_effect, allocate_effect, stack, pc, sp]
    simp only [allocate, reserve, dataAccesses, State.advancePC, State.writeReg64, pc]
  have jump := call_public .ecdh layout (s := opening s) (t := opening t)
    (by rw [l.opened.pc, k.opened.pc, p.pc]) (by rw [l.opened.stack, k.opened.stack, p.frame])
  rw [startEvents, startEvents, (initial l).1, (initial k).1, alloc, init, jump, p.stack, p.pc]

theorem Public.branch (p : Public s t) (l : Resumed s u) (k : Resumed t v)
    (status : ecdhStatus (inputs s) = ecdhStatus (inputs t)) :
    branchEvents u = branchEvents v := by
  have pc := l.pc.trans ((congrArg (· + 92#64) p.pc).trans k.pc.symm)
  have sp := l.stack.trans (p.frame.trans k.stack.symm)
  have live (x : State) (ok : x.status = .Running) : (runDecoded testCode x).status = .Running := by
    rw [test_effect]; exact ok
  have front := test_check.agree (live u l.live) (live v k.live) pc sp (by simp [RegistersAgree])
  have cond := l.accepted.trans ((iff_of_eq (congrArg (· = 0) status)).trans k.accepted.symm)
  rw [branchEvents, branchEvents, front, adjust, adjust (afterTest v), route_effect, route_effect]
  simp only [statusRoute, afterTest, State.setPC, State.writeReg64, statusBranch, dataAccesses, pc, sp, cond]

end Discv5.DeriveKeys.ARM64
