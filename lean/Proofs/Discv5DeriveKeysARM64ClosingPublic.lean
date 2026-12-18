import Proofs.Discv5DeriveKeysARM64OuterPublic

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64
open Crypto.Poly1305.ARM64 (run_append)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {s t u v : State} {layout : LinkLayout} {h : Resources layout s} {k : Resources layout t}

private theorem leaving (r : ReadyToLeave s u) (a : ExitAccess u) :
    decodedEvents leave u =
      [⟨u.pc, u.pc + 4#64, u.sp, u.sp + 752#64, []⟩] ++
      frameReturnEvents (u.pc + 4#64) (u.sp + 752#64) 96 (s.readReg64 .lr) := by
  have link : (popped u).mem.read64 ((popped u).sp + 8#64) = s.readReg64 .lr := by
    change u.mem.read64 (u.sp + 752#64 + 8#64) = _
    rw [r.stack, show frameSP s + 752#64 = s.sp - 96#64 by unfold frameSP; bv_omega]
    exact r.spills ⟨1, by decide⟩
  have tail := restore_code_events (popped u) 96 (beq_iff_eq.mpr a.aligned) a.readable
  rw [link] at tail
  rw [leave, decodedEvents_append, pop_effect, tail]
  have step : execInstWithSvc noSyscalls (address .sp .sp 752) u = popped u := pop_effect u
  simp only [decodedEvents, instructionObservation, step]
  rfl

theorem Public.leave (p : Public s t) (a : ReadyToLeave s u) (b : ReadyToLeave t v)
    (x : ExitAccess u) (y : ExitAccess v) :
    decodedEvents Discv5.DeriveKeys.ARM64.leave u =
      decodedEvents Discv5.DeriveKeys.ARM64.leave v := by
  rw [leaving a x, leaving b y, a.pc, b.pc, a.stack, b.stack, p.pc, p.link, p.frame]

theorem Success.exitAccess (y : Success h u) : ExitAccess (successTail y.final) :=
  h.grants.exit h.geometry y.leaving.stack (y.active.progress.trans y.published.forward)

theorem Success.lastPC (y : Success h u) : y.final.pc = s.pc + 312#64 :=
  y.expandRun.result.pc.trans (y.expandReady.dispatch h.geometry layout).link

theorem Success.ending_public (left : Success h u) (right : Success k v)
    (p : Public s t) : ending left.final = ending right.final := by
  have eq := publish_check.agree (s := left.final) (t := right.final)
    left.leaving.live right.leaving.live
    (by rw [left.lastPC, right.lastPC, p.pc])
    (by rw [left.active.stack, right.active.stack, p.frame])
    (by
      intro r hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · change left.final.sp = right.final.sp
        rw [left.active.stack, right.active.stack, p.frame]
      · rw [left.active.destination, right.active.destination, p.pointers])
  rw [ending, ending, eq, p.leave left.leaving right.leaving left.exitAccess right.exitAccess]

theorem Public.setup (p : Public s t) (layout : LinkLayout) (b : Setup)
    (left : Staged b s u (b.prepare u)) (right : Staged b t v (b.prepare v)) :
    b.observations layout u = b.observations layout v := by
  have pc : u.pc + BitVec.ofNat 64 b.length = v.pc + BitVec.ofNat 64 b.length := by
    rw [← left.prepared.pc, ← right.prepared.pc, left.pc, right.pc, p.pc]
  have sp : u.sp = v.sp := by
    rw [← left.prepared.stack, ← right.prepared.stack, left.active.stack, right.active.stack, p.frame]
  exact setup_public layout b left right p.pc p.frame (by bv_omega) sp

end Discv5.DeriveKeys.ARM64
