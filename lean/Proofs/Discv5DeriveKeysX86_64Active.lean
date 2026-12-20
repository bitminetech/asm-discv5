import Proofs.Discv5DeriveKeysX86_64Reject

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (platformState)
open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (execute_live_before)

variable {s t u : Cpu} {layout : LinkLayout} {a : Authority}

structure Active (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = frameSP s
  challenge : t.regs.get .r12 = (buffers s).challenge
  ids : t.regs.get .r13 = (buffers s).ids
  destination : t.regs.get .r14 = (buffers s).keys
  spills : Saved s t.mem
  outside : ∀ a, ¬ (Discv5.DeriveKeys.X86_64.stack s).Contains a →
    (byteView t.mem).cells a = (byteView s.mem).cells a
  live : t.ms = none
  direction : t.flags.df = false

theorem Active.work_eq (h : Active s t) : Discv5.DeriveKeys.X86_64.work t = workspace s := by
  simp only [Discv5.DeriveKeys.X86_64.work, workspace, h.stack]

theorem Active.reads (h : Active s t) (ok : Layout s) :
    Reads (byteView t.mem) (buffers s) (inputs s) :=
  ((buffers s).reads (byteView s.mem)).keep ok.buffersValid (fun a away _ => h.outside a away)

theorem path_platform {ops : List Instr} {off : Nat} (checked : checkPath layout off ops = true)
    (done : (execute ops s).ms = none) : platformState (execute ops s) = platformState s := by
  induction ops generalizing off s with
  | nil => rfl
  | cons i tail ih =>
    have live := execute_live_before (i :: tail) s done
    simp only [checkPath, Bool.and_eq_true] at checked
    have form := Crypto.Kzg.FrFromBytes.X86_64.wrapper_form checked.1.1.2
    exact (ih (s := step i s) checked.2 done).trans
      ((family s.rip layout).platform (r := ()) (.parent form) s live)

theorem direction_eq (h : platformState t = platformState s) : t.flags.df = s.flags.df :=
  congrArg (fun p => p.2.2.2.2.2) h

theorem Admitted.accept (h : Admitted layout s a) {events}
    (run : AtReturn layout s t a events) (ok : ecdhStatus (inputs s) = 0) (df : s.flags.df = false) :
    Active s (statusRoute t) ∧
    (statusRoute t).rip = s.rip + BitVec.ofNat 64 Setup.salt.offset ∧
    (statusRoute t).mem = t.mem := by
  have e := h.resume run
  have yes := e.accepted.mpr ok
  have kept : platformState t = platformState (opening s) := run.run.keeps_platform
  have same : platformState (opening s) = platformState s :=
    path_platform (s := s) (entry_supported layout) h.opened.live
  rw [statusRoute, if_pos yes, e.toAfterECDH.branch h.branch, if_pos ok]
  exact ⟨⟨e.stack, e.challenge, e.ids, e.destination, e.spills, e.outside, e.live,
    (direction_eq (kept.trans same)).trans df⟩, rfl, rfl⟩

end Discv5.DeriveKeys.X86_64
