import Proofs.Discv5IDVerifyARM64Schedule

namespace Discv5.IDVerify.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells savedRegister)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open Discv5.Hash.ARM64 (ScheduledPath)
open Discv5.Imported

structure ScheduledResult (layout : LinkLayout) (s out : State) : Prop where
  continuation : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp
  live : out.status = .Running
  status : out.readReg64 .x0 = BitVec.ofNat 64 (Discv5.IDVerify.status (reference (inputs s)))
  word : out.mem.read64 (output s).base = published s
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : SystemFrame s out
  shared : ∀ p, (callScope layout s).shared p → ¬(output s).Contains p →
    out.mem.cells p = s.mem.cells p
  invalid : reference (inputs s) = .invalidKey →
    ∀ p, (output s).Contains p → out.mem.cells p = s.mem.cells p

private theorem stack_outside_shared {layout : LinkLayout} {s : State} (entry : CallerEntry layout s)
    (digest : DigestLinked layout s) (verifier : VerifyLinked layout s) (p : BitVec 64)
    (shared : (callScope layout s).shared p) : ¬(stack s).Contains p := by
  intro inside
  rcases shared with code | copy | hash | sha | keccak | verify | domain | key | challenge | header | destination
  · exact entry.codeSeparate p ⟨inside, code⟩
  · exact entry.copySeparate p ⟨inside, copy⟩
  · exact digest.wrapperSeparate p ⟨inside, hash⟩
  · exact digest.shaSeparate p ⟨inside, sha⟩
  · exact digest.keccakSeparate p ⟨inside, keccak⟩
  · exact verifier.separate p ⟨inside, verify⟩
  · exact entry.domainSeparate p ⟨inside, domain⟩
  · exact entry.keySeparate p ⟨inside, key⟩
  · exact entry.challengeSeparate p ⟨inside, challenge⟩
  · exact entry.headerSeparate p ⟨inside, header⟩
  · exact entry.destinationSeparate p ⟨inside, destination⟩

theorem CallerEntry.scheduledResult {layout : LinkLayout} {s : State} (entry : CallerEntry layout s)
    (digest : DigestLinked layout s) (verifier : VerifyLinked layout s)
    (continuation : ¬(callScope layout s).protected (s.readReg64 .lr))
    (env : BorrowEnvironment (callScope layout s) (fun _ => True)) (tick : Nat) :
    ∃ out events, ScheduledPath (program s.pc layout) env tick s events out ∧
      ScheduledResult layout s out ∧
      events.length ≤ 818 + 5 + hashInstructionBound + (5 + Secp256k1Verify.ARM64.instructionBound) + 10 ∧
      (∀ e ∈ events, e.pc ≠ s.readReg64 .lr) ∧
      ∀ e ∈ events, CallAccess (callScope layout s) (observedAccessEvent e) := by
  obtain ⟨serial, out, events, done, path, cpu, cells, length, grants⟩ :=
    entry.completeScheduled digest verifier env tick
  have read (r : Reg) : serial.readReg64 r = out.readReg64 r := congrArg (·.readReg64 r) cpu
  have vectors : serial.vregs = out.vregs := by
    have same := congrArg State.vregs cpu
    exact same
  have fpsr : serial.fpsr = out.fpsr := by
    have same := congrArg State.fpsr cpu
    exact same
  have thread : serial.tpidrEl0 = out.tpidrEl0 := by
    have same := congrArg State.tpidrEl0 cpu
    exact same
  have word : out.mem.read64 (output s).base = serial.mem.read64 (output s).base := by
    apply read64_eq_of_cells
    intro i
    exact (cells _ (.inr (.inr (caller_region_contains_offset _ entry.outputGrant.toReadable.valid i.val i.isLt)))).symm
  have platform : SystemFrame s out := by
    obtain ⟨gpr, vec, flags, tls⟩ := done.platform
    exact ⟨fun r keep => (read (.gpr r)).symm.trans (gpr r keep),
      vectors.symm.trans vec, fpsr.symm.trans flags, thread.symm.trans tls⟩
  refine ⟨out, events, path, ⟨(congrArg State.pc cpu).symm.trans done.continuation,
    (congrArg State.sp cpu).symm.trans done.stack, (congrArg State.status cpu).symm.trans done.live,
    (read .x0).symm.trans done.status, word.trans done.word,
    fun i => (read (savedRegister i.val)).symm.trans (done.saved i), platform, ?_, ?_⟩, length, ?_, grants⟩
  · intro p shared outside
    exact (cells p (.inl shared)).symm.trans (done.exterior p (stack_outside_shared entry digest verifier p shared) (.inr outside))
  · intro invalid p output
    exact (cells p (.inr (.inr output))).symm.trans
      (done.exterior p (fun hit => entry.outputSeparate p ⟨hit, output⟩) (.inl invalid))
  · intro e found hit
    exact continuation (hit ▸ (grants e found).1 _ (.inl ⟨0, by decide, by simp⟩))

end Discv5.IDVerify.ARM64
