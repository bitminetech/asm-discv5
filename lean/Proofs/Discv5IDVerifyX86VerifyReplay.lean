import Proofs.Discv5IDVerifyX86Verify

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Discv5.Imported.Secp256k1Verify.X86_64 (Entry CurveConstants FieldConstants fullFamily NativeResult
  acceptedBound nativeInput scope stack output)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Imported.Secp256k1Verify (reference)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem verifier_replay_from_agreeing_memory {s : Cpu} {a : Authority} {outer : BorrowScope}
    (entry : Entry s a) (rights : ScopedAuthority (scope s) a)
    (curve : CurveConstants s) (field : FieldConstants s) (align : s.rip.toNat % 8 = 0)
    (enclosing : ∀ p, (scope s).protected p → outer.protected p)
    (exclusive : ∀ p, (scope s).exclusive p → outer.exclusive p)
    (env : Environment outer) (tick : Nat) (actualMemory : Mem)
    (agree : KeepsBorrowed outer s.mem.read actualMemory.read) :
    ∃ out events, LinkedSchedule (fullFamily s.rip) a env tick {s with mem := actualMemory} events out ∧
      NativeResult s out ∧
      events.length ≤ acceptedBound ∧ (∀ e ∈ events, e.1 ≠ returnPC s) ∧
      (∀ p, outer.protected p → ¬(stack s).Contains p → ¬(output s).Contains p →
        out.mem.read p = s.mem.read p) := by
  obtain ⟨serial, events, path, result, bound, first⟩ := entry.serial rights curve field align
  have ambient : ScopedAuthority outer a :=
    ⟨fun p h => enclosing p (rights.read p h), fun p h => exclusive p (rights.write p h),
      fun p h => enclosing p (rights.exec p h)⟩
  obtain ⟨m, actual, kept⟩ := path.scheduled env ambient
    (fun r i fit => enclosing _ (entry.code_within r i fit)) tick actualMemory agree
  have frame (p : Val) (held : outer.protected p) (offStack : ¬(stack s).Contains p)
      (offOutput : ¬(output s).Contains p) : m.read p = s.mem.read p := by
    apply (kept p held).trans
    exact path.keeps_unwritable p (fun wrote => (rights.write p wrote).elim offStack offOutput)
  have answer := result.result
  have value : match reference (nativeInput s) with
      | .invalidKey => ∀ p, (output s).Contains p → m.read p = s.mem.read p
      | .checked valid => m.readSize .q (s.regs.get .rcx) = if valid then 1#64 else 0#64 := by
    cases referenceResult : reference (nativeInput s) with
    | invalidKey =>
      rw [referenceResult] at answer
      exact fun p hit => (kept p (enclosing _ (.inr (.inr hit)))).trans (answer p hit)
    | checked valid =>
      rw [referenceResult] at answer
      have word := read_word_of_agreement serial.mem m (output s) entry.outputWrite.extent
        (fun p hit => kept p (enclosing _ (.inr (.inr hit)))) 0 (by change _ ≤ 8; decide)
      exact (by simpa only [output, BitVec.add_zero] using word : _ = _).trans answer
  exact ⟨{serial with mem := m}, events, actual,
    ⟨result.pc, result.sp, result.registers, result.live, result.platform, result.status,
      fun p held => frame p (enclosing p held), value⟩, bound, first, frame⟩

theorem verifier_replay_in_caller_scope {s : Cpu} {a : Authority} {outer : BorrowScope}
    (entry : Entry s a) (rights : ScopedAuthority (scope s) a)
    (curve : CurveConstants s) (field : FieldConstants s) (align : s.rip.toNat % 8 = 0)
    (enclosing : ∀ p, (scope s).protected p → outer.protected p)
    (exclusive : ∀ p, (scope s).exclusive p → outer.exclusive p)
    (env : Environment outer) (tick : Nat) :
    ∃ out events, LinkedSchedule (fullFamily s.rip) a env tick s events out ∧ NativeResult s out ∧
      events.length ≤ acceptedBound ∧ (∀ e ∈ events, e.1 ≠ returnPC s) ∧
      (∀ p, outer.protected p → ¬(stack s).Contains p → ¬(output s).Contains p →
        out.mem.read p = s.mem.read p) :=
  verifier_replay_from_agreeing_memory entry rights curve field align enclosing exclusive env tick s.mem
    (KeepsBorrowed.refl _ _)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem scheduled_verify_call {base : Val} {layout : LinkLayout} {s : Cpu}
    {caller callee : Authority} {outer : BorrowScope}
    (pc : s.rip = base + 0x94#64) (live : s.ms = none)
    (image : Crypto.X86_64.FieldReplay.loaded (chunks layout) base s)
    (code : Crypto.Poly1305.X86_64.CodeAuthority (chunks layout) base caller)
    (callerRights : ScopedAuthority outer caller)
    (codeHeld : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (spill : ∀ p, Crypto.X86_64.DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ caller.writable p)
    (target : canonical (base + BitVec.ofInt 64 (verifyOffset layout)) = true)
    (entry : Entry (verifierCall layout base s) callee)
    (rights : ScopedAuthority (scope (verifierCall layout base s)) callee)
    (curve : CurveConstants (verifierCall layout base s))
    (field : FieldConstants (verifierCall layout base s))
    (align : (verifierCall layout base s).rip.toNat % 8 = 0)
    (enclosing : ∀ p, (scope (verifierCall layout base s)).protected p → outer.protected p)
    (exclusive : ∀ p, (scope (verifierCall layout base s)).exclusive p → outer.exclusive p)
    (env : Environment outer) (tick : Nat) (actualMemory : Mem)
    (agree : KeepsBorrowed outer s.mem.read actualMemory.read) :
    let child := verifierCall layout base s
    ∃ entered out events,
      LinkedSchedule (family base layout) caller env tick {s with mem := actualMemory}
        [(s.rip, Edge.verify.branch layout, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] {child with mem := entered} ∧
      KeepsBorrowed outer child.mem.read entered.read ∧
      LinkedSchedule (fullFamily child.rip) callee env (tick + 1) {child with mem := entered} events out ∧
      NativeResult child out ∧ out.rip = base + 0x99#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      events.length ≤ acceptedBound ∧ (∀ e ∈ events, e.1 ≠ base + 0x99#64) ∧
      (∀ p, outer.protected p → ¬(stack child).Contains p → ¬(output child).Contains p →
        out.mem.read p = child.mem.read p) := by
  let child := verifierCall layout base s
  have call := Edge.verify.replay pc live image code spill target
  obtain ⟨entered, jumped, kept⟩ := call.scheduled env callerRights (fun _ i fit => codeHeld i fit)
    tick actualMemory agree
  obtain ⟨out, events, ran, result, bound, first, frame⟩ :=
    verifier_replay_from_agreeing_memory entry rights curve field align enclosing exclusive
      env (tick + 1) entered kept
  have link : returnPC child = base + 0x99#64 := Discv5.Bucket.X86_64.read_write_word _ _ _
  have restored : out.regs.get .rsp = s.regs.get .rsp := by
    rw [result.sp]
    change s.regs.get .rsp - 8#64 + 8#64 = _
    exact BitVec.sub_add_cancel _ _
  exact ⟨entered, out, events, jumped, kept, ran, result, result.pc.trans link, restored, bound,
    fun e member equal => first e member (equal.trans link.symm), frame⟩

end Discv5.IDVerify.X86_64
