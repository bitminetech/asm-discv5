import Proofs.Discv5IDVerifyX86VerifyReplay
import Proofs.Discv5IDVerifyX86VerifyInput

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64 (Environment DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1Verify.X86_64 (Entry CurveConstants FieldConstants fullFamily
  NativeResult scope stack output acceptedBound)
open Discv5.Bucket.X86_64 (writeN_outside)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem verifier_from_parent {base : Val} {layout : LinkLayout} {s : Cpu}
    {caller callee : Authority} {outer : BorrowScope}
    (pc : s.rip = base + 0x82#64) (live : s.ms = none)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base caller)
    (callerRights : ScopedAuthority outer caller)
    (imageHeld : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (data : DataGrants caller verifySetup s)
    (spill : ∀ p, DataByte ⟨true, (execute verifySetup s).regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ caller.writable p)
    (target : canonical (base + BitVec.ofInt 64 (verifyOffset layout)) = true)
    (entry : Entry (verifierCall layout base (execute verifySetup s)) callee)
    (rights : ScopedAuthority (scope (verifierCall layout base (execute verifySetup s))) callee)
    (curve : CurveConstants (verifierCall layout base (execute verifySetup s)))
    (field : FieldConstants (verifierCall layout base (execute verifySetup s)))
    (align : (verifierCall layout base (execute verifySetup s)).rip.toNat % 8 = 0)
    (held : ∀ p, (scope (verifierCall layout base (execute verifySetup s))).protected p → outer.protected p)
    (owned : ∀ p, (scope (verifierCall layout base (execute verifySetup s))).exclusive p → outer.exclusive p)
    (env : Environment outer) (tick : Nat) (actual : Mem)
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    let ready := execute verifySetup s
    let child := verifierCall layout base ready
    let prep := parentTrace verifySetup s
    let call := [(ready.rip, Edge.verify.branch layout, [⟨true, ready.regs.get .rsp - 8#64, 8⟩])]
    ∃ prepared entered : Mem, ∃ out events,
      LinkedSchedule (family base layout) caller env tick {s with mem := actual} prep {ready with mem := prepared} ∧
      LinkedSchedule (family base layout) caller env (tick + prep.length) {ready with mem := prepared} call
        {child with mem := entered} ∧
      KeepsBorrowed outer child.mem.read entered.read ∧
      LinkedSchedule (fullFamily child.rip) callee env (tick + prep.length + 1) {child with mem := entered} events out ∧
      NativeResult child out ∧ out.rip = base + 0x99#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      events.length ≤ acceptedBound ∧ (∀ e ∈ events, e.1 ≠ base + 0x99#64) ∧
      (∀ p, outer.protected p → ¬(stack child).Contains p → ¬(output child).Contains p →
        (∀ i < 8, p ≠ s.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) → out.mem.read p = s.mem.read p) := by
  let ready := execute verifySetup s
  let child := verifierCall layout base ready
  have prepared := verify_setup_effect s live
  have setup := path_replay (verify_setup_supported layout) pc image code data prepared.live
  have readyPC : ready.rip = base + 0x94#64 := by
    rw [show ready.rip = _ from prepared.pc, pc, BitVec.add_assoc]
    rfl
  have readyImage := setup.keeps_code ⟨code.code, code.separate⟩ image
  obtain ⟨mem, setupRun, kept⟩ :=
    setup.scheduled env callerRights (fun _ i fit => imageHeld i fit) tick actual agree
  obtain ⟨entered, out, events, call, enteredAgreement, ran, result, pc, sp, bound, first, frame⟩ :=
    scheduled_verify_call readyPC prepared.live readyImage code callerRights imageHeld spill target
      entry rights curve field align held owned env _ mem kept
  have stack := prepared.retained .rsp (by decide) (by decide) (by decide) (by decide)
  refine ⟨mem, entered, out, events, setupRun, call, enteredAgreement, ran, result, pc, sp.trans stack, bound, first, ?_⟩
  intro p observed offStack offOutput offSpill
  apply (frame p observed offStack offOutput).trans
  change (ready.mem.writeSize .q (ready.regs.get .rsp - 8#64) _).read p = _
  rw [prepared.memory, stack, Mem.writeSize, writeN_outside]
  exact offSpill

end Discv5.IDVerify.X86_64
