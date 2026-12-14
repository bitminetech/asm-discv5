import Proofs.Discv5IDVerifyX86Trace
import Proofs.Discv5IDVerifyX86VerifierDeterministic
import ImportedProofs.Secp256k1Verify.X86_64.PublicAccepted

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Imported.Secp256k1Verify.X86_64 (SamePublic NativeResult fullFamily acceptedBound)

private theorem VerifyStage.replay_report {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {caller callee : Authority} {tick : Nat}
    {initial hashed final serial : Cpu} {events : List Event}
    (stage : VerifyStage env base layout caller callee tick initial hashed final)
    (path : let child := verifierCall layout base (execute verifySetup hashed)
      LinkedReplay (fullFamily child.rip) callee child events serial)
    (stop : serial.rip = returnPC (verifierCall layout base (execute verifySetup hashed))) :
    ∃ returned, NativeResult (verifierCall layout base (execute verifySetup hashed)) returned ∧
      VerifyObserves env base layout caller callee tick hashed final
      (linkedTrace (verifierSetupTrace layout hashed ++ events ++ returnTrace returned)) := by
  let ready := execute verifySetup hashed
  let child := verifierCall layout base ready
  let prep := parentTrace verifySetup hashed
  obtain ⟨entry, rights, _, _, _, held, owned⟩ := stage.context
  obtain ⟨prepared, entered, returned, oldEvents, setup, call, agree, body, result, bound,
    before, tail, allowed⟩ := stage.run
  have ambient : ScopedAuthority outer callee :=
    ⟨fun p h => held p (rights.read p h), fun p h => owned p (rights.write p h),
      fun p h => held p (rights.exec p h)⟩
  obtain ⟨m, actual, _⟩ := path.scheduled env ambient
    (fun r i fit => held _ (entry.code_within r i fit)) (tick + prep.length + 1) entered agree
  have link : returnPC child = base + 0x99#64 := Discv5.Bucket.X86_64.read_write_word _ _ _
  obtain ⟨len, endpoint⟩ := verifier_first_return_deterministic entry rights held
    (verifier_code_from_agreement entry held agree) body actual result.pc stop
    (fun e member atReturn => before e member (atReturn.trans link)) (entry.before_return path)
  rw [← endpoint] at actual
  rw [len] at tail
  refine ⟨returned, result, entered, prepared, returned, events, setup, call, actual, tail, rfl, ?_, ?_⟩
  · simp only [linkedTrace, verifierSetupTrace, List.length_map, List.length_append, List.length_singleton]
    omega
  · intro e member
    obtain ⟨raw, rawMem, rfl⟩ := List.mem_map.mp member
    change raw ∈ prep ++ [(ready.rip, Edge.verify.branch layout,
      [⟨true, ready.regs.get .rsp - 8#64, 8⟩])] ++ events ++ returnTrace returned at rawMem
    have inBody := linked_schedule_access actual ambient
    simp only [List.mem_append] at rawMem
    rcases rawMem with ((inPrep | inCall) | inEvents) | inTail
    · exact allowed _ (by simp only [List.mem_append]; exact Or.inl (.inl (.inl inPrep)))
    · exact allowed _ (by simp only [List.mem_append]; exact Or.inl (.inl (.inr inCall)))
    · exact inBody _ inEvents
    · exact allowed _ (by simp only [List.mem_append]; exact Or.inr inTail)

theorem VerifyStage.paired {oa ob : BorrowScope} {ea : Environment oa} {eb : Environment ob}
    {base : Val} {layout : LinkLayout} {ca va cb vb : Authority} {ta tb : Nat}
    {a hashedA finalA b hashedB finalB : Cpu}
    (left : VerifyStage ea base layout ca va ta a hashedA finalA)
    (right : VerifyStage eb base layout cb vb tb b hashedB finalB)
    (same : SamePublic (verifierCall layout base (execute verifySetup hashedA))
      (verifierCall layout base (execute verifySetup hashedB))) :
    ∃ events returnedA returnedB,
      NativeResult (verifierCall layout base (execute verifySetup hashedA)) returnedA ∧
      NativeResult (verifierCall layout base (execute verifySetup hashedB)) returnedB ∧
      VerifyObserves ea base layout ca va ta hashedA finalA
        (linkedTrace (verifierSetupTrace layout hashedA ++ events ++ returnTrace returnedA)) ∧
      VerifyObserves eb base layout cb vb tb hashedB finalB
        (linkedTrace (verifierSetupTrace layout hashedB ++ events ++ returnTrace returnedB)) := by
  obtain ⟨ha, ra, curveA, fieldA, alignA, _, _⟩ := left.context
  obtain ⟨hb, rb, curveB, fieldB, alignB, _, _⟩ := right.context
  obtain ⟨events, _, _, p, q, pa, qa⟩ := same.serial ha hb ra rb curveA curveB fieldA fieldB alignA alignB
  obtain ⟨returnedA, resultA, a⟩ := left.replay_report p pa
  obtain ⟨returnedB, resultB, b⟩ := right.replay_report q qa
  exact ⟨events, returnedA, returnedB, resultA, resultB, a, b⟩

end Discv5.IDVerify.X86_64
