import ImportedProofs.Secp256k1Sign.WhoDeliveryTextARM64
import ImportedProofs.Secp256k1Sign.WhoKeyTextARM64
import ImportedProofs.Secp256k1Sign.WhoKdfTextARM64
import ImportedProofs.Secp256k1Sign.WhoAuthTextARM64
import ImportedProofs.Secp256k1Sign.WhoJourneyScopeARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

variable {K : HandshakePlan} {code : Address → Prop} {z : Journey}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

def Journey.visits (z : Journey) (l : LinkLayout) (s : State) (i : Input) : Visits :=
  match z with
  | .idle w => searchVisits l s i w.found ++ [(.exit,dispatch l i w.found)]
  | .answer _ w out =>
    keyVisits l s i w.found w.drawn w.out ++
    match out with
    | none => [(.exit,testedKey l w.out)]
    | some (_,a,result) =>
      a.visits l (testedKey l w.out) ++
      match result with
      | none => [(.exit,derivedState l a.out)]
      | some (_,b,response) =>
        b.visits l (derivedState l a.out) ++
        match response with
        | none => [(.exit,signedState l b.out)]
        | some (_,v) => v.visits l i (signedState l b.out)

theorem Performed.located (run : Performed l K s i code z) (h : Resources l K s i code)
    (g : TextAccess l s i code) : Located l s (z.visits l s i) := by
  cases z with
  | idle w =>
    have x := run.1
    obtain ⟨start,done⟩ := x.before.loaded h.opening g.toTextLoans
    exact (start.located g.image).append
      (Located.single (b := .exit) x.position (done.installed g.image))
  | answer j w out =>
    change AnswerRun l K s i j code w out at run
    have access := h.active j run.start.wait
    have key := run.outcome
    rw [Journey.visits.eq_def]
    dsimp only
    obtain ⟨start,ready⟩ := run.checked.loaded run.start g.toTextLoans
    apply (start.located g.image).append
    rcases out with _ | ⟨pt,a,result⟩
    · exact Located.single (b := .exit) key.position (ready.installed g.image)
    have granted := access.next (w := w) run.checked key.kdf.copies.accepted
    have derived := key.rest.outcome
    obtain ⟨kdf,prepared⟩ := key.kdf.loaded g.toTextLoans ready
    apply (kdf.located g.image).append
    rcases result with _ | ⟨keys,b,response⟩
    · exact Located.single (b := .exit) derived.position (prepared.installed g.image)
    have auth := (granted.next key.kdf).sign derived.signed.derived
    have signed := derived.rest.outcome
    obtain ⟨sign,reply⟩ := derived.signed.loaded g.toTextLoans prepared
    apply (sign.located g.image).append
    rcases response with _ | ⟨sig,v⟩
    · exact Located.single (b := .exit) signed.position (reply.installed g.image)
    exact signed.located ((auth.next derived.signed).send signed.input.signed) g reply

end Discv5.OnWhoareyou.ARM64
