import ImportedProofs.Secp256k1Sign.WhoDeliveryTextX86_64
import ImportedProofs.Secp256k1Sign.WhoJourneyScopeX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view Protected protect)
open Discv5.RecordBuild.X86_64 (parent_append Covered covered_add covered_self reported EventsSafe)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Crypto.Baseline (BorrowScope)

variable {W : Address → Prop}

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

variable {owner : KeyOwner} {K : HandshakePlan} {code : Address → Prop} {z : Journey}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

def Journey.visits (z : Journey) (l : LinkLayout) (s : Cpu) (i : Input) : Visits :=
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

theorem Performed.loaded (run : Performed l K owner s i code z) (h : Resources l K owner s i code)
    (g : CallerAccess W l s i code)
    (loan : ∀ q, W q → owner.scope.protected q ∧ ¬owner.key.writable q)
    (signing : ∀ q, W q → textByte s q ∨ K.auth.caller q) : Loaded W s (z.visits l s i) := by
  cases z with
  | idle w =>
    have x := run.1
    obtain ⟨start,done⟩ := x.before.loaded h.opening g.toTextLoans
    exact start.append
      (Loaded.single (b := .exit) x.position done)
  | answer j w out =>
    change AnswerRun l K owner s i j code w out at run
    have access := h.active j run.start.wait
    have key := run.outcome
    rw [Journey.visits.eq_def]
    dsimp only
    obtain ⟨start,ready⟩ := run.checked.loaded run.start g.toTextLoans loan
    apply start.append
    rcases out with _ | ⟨pt,a,result⟩
    · exact Loaded.single (b := .exit) key.position ready
    have granted := access.next (w := w) run.checked key.kdf.copies.accepted
    have derived := key.rest.outcome
    obtain ⟨kdf,prepared⟩ := key.kdf.loaded g.toTextLoans ready g.exit
    apply kdf.append
    rcases result with _ | ⟨keys,b,response⟩
    · exact Loaded.single (b := .exit) derived.position prepared
    have auth := (granted.next key.kdf).sign derived.signed.derived
    have signed := derived.rest.outcome
    obtain ⟨sign,reply⟩ := derived.signed.loaded g.toTextLoans prepared signing
    apply sign.append
    rcases response with _ | ⟨sig,v⟩
    · exact Loaded.single (b := .exit) signed.position reply
    exact signed.loaded ((auth.next derived.signed).send signed.input.signed) g reply

end Discv5.OnWhoareyou.X86_64
