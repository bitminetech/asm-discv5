import ImportedProofs.Secp256k1Sign.WhoJourneyTextARM64
import ImportedProofs.Secp256k1Sign.WhoJourneyRouteARM64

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

theorem Performed.order (run : Performed l K s i code z) :
    (z.visits l s i).map Prod.fst = path (route i) := by
  rw [run.route_eq.2]
  cases z with
  | idle w =>
    simp only [Journey.visits,Journey.taken,searchVisits]
    cases (find i).isSome <;> rfl
  | answer j w out =>
    change AnswerRun l K s i j code w out at run
    have found := (waiting_iff.mp run.start.wait).1
    rcases out with _ | ⟨pt,a,_ | ⟨keys,b,_ | ⟨sig,v⟩⟩⟩
    · simp only [Journey.visits,Journey.taken,keyVisits,searchVisits,found,Option.isSome,if_true]
      rfl
    · simp only [Journey.visits,Journey.taken,keyVisits,searchVisits,found,Option.isSome,if_true]
      rfl
    · simp only [Journey.visits,Journey.taken,keyVisits,searchVisits,found,Option.isSome,if_true]
      rfl
    simp only [Journey.visits,Journey.taken,keyVisits,searchVisits,found,Option.isSome,if_true,
      ReplyStates.visits,SequenceStates.visits,recordVisits]
    cases older i <;> rfl

structure Fetches (l : LinkLayout) (s : State) (i : Input) (z : Journey) : Prop where
  order : (z.visits l s i).map Prod.fst = path (route i)
  decoded : ∀ w ∈ z.visits l s i,
    w.2.pc = s.pc + BitVec.ofNat 64 (offset w.1) ∧
    ∀ pair ∈ located l w.1, let pc := s.pc + BitVec.ofNat 64 pair.1
      pc.toNat % 4 = 0 ∧ w.2.mem.canExec pc 4 = true ∧
        Arm64.decode (w.2.mem.read32 pc) = some pair.2

theorem Performed.fetches (run : Performed l K s i code z) (h : Resources l K s i code)
    (g : TextAccess l s i code) : Fetches l s i z := by
  refine ⟨run.order,?_⟩
  intro w hit
  obtain ⟨pc,installed⟩ := run.located h ⟨g.toTextLoans,g.toSendSeparate,g.loan⟩ (fun _ ok => .inl ok) w hit
  exact ⟨pc,fun pair mem => (installed.installed g.image).fetch w.1 mem⟩

end Discv5.OnWhoareyou.ARM64
