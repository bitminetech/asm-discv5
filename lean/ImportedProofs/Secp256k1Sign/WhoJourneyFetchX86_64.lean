import ImportedProofs.Secp256k1Sign.WhoJourneyTextX86_64
import ImportedProofs.Secp256k1Sign.WhoJourneyRouteX86_64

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

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

variable {owner : KeyOwner} {K : HandshakePlan} {code : Address → Prop} {z : Journey}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

theorem Performed.order (run : Performed l K owner s i code z) :
    (z.visits l s i).map Prod.fst = path (route i) := by
  rw [run.route_eq.2]
  cases z with
  | idle w =>
    simp only [Journey.visits,Journey.taken,searchVisits]
    cases (find i).isSome <;> rfl
  | answer j w out =>
    change AnswerRun l K owner s i j code w out at run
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

structure Fetches (l : LinkLayout) (exec : Address → Prop) (s : Cpu) (i : Input) (z : Journey) : Prop where
  order : (z.visits l s i).map Prod.fst = path (route i)
  decoded : ∀ w ∈ z.visits l s i,
    w.2.rip = s.rip + BitVec.ofNat 64 (offset w.1) ∧
    ∀ pair ∈ located l w.1, let pc := s.rip + BitVec.ofNat 64 pair.1
      (∀ k < pair.2.len, let a := pc + BitVec.ofNat 64 k
        canonical a = true ∧ exec a) ∧
      decodeChunk (readInstruction w.2.mem pc pair.2.len) = some pair.2

theorem Performed.fetches {exec} (run : Performed l K owner s i code z)
    (h : Resources l K owner s i code) (g : TextAccess l s i code)
    (loan : ∀ q, textByte s q → owner.scope.protected q ∧ ¬owner.key.writable q)
    (image : Installed l exec s.rip s) : Fetches l exec s i z := by
  refine ⟨run.order,?_⟩
  intro w hit
  obtain ⟨pc,retained⟩ := run.loaded h g loan (fun _ ok => .inl ok) w hit
  exact ⟨pc,fun pair mem => (retained.installed image).fetch w.1 mem⟩

end Discv5.OnWhoareyou.X86_64
