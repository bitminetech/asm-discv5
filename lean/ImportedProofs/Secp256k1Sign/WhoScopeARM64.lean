import ImportedProofs.Secp256k1Sign.WhoJourneyRouteARM64
import ImportedProofs.Secp256k1Sign.InitScopeARM64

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

def matchAddress (i : Input) := request i ((find i).getD 0)

structure FrameRights (scope : BorrowScope) (s : State) (i : Input) : Prop where
  text : covers scope.protected s.pc 584
  stack : covers scope.exclusive (s.sp - 96) 96
  state : covers scope.exclusive i.layout.state 245392
  work : covers scope.exclusive i.layout.scratch.base 11080
  record : covers scope.exclusive (matchAddress i) 152
  session : covers scope.exclusive (chosenSlot i).base 112

def inRange (s : State) (i : Input) (d : DataAccess) :=
  Covered (s.sp - 96) 96 d.address d.bytes ∨
  Covered i.layout.state 245392 d.address d.bytes ∨
  Covered i.layout.scratch.base 11080 d.address d.bytes ∨
  Covered (matchAddress i) 152 d.address d.bytes ∨
  Covered (chosenSlot i).base 112 d.address d.bytes

def contained (s : State) (i : Input) (tr : List InstructionObservation) :=
  ∀ e ∈ tr, Covered s.pc 584 e.pc 4 ∧ ∀ d ∈ e.accesses, inRange s i d

def bounded (s : State) (i : Input) (tr : List (List InstructionObservation)) :=
  ∀ block ∈ tr, contained s i block

theorem bounded_append {a b} :
    bounded s i (a ++ b) ↔ bounded s i a ∧ bounded s i b := by
  simp only [bounded,List.mem_append,or_imp,forall_and]

theorem FrameRights.byte {d : DataAccess} (h : FrameRights scope s i) (ok : inRange s i d)
    (k : Nat) (small : k < d.bytes) : scope.exclusive (d.address + BitVec.ofNat 64 k) := by
  rcases ok with a | a | a | a | a
  all_goals obtain ⟨b,fit,eq⟩ := a.byte k small
  all_goals rw [eq]
  · exact h.stack b fit
  · exact h.state b fit
  · exact h.work b fit
  · exact h.record b fit
  · exact h.session b fit

theorem FrameRights.protected {tr} (h : FrameRights scope s i) (ok : bounded s i tr) :
    Protected scope (tr.flatten.map observedAccessEvent) := by
  apply protect
  apply EventsSafe.allowed
  intro e hit
  obtain ⟨b,member,event⟩ := List.mem_flatten.mp hit
  obtain ⟨pc,data⟩ := ok b member e event
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ (⟨k,fit,rfl⟩ | ⟨d,mem,_,k,fit,rfl⟩)
    · obtain ⟨b,small,eq⟩ := pc.byte k fit
      exact eq.symm ▸ h.text b small
    · exact .inr (h.byte (data d mem) k fit)
  · rintro _ ⟨d,mem,_,k,fit,rfl⟩
    exact h.byte (data d mem) k fit

theorem match_eq (h : find i = some j) : matchAddress i = request i j := by
  rw [matchAddress,h]
  rfl

theorem waiting_address (h : waiting i = some j) : matchAddress i = request i j :=
  match_eq (waiting_iff.mp h).1

end Discv5.OnWhoareyou.ARM64
