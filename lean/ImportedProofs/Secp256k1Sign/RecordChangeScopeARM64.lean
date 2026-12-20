import ImportedProofs.Secp256k1Sign.RecordChangeCoverageARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}

open Crypto.HMACSHA256.ARM64 (writeWords_perm)

variable {t w : State} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry}



variable {u z v : State} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EmitRecord.ARM64 (LocalWrite actionBytes usedWord stateAddress)

variable {actual : Nat} {key : Fn} {stack : Address → Prop}

open Discv5.Copy.ARM64 (Observation)
open Discv5.EmitRecord.ARM64 (Transcript)

variable {alt : Fn}

open Crypto.Baseline (BorrowScope)

variable {other : Vector UInt8 32}


open Crypto.Baseline (EnvironmentAccess DataRace borrow_accesses_race_free)


structure FrameRights (scope : BorrowScope) (a : Addresses) : Prop where
  text : covers scope.protected a.pc bytes.length
  stack : covers scope.exclusive (a.sp - 96) 96
  sequence : covers scope.exclusive (a.state + 104) 8
  context : covers scope.protected a.scratch 16
  event : covers scope.protected a.event 48

variable {scope : BorrowScope} {a0 : Addresses}

theorem FrameRights.byte {d : DataAccess} (h : FrameRights scope a0) (ok : inRange a0 d)
    (j : Nat) (small : j < d.bytes) :
    scope.protected (d.address + BitVec.ofNat 64 j) ∧
    (d.write = true → scope.exclusive (d.address + BitVec.ofNat 64 j)) := by
  rcases ok with frame | seq | ⟨read,ctx | event⟩
  · obtain ⟨k,fit,eq⟩ := frame.byte j small
    rw [eq]
    exact ⟨.inr (h.stack k fit),fun _ => h.stack k fit⟩
  · obtain ⟨k,fit,eq⟩ := seq.byte j small
    rw [eq]
    exact ⟨.inr (h.sequence k fit),fun _ => h.sequence k fit⟩
  · obtain ⟨k,fit,eq⟩ := ctx.byte j small
    rw [eq]
    exact ⟨h.context k fit,fun write => by simp [read] at write⟩
  · obtain ⟨k,fit,eq⟩ := event.byte j small
    rw [eq]
    exact ⟨h.event k fit,fun write => by simp [read] at write⟩

theorem FrameRights.allowed {trace : List InstructionObservation} (h : FrameRights scope a0)
    (inside : contained a0 trace) : Allowed scope (trace.map observedAccessEvent) := by
  apply EventsSafe.allowed
  intro e hit
  obtain ⟨pc,data⟩ := inside e hit
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ (⟨j,fit,rfl⟩ | ⟨d,mem,_,j,fit,rfl⟩)
    · obtain ⟨k,small,eq⟩ := pc.byte j fit
      exact eq.symm ▸ h.text k small
    · exact (h.byte (data d mem) j fit).1
  · rintro _ ⟨d,mem,write,j,fit,rfl⟩
    exact (h.byte (data d mem) j fit).2 write

def localEvents (x : Input) (req : Request) (sk : Vector UInt8 32) (states : Journey State) :=
  (path req.endpoint (route x req sk)).flatMap fun b =>
    (observedBlock (states.atBlock b) b).map observedAccessEvent

structure Protected (scope : BorrowScope) (events : List AccessEvent) : Prop where
  access : Allowed scope events
  races : ∀ e ∈ events, ∀ peer, EnvironmentAccess scope peer → ¬DataRace e peer
  effects : ∀ e ∈ events, (∀ q, ¬e.releases q) ∧ (∀ q, ¬e.changesProtection q)

theorem protect {events} (h : Allowed scope events) : Protected scope events :=
  ⟨h,fun e hit _ ok => borrow_accesses_race_free _ _ _ (h e hit) ok,fun e hit => (h e hit).2.2⟩

theorem Receipt.protected {states} (r : Receipt s v states x req sk key buffer capacity used)
    (loan : FrameRights scope (addresses s)) :
    Protected scope (localEvents x req sk states) := by
  apply protect
  intro e hit
  obtain ⟨b,mem,event⟩ := List.mem_flatMap.mp hit
  exact loan.allowed (all_positions r.valid b mem).covered e event

end Discv5.RecordChange.ARM64
