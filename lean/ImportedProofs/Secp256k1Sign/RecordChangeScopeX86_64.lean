import ImportedProofs.Secp256k1Sign.RecordChangeCoverageX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}

open Crypto.Poly1305.X86_64 (move move_effect)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

variable {t w : Cpu} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {g : EntrySet.X86_64.Grants}



variable {u z v : Cpu} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EmitRecord.X86_64 (LocalWrite actionBytes usedWord stateAddress)

variable {actual : Nat} {key : Fn} {stack : Address → Prop} {g : EmitRecord.X86_64.Grants}

open Discv5.Copy.X86_64 (Observation)
open Discv5.EmitRecord.X86_64 (Transcript)

variable {alt : Fn}

open Crypto.Baseline (BorrowScope)
variable {c : Copy.X86_64.Grants}

variable {other : Vector UInt8 32} {k : Copy.X86_64.Grants}


open Crypto.Baseline (EnvironmentAccess DataRace borrow_accesses_race_free)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)

structure FrameRights (scope : BorrowScope) (a : Addresses) : Prop where
  text : covers scope.protected a.pc bytes.length
  stack : covers scope.exclusive (a.sp - 64) 64
  sequence : covers scope.exclusive (a.state + 104) 8
  link : covers scope.protected a.sp 8
  context : covers scope.protected a.scratch 16
  event : covers scope.protected a.event 48

variable {scope : BorrowScope} {a0 : Addresses}

theorem FrameRights.byte {d : DataAccess} (h : FrameRights scope a0) (ok : inRange a0 d)
    (j : Nat) (small : j < d.bytes) :
    scope.protected (d.address + BitVec.ofNat 64 j) ∧
    (d.write = true → scope.exclusive (d.address + BitVec.ofNat 64 j)) := by
  rcases ok with frame | seq | ⟨read,link | ctx | event⟩
  · obtain ⟨k,fit,eq⟩ := frame.byte j small
    rw [eq]
    exact ⟨.inr (h.stack k fit),fun _ => h.stack k fit⟩
  · obtain ⟨k,fit,eq⟩ := seq.byte j small
    rw [eq]
    exact ⟨.inr (h.sequence k fit),fun _ => h.sequence k fit⟩
  · obtain ⟨k,fit,eq⟩ := link.byte j small
    rw [eq]
    exact ⟨h.link k fit,fun write => by simp [read] at write⟩
  · obtain ⟨k,fit,eq⟩ := ctx.byte j small
    rw [eq]
    exact ⟨h.context k fit,fun write => by simp [read] at write⟩
  · obtain ⟨k,fit,eq⟩ := event.byte j small
    rw [eq]
    exact ⟨h.event k fit,fun write => by simp [read] at write⟩

theorem FrameRights.allowed {trace : List Event} (h : FrameRights scope a0)
    (inside : contained a0 trace) : Allowed scope (trace.map reported) := by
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

def localEvents (x : Input) (req : Request) (sk : Vector UInt8 32) (states : Journey Cpu) :=
  (path req.endpoint (route x req sk)).flatMap fun b =>
    (observedBlock (states.atBlock b) b).map reported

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

end Discv5.RecordChange.X86_64
