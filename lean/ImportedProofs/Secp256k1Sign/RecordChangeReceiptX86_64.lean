import ImportedProofs.Secp256k1Sign.RecordChangeEffect
import ImportedProofs.Secp256k1Sign.RecordChangeReserveX86_64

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

structure Receipt (s v : Cpu) (pathStates : Journey Cpu)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (buffer : Address) (capacity used : Nat) : Prop where
  exit : SafeExit s v
  effect : Effect x req sk key (byteView s.mem) (byteView (returnedState v).mem) (rootPtr s) buffer capacity used
  valid : pathStates.Valid (Positioned (addresses s)) req.endpoint (route x req sk)

variable {pathStates : Journey Cpu}

theorem RolledBack.receipt (h : RolledBack s t v stack x req sk key used)
    (valid : pathStates.Valid (Positioned (addresses s)) req.endpoint (route x req sk))
    (original : StateInput (byteView s.mem) (rootPtr s) x sk)
    (val : key.val = ofBytesBE sk.toList) (room : 328 ≤ capacity - 24 - used)
    (first : Retained live s.mem.read t.mem.read)
    (span : covers live buffer capacity) (saved : covers stack buffer capacity) :
    Receipt s v pathStates x req sk key buffer capacity used := by
  refine ⟨h.exit,Effect.rejected original val room h.post ?_,valid⟩
  exact fun j hj => (h.kept _ (saved j hj)).trans (first _ (span j hj))

theorem Delivered.receipt (h : Delivered s t v stack x req a.key key buffer used)
    (build : AtBuild s t w x req a live keep)
    (valid : pathStates.Valid (Positioned (addresses s)) req.endpoint (route x req a.key))
    (original : StateInput (byteView s.mem) (rootPtr s) x a.key)
    (val : key.val = ofBytesBE a.key.toList) (room : 328 ≤ capacity - 24 - used)
    (first : Retained live s.mem.read t.mem.read)
    (span : covers live buffer capacity)
    (saved : ∀ j < 24 + used, j < 16 ∨ 24 ≤ j → stack (buffer + BitVec.ofNat 64 j)) :
    Receipt s (skipRestore v) pathStates x req a.key key buffer capacity used := by
  obtain ⟨bs,_,written,post⟩ := h.post
  have accepted := build.reach.data
  rw [build.site.state] at accepted
  refine ⟨h.exit,Effect.committed original val room build.prepared.ordered build.prepared.valid
    ⟨_,accepted⟩ post ?_ written,valid⟩
  exact fun j hj ok => (h.kept _ (saved j hj ok)).trans (first _ (span j (by omega)))

theorem Receipt.public {other alt right}
    (first : Receipt s v pathStates x req sk key buffer capacity used)
    (second : Receipt u z right x req other alt buffer capacity used)
    (eq : SameCall s u) (back : (addresses s).back = (addresses u).back)
    (one : key.val = ofBytesBE sk.toList) (two : alt.val = ofBytesBE other.toList)
    (release : Release x req sk other) :
    observations pathStates.atBlock (path req.endpoint (route x req sk)) =
      observations right.atBlock (path req.endpoint (route x req other)) ∧
    RecordChange.reference x key req.writes used = RecordChange.reference x alt req.writes used ∧
    ∀ bytes, wire x req.writes sk = some bytes →
      (∀ j < 8, window (returnedState v).mem.read (buffer + 16) j =
        window (returnedState z).mem.read (buffer + 16) j) ∧
      ∀ j < EmitRecord.length bytes.size,
        window (returnedState v).mem.read (buffer + BitVec.ofNat 64 (24 + used)) j =
          window (returnedState z).mem.read (buffer + BitVec.ofNat 64 (24 + used)) j := by
  have effect := second.effect
  rw [← eq.root] at effect
  exact ⟨journey_public eq back release first.valid second.valid,first.effect.agree effect one two release⟩

end Discv5.RecordChange.X86_64
