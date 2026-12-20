import ImportedProofs.Secp256k1Sign.RecordChangeChildrenX86_64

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

def accessScope (c : Copy.X86_64.Grants) : BorrowScope where
  shared q := canonical q = true ∧ c.readable q ∧ ¬ c.writable q
  exclusive q := canonical q = true ∧ c.readable q ∧ c.writable q

def Accessible (c : Copy.X86_64.Grants) (events : List AccessEvent) :=
  ∀ e ∈ events, (∀ q, e.reads q → canonical q = true ∧ c.readable q) ∧
    ∀ q, e.writes q → canonical q = true ∧ c.writable q

theorem Receipt.accessible {states} (r : Receipt s v states x req sk key buffer capacity used)
    (loan : FrameRights (accessScope c) (addresses s)) :
    Accessible c (localEvents x req sk states) := by
  intro e hit
  have ok := (r.protected loan).access e hit
  constructor
  · intro q read
    rcases ok.1 q read with shared | owned
    · exact ⟨shared.1,shared.2.1⟩
    · exact ⟨owned.1,owned.2.1⟩
  · intro q write
    have owned := ok.2.1 q write
    exact ⟨owned.1,owned.2.2⟩

end Discv5.RecordChange.X86_64
