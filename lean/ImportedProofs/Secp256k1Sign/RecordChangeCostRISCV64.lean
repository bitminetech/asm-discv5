import ImportedProofs.Secp256k1Sign.RecordChangeEntryPairRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeEndpointPairRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}

variable {t w : CPU} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {b : Bucket.RISCV64.Placement} {m n k out : RegisterMachine}

variable {u z v : CPU} {more also : Address → Prop}
    {a child : NestedBuild l layout p (Change.next x req.writes)}

open Crypto.Baseline (BorrowScope)
variable {r : Runtime layout p.ordinary} {scope : BorrowScope}

open Discv5.Copy.RISCV64 (virtualMemory LinuxBoundary codeRegion)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
variable {buffer : Address} {actual : Nat} {key alt : Fn} {stack : Address → Prop}

variable {snapshot : List Copy.RISCV64.Access} {tick : Nat} {ep : Bool}
    {caller call : RegisterMachine} {event : EntrySet.Entry}

def editLength : UpdateTrace → Nat
  | .inl tr => tr.length
  | .inr tr => tr.length

def lastLength : TailTrace → Nat
  | .inl tr => tr.length
  | .inr tr => tr.length

def charged (x : Input) (req : Request) (sk : Vector UInt8 32) (calls : ChildTrace) (signing : Nat) :=
  localSteps req.endpoint (route x req sk) +
    calls.snapshot.length + editLength calls.setter + signing + lastLength calls.last

theorem Updated.bound {tr}
    (h : Updated r b n out t v x sk snapshot req tr) :
    editLength tr ≤ 29089 := by
  cases h with
  | entry _ _ _ limit _ => exact limit.trans (by decide)
  | endpoint _ _ _ _ limit _ => exact limit

theorem CopyExit.bound {events}
    (h : CopyExit r tick k s out v events) : events.length = 10810 := by
  obtain ⟨_,_,run,_,_⟩ := h
  exact run.1.2.1

theorem Settled.bound {states tail}
    (h : Settled r b t w s k tick x req sk key buffer actual capacity used out v states tail) :
    lastLength tail ≤ 10810 := by
  cases tail with
  | inl events =>
    obtain ⟨_,_,_,_,run,_⟩ := h
    exact run.bound.le
  | inr events =>
    obtain ⟨_,_,_,_,_,_,_,run,_⟩ := h
    exact run.2.1.trans (by decide)

def SignCharge (l : LinkLayout) (d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (tick : Nat) (trace : Option (List Access)) (steps : Nat) :=
  match trace with
  | none => steps = 0
  | some tr =>
    ∃ (a : NestedBuild l layout p (Change.next x req.writes)) (sc : a.scope = d.scope),
      ∃ w y last j mid,
      a.key = sk ∧ SignedRun r.initial w x req a capacity used (d.environment a sc) tick y last tr ∧
      ReturnPath layout p l a.cpu a.entered (Change.next x req.writes) a.key
        (d.environment a sc).peers j y mid last ∧ steps = j + (exitBlock l).length - tick

theorem SignedCompletion.bound {states tr tail}
    {d : Ticket l r b m x req sk key live keep buffer actual capacity used}
    (h : SignedCompletion d n k tick t w snapshot out v states tr tail) :
    ∃ cost, SignCharge l d (builderTick req.endpoint tick) (some tr) cost ∧
      cost ≤ budget l (Change.next x req.writes) ∧ lastLength tail ≤ 10810 := by
  obtain ⟨_,_,a,sc,y,last,secret,_,_,_,run,finish⟩ := h
  obtain ⟨j,mid,path,lim⟩ := run.bound
  exact ⟨_,⟨a,sc,w,y,last,j,mid,secret,run,path,rfl⟩,Nat.sub_le_iff_le_add'.mpr lim,finish.bound⟩

theorem Transaction.bound {states calls}
    {d : Ticket l r b m x req sk key live keep buffer actual capacity used}
    (h : Transaction d out v states calls) :
    ∃ cost, SignCharge l d (builderTick req.endpoint (editedTick calls.snapshot calls.setter))
      calls.signing cost ∧ charged x req sk calls cost ≤ 50771 + budget l (Change.next x req.writes) := by
  obtain ⟨_,_,_,_,_,_,saved,_,_,start,_,rest⟩ := h
  have edit := start.bound
  have save := saved.1.2.1
  have last : ∃ cost, SignCharge l d (builderTick req.endpoint (editedTick calls.snapshot calls.setter))
      calls.signing cost ∧ cost ≤ budget l (Change.next x req.writes) ∧ lastLength calls.last ≤ 10810 := by
    cases path : calls.signing with
    | none =>
      rw [path] at rest
      obtain ⟨events,eq,_,_,_,_,_,run⟩ := rest
      rw [eq]
      exact ⟨0,rfl,Nat.zero_le _,run.bound.le⟩
    | some tr =>
      rw [path] at rest
      exact SignedCompletion.bound rest
  obtain ⟨cost,charge,lim,tail⟩ := last
  refine ⟨cost,charge,?_⟩
  have steps := path_bound req.endpoint (route x req sk)
  unfold charged
  omega

end Discv5.RecordChange.RISCV64
