import ImportedProofs.Discv5OnNodes.AnswerDisclosure
import ImportedProofs.Discv5OnNodes.RISCV64ScanRelease
import ImportedProofs.Discv5OnNodes.RISCV64AnswerTrace
import ImportedProofs.Discv5RequestEnd.Releases
import ImportedProofs.Discv5RequestEnd.RISCV64Trace
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}

variable {alt : Input} {book' : LookupAdvance.Peers} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l alt book' d' code other}

theorem answer_release (same : AnswerPublic c c')
    (g : Entry c) (g' : Entry c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') :
    AnswerReleases l i alt code book book' (ramView p initial) (ramView p other) d d' (ramView p t) (ramView p t') := by
  obtain ⟨first,_,result,_⟩ := g.complete.2 _ _ left
  obtain ⟨second,_,result',_⟩ := g'.complete.2 _ _ right
  cases resultEq : reference i with
  | mk xs opt =>
    cases opt with
    | none =>
      have otherEq := same.keys.direct resultEq
      rw [resultEq] at result
      rw [otherEq] at result'
      cases result with
      | direct frame =>
        cases result' with
        | direct frame' => exact .direct resultEq otherEq frame frame'
    | some feed =>
      obtain ⟨purpose,active⟩ := (advances i).mp (by rw [resultEq]; rfl)
      have pick : candidate i = candidate i := rfl
      obtain ⟨_,_,_,_,one,leave⟩ := last_call purpose active pick first
      have purpose' := same.keys.purpose.symm.trans purpose
      have active' : alt.lookup.active ≠ 0 := by rw [← same.keys.active purpose]; exact active
      have pick' := (same.keys.matchId purpose active).symm
      obtain ⟨_,_,_,_,two,leave'⟩ := last_call purpose' active' pick' second
      cases leave with
      | body restore =>
        cases leave' with
        | body restore' =>
          cases one with
          | @advance _ u _ _ _ h _ data change _ en run =>
            cases two with
            | @advance _ u' _ _ _ h' _ data' change' _ en' run' =>
              have pub := answer_launch same g.origin g'.origin pick pick' purpose active h h'
                change change' data.valid data'.valid
              have out := LookupAdvance.RISCV64.scan_release pub en.env en'.env run run'
              rw [restore rfl,restore' rfl]
              exact .lookup (lookup_result purpose active pick) (lookup_result purpose' active' pick')
                change change' data data' out
end Discv5.RequestEnd.RISCV64
