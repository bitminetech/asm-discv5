import ImportedProofs.Discv5OnPong.Release
import ImportedProofs.Discv5OnPong.RISCV64Trace
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

variable {c : Driver p base l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

theorem release_all (same : Comparable c c')
    (g : Entry c) (g' : Entry c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') :
    Releases l i d d' code (ramView p initial) (ramView p other) (ramView p t) (ramView p t') := by
  have result := (g.complete.2 _ _ left).2.2
  have result' := (g'.complete.2 _ _ right).2.2
  unfold Releases
  cases ok : accept i with
  | none =>
    rw [Result,reference,ok] at result result'
    exact ⟨result,result'⟩
  | some pair =>
    obtain ⟨seq,j⟩ := pair
    obtain ⟨_,num,hit⟩ := accepted_match ok
    have eq : sequenceOf i = seq := by rw [sequenceOf,num]; rfl
    have index : indexOf i = j := by rw [indexOf,hit]; rfl
    subst seq j
    dsimp only
    cases up : refresh i (sequenceOf i) (indexOf i) with
    | none =>
      simp only [Result,reference,ok,bind,Option.bind,up] at result result'
      exact ⟨result.2,result'.2⟩
    | some k =>
      obtain ⟨_,_,_,_,one,leave⟩ := last_request ok up (g.refined left)
      obtain ⟨_,_,_,_,two,leave'⟩ := last_request ok up (g'.refined right)
      obtain ⟨one,before⟩ := one
      obtain ⟨two,before'⟩ := two
      obtain ⟨leave,_⟩ := leave
      obtain ⟨leave',_⟩ := leave'
      cases leave with
      | body restore =>
        cases leave' with
        | body restore' =>
          cases one with
          | request h _ en run =>
            cases two with
            | request h' _ en' run' =>
              have pub := request_public same h h' g.origin g'.origin before before'
              have out := links.start.disclosure _ _ _ _ _ _ _ _ _ _ _ en en' pub _ _ _ _ run run'
              obtain ⟨_,closed,update⟩ := before
              obtain ⟨_,closed',_⟩ := before'
              have peer := Option.some.inj (up.symm.trans update)
              subst k
              rw [restore rfl,restore' rfl]
              exact ⟨_,_,closed.keep h.setup.same,closed'.keep h'.setup.same,out⟩

end Discv5.OnPong.RISCV64
