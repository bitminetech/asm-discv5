import ImportedProofs.Discv5OnPong.Release
import ImportedProofs.Discv5OnPong.X86_64Trace
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

theorem release_all (same : Comparable c c')
    (g : Entry auth c) (g' : Entry auth c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') :
    Releases l i d d' code (byteView initial.mem) (byteView other.mem) (byteView t.mem) (byteView t'.mem) := by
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

end Discv5.OnPong.X86_64
