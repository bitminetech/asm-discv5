import ImportedProofs.Discv5NodesRecord.ARM64Execution

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}

variable {e : Entry l s images} {history : History l}

def History.wrapper (s : State) (q : Request) : History l → List Access
  | .bytes => prefixTrace l s ++ finishTrace s
  | .large d => inspectTrace l s d.length ++ finishTrace s
  | .rejected d _ _ => arriveTrace d s ++ invokeTrace l s.pc ++ selectTrace s.pc ++ finishTrace s
  | .checked d _ _ r rest => arriveTrace d s ++ invokeTrace l s.pc ++ selectTrace s.pc ++
      endpointTrace s.pc ++ rest.wrapper l s q r

def History.nested : History l → Nat
  | .bytes | .large _ => 0
  | .rejected _ copied events => copied.length + events.length
  | .checked _ copied events _ rest => copied.length + events.length + rest.nested

def stepLimit (decoder : Nat) := 400 + (2102 + decoder + (642 + forwardLimit))

def Matches (e : Entry l s images) (history : History l) (t : State) : Prop :=
  match history with
  | .checked d _ _ r rest => FilterMatch d s r e.request rest t
  | _ => Dropped l s t e.request

structure Complete (e : Entry l s images) (history : History l) (t : State) : Prop where
  matchesReference : Matches e history t
  wrapper : (history.wrapper s e.request).length ≤ 400
  children : history.nested ≤ 2102 + instructionCeiling + (642 + forwardLimit)

theorem Complete.bounded (done : Complete e history t) :
    (history.wrapper s e.request).length + history.nested ≤ stepLimit instructionCeiling :=
  Nat.add_le_add done.wrapper done.children

theorem arrive_bound (d : Descriptor l) (s : State) :
    (arriveTrace d s ++ invokeTrace l s.pc ++ selectTrace s.pc).length ≤ 150 := by
  unfold arriveTrace inspectTrace
  split
  · apply of_decide_eq_true; rfl
  · apply of_decide_eq_true; rfl

theorem Front.cost {c : FrontLoad d s images} {bytes events}
    (first : Front c bytes events u) :
    bytes.length + events.length ≤ 2102 + instructionCeiling := by
  have small := first.small
  apply Nat.add_le_add _ first.done.bounded
  rw [first.copyCount,Target.copySteps]
  omega

theorem Front.failed {c : Calls d s images} {bytes events}
    (first : Front c.e bytes events u) (e : Entry l s images)
    (bad : u.readReg64 .x0 ≠ 0#64) (body : Replay s.pc (continuation s) u (selectTrace s.pc ++ finishTrace s) t) :
    Dropped l s t e.request := by
  have same := first.resumed.unchanged e.valid e.header
  obtain ⟨ref,t,path,pc,sp,live,mem,_,saved,fixed,platform⟩ :=
      first.resumed.reject e.valid e.header c.e.returnSite bad
  rw [fixed_steps body path rfl]
  exact (first.resumed.retained e.valid).drop e.valid e.header mem
      ⟨pc,sp,live,saved,fixed,platform⟩ same (ref _)


theorem Run.correct (run : Run e history t) : Complete e history t := by
  cases run with
  | bytes kind body =>
    obtain ⟨_,bytes⟩ := e.bytes kind
    obtain ⟨_,path,bound,result⟩ := short_bytes e.valid e.header bytes
    rw [fixed_steps body path rfl]
    exact ⟨result _,bound.trans (by decide),Nat.zero_le _⟩
  | @large d _ kind big body =>
    let item := e.list d kind
    obtain ⟨_,path,bound,result⟩ := short_large e.valid e.header item.readLength item.length big
    rw [fixed_steps body path rfl]
    exact ⟨result _,bound.trans (by decide),Nat.zero_le _⟩
  | @rejected d _ _ _ _ kind small first bad body =>
    refine ⟨first.failed e bad body,?_,first.cost.trans (Nat.le_add_right _ _)⟩
    rw [History.wrapper,List.length_append]
    exact (Nat.add_le_add (arrive_bound d s)
      (show (finishTrace s).length ≤ 20 by apply of_decide_eq_true; rfl)).trans (by decide)
  | @checked d _ _ _ _ _ _ _ kind small first branch stable endpoint visit =>
    obtain ⟨matchResult,nested,wrapper⟩ := visit.correct ((e.list d kind).load small).e e.init
    refine ⟨matchResult,?_,Nat.add_le_add first.cost nested⟩
    rw [History.wrapper,List.length_append,List.length_append]
    exact (Nat.add_le_add (Nat.add_le_add (arrive_bound d s)
      (show (endpointTrace s.pc).length ≤ 30 by apply of_decide_eq_true; rfl)) wrapper).trans (by decide)

end Discv5.NodesRecord.ARM64
