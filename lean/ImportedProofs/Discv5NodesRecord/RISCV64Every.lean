import ImportedProofs.Discv5NodesRecord.RISCV64Execution

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}

variable {e : Entry l p base s linked} {history : History l}

def History.wrapper (s : Machine) (base : Address) (q : Request) : History l → List Access
  | .bytes => prefixTrace l s base ++ exitTrace s base
  | .large d => inspectTrace l s base d.length ++ exitTrace s base
  | .rejected d _ _ => arriveTrace d s base ++ invokeTrace l base ++ selectTrace base ++ exitTrace s base
  | .checked d _ _ r rest => arriveTrace d s base ++ invokeTrace l base ++ selectTrace base ++
      endpointTrace base ++ rest.wrapper l s base q r

def History.nested : History l → Nat
  | .bytes | .large _ => 0
  | .rejected _ copied events => copied.length + events.steps
  | .checked _ copied events _ rest => copied.length + events.steps + rest.nested

def stepLimit (decoder : Nat) := 400 + (2102 + decoder + (642 + forwardLimit))

def Matches (e : Entry l p base s linked) (history : History l) (t : Machine) : Prop :=
  match history with
  | .checked d _ _ r rest => FilterMatch d p base s r e.request rest t
  | _ => Dropped l p s t e.request

structure Complete (e : Entry l p base s linked) (history : History l) (t : Machine) : Prop where
  matchesReference : Matches e history t
  wrapper : (history.wrapper s base e.request).length ≤ 400
  children : history.nested ≤ 2102 + (decoderBound linked) + (642 + forwardLimit)

theorem Complete.bounded (done : Complete e history t) :
    (history.wrapper s base e.request).length + history.nested ≤ stepLimit (decoderBound linked) :=
  Nat.add_le_add done.wrapper done.children

theorem arrive_bound (d : Descriptor l) (s : Machine) (base : Address) :
    (arriveTrace d s base ++ invokeTrace l base ++ selectTrace base).length ≤ 150 := by
  unfold arriveTrace inspectTrace
  split
  · have loops := RLPHeader.lengthBytes_bound d.length
    simp only [List.length_append,longTrace,List.length_cons,loopTrace_length]
    have limit : 3 * RLPHeader.lengthBytes d.length ≤ 24 := by omega
    generalize 3 * RLPHeader.lengthBytes d.length = n at limit ⊢
    have prior : (prefixTrace l s base).length = 21 := rfl
    rw [prior]
    have rest : (lengthTrace base l.item.base).length = 4 := rfl
    rw [rest]
    have fin : (totalTrace base).length = 3 := rfl
    rw [fin]
    have a : (headerTrace l base).length + (handoffTrace base l.item.base).length ≤ 35 := by apply of_decide_eq_true; rfl
    have b : (invokeTrace l base).length ≤ 15 := by apply of_decide_eq_true; rfl
    have c : (selectTrace base).length ≤ 10 := by apply of_decide_eq_true; rfl
    omega
  · apply of_decide_eq_true; rfl

theorem Front.cost {c : FrontLoad d p base s linked} {bytes events}
    (first : Front c bytes events u) :
    bytes.length + events.steps ≤ 2102 + (decoderBound linked) := by
  have small := first.small
  apply Nat.add_le_add _ first.bound
  rw [first.copyCount,Target.copySteps]
  omega

theorem Front.failed {c : Calls d p base s linked} {bytes events}
    (first : Front c.e bytes events u) (e : Entry l p base s linked)
    (bad : ∃ status, u.regs.get? .x10 = some status ∧ status ≠ 0#64) (body : BodyReplay base (link s) u (selectTrace base ++ exitTrace s base) t) :
    Dropped l p s t e.request := by
  have same := first.resumed.unchanged e.valid e.header c.g.distinct c.g.separate
  obtain ⟨status,reg,bad⟩ := bad
  obtain ⟨ref,t,path,live,mem,pc,_,sp,saved⟩ :=
      first.resumed.reject e.valid e.header c.e.returnSite reg bad
  rw [fixed_steps body path rfl]
  exact (first.resumed.retained e.valid).drop e.header mem
      ⟨live,pc,sp,saved⟩ same (ref _)


theorem Run.correct (run : Run e history t) : Complete e history t := by
  cases run with
  | bytes kind body =>
    obtain ⟨_,bytes⟩ := e.bytes kind
    obtain ⟨_,path,bound,result⟩ := short_bytes e.valid e.header e.separate bytes
    rw [fixed_steps body path rfl]
    exact ⟨result _,bound.trans (by decide),Nat.zero_le _⟩
  | @large d _ kind big body =>
    let item := e.list d kind
    obtain ⟨_,path,bound,result⟩ := short_large e.valid e.header e.separate item.length big
    rw [fixed_steps body path rfl]
    exact ⟨result _,bound.trans (by decide),Nat.zero_le _⟩
  | @rejected d _ _ _ _ kind small first bad body =>
    refine ⟨first.failed e bad body,?_,first.cost.trans (Nat.le_add_right _ _)⟩
    rw [History.wrapper,List.length_append]
    exact (Nat.add_le_add (arrive_bound d s base)
      (show (exitTrace s base).length ≤ 20 by apply of_decide_eq_true; rfl)).trans (by decide)
  | @checked d _ _ _ _ _ _ _ kind small first branch stable endpoint visit =>
    obtain ⟨matchResult,nested,wrapper⟩ := visit.correct ((e.list d kind).load small).e e.init
    refine ⟨matchResult,?_,Nat.add_le_add first.cost nested⟩
    rw [History.wrapper,List.length_append,List.length_append]
    exact (Nat.add_le_add (Nat.add_le_add (arrive_bound d s base)
      (show (endpointTrace base).length ≤ 30 by apply of_decide_eq_true; rfl)) wrapper).trans (by decide)

end Discv5.NodesRecord.RISCV64
