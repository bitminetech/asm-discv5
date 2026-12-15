import Proofs.Discv5ShellReceiveMacOSSeries
import Proofs.Discv5ShellReceiveMacOSX86LinkedStep
import Proofs.Discv5ShellReceiveMacOSX86DatagramReplay

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

variable {base stop : Val} {exports : String → Val}
    {s t u : Cpu} {xs ys : List Access}

/-- Loader exports cannot alias this wrapper or its import stubs. -/
def ExportLayout (base : Val) (exports : String → Val) :=
  ∀ op : Service, ExternalPC base (exports op.symbol)

theorem local_external (call : LocalCall) (external : call ≠ .cleanup) :
    ExternalPC base (LocalCall.target base call) := by
  have choices : ∃ d : Val, (d = 624 ∨ d = 752) ∧ LocalCall.target base call = base - d := by
    cases call with
    | now => exact ⟨_, Or.inl rfl, rfl⟩
    | endpoint => exact ⟨_, Or.inr rfl, rfl⟩
    | cleanup => exact (external rfl).elim
  obtain ⟨d, values, pc⟩ := choices
  rw [pc]
  constructor
  · intro j eq
    have table : ∀ k : Slot, let off := BitVec.ofNat 64 (offset k); -624#64 ≠ off ∧ -752#64 ≠ off := by decide +kernel
    rw [pcAt,BitVec.sub_eq_add_neg,BitVec.add_right_inj] at eq
    rcases values with rfl | rfl
    · exact (table j).1 eq
    · exact (table j).2 eq
  · intro i m item site eq
    have table : intelImages.all (fun i => (importCode i).all (fun item =>
        decide (-624#64 ≠ item.1 - intelLinkBase ∧ -752#64 ≠ item.1 - intelLinkBase))) = true := by decide +kernel
    have test := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table _ m) _ site)
    have diff : -d = item.1 - intelLinkBase := by
      rw [rebaseAddress,BitVec.sub_eq_add_neg,BitVec.add_right_inj] at eq
      exact eq
    rcases values with rfl | rfl
    · exact test.1 diff
    · exact test.2 diff

inductive Action where
  | native (op : Service) (arg : NativeRequest) (sp link : Val)
      (abi : NativeVolatile) (result : Return)
  | endpoint (sender output sp : Val)

inductive Perform (base : Val) (exports : String → Val) :
    Cpu → Action → List Access → Cpu → Prop where
  | native {s : Cpu} {op : Service} {abi : NativeVolatile} {result : Return}
      (pc : s.rip = exports op.symbol) :
      Perform base exports s (.native op (request op s) s.regs.rsp (Discv5.ShellEndpoint.X86_64.continuation s) abi result) [] (resume s abi result)
  | endpoint {s t xs} {g : Discv5.Zero.X86_64.Grants} (pc : s.rip = LocalCall.target base .endpoint)
      (entry : Discv5.ShellEndpoint.X86_64.Entry .macos g s)
      (link : Discv5.ShellEndpoint.X86_64.continuation s = LocalCall.link base .endpoint)
      (done : Discv5.ShellEndpoint.X86_64.Completed .macos
        (LocalCall.target base .endpoint) (LocalCall.link base .endpoint) s xs t) :
      Perform base exports s
        (.endpoint (Discv5.ShellEndpoint.X86_64.input s) (Discv5.ShellEndpoint.X86_64.output s) s.regs.rsp) xs t

abbrev Replay (base stop : Val) (exports : String → Val) :=
  Series (LinkedStep base stop) (Perform base exports)

theorem replay_rules (layout : ExportLayout base exports) :
    Series.Rules (LinkedStep base stop) (Perform base exports) := by
  refine ⟨linked_unique,?_,?_⟩
  · intro v e trace w h
    apply ExternalPC.outside
    cases h with
    | @native op _ _ pc => rw [pc]; exact layout op
    | endpoint pc => rw [pc]; exact local_external .endpoint (by decide)
  · intro v e left right w z h g
    cases h with
    | native => cases g; exact ⟨rfl,rfl⟩
    | endpoint _ _ _ done =>
      cases g with
      | endpoint _ _ _ other => exact (done.unique other).symm

def Recorded (base stop : Val) (exports : String → Val) (s : Cpu) (xs : List Access) (t : Cpu) :=
  ∃ actions, Replay base stop exports s xs actions t

theorem Recorded.append (h : Recorded base stop exports s xs t)
    (g : Recorded base stop exports t ys u) : Recorded base stop exports s (xs ++ ys) u := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := g
  exact ⟨_,a.append b⟩

theorem Recorded.reply (h : Recorded base stop exports s xs t)
    (op : Service) (pc : t.rip = exports op.symbol)
    (abi : NativeVolatile) (r : Return) : Recorded base stop exports s xs (resume t abi r) := by
  have one : Recorded base stop exports t [] (resume t abi r) :=
    ⟨_,Series.one (.native (op := op) (abi := abi) (result := r) pc)⟩
  simpa only [List.append_nil] using h.append one

theorem Segment.recorded (run : Segment base stop s xs t) :
    Recorded base stop exports s xs t := ⟨_,.finish run.block⟩

end Discv5.ShellReceive.MacOS.X86_64
