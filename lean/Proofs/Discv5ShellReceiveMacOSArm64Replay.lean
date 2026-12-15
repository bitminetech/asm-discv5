import Proofs.Discv5ShellReceiveMacOSSeries
import Proofs.Discv5ShellReceiveMacOSArm64LinkedStep
import Proofs.Discv5ShellReceiveMacOSArm64DatagramReplay

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation)
open Discv5.ShellNow.ARM64.System (sitePC)
open Discv5.ShellReceive.MacOS.Imports

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

variable {base stop : Address} {exports : String → Address}
    {s t u : State} {xs ys : List Observation}

/-- Loader exports cannot alias this wrapper or its import stubs. -/
def ExportLayout (base : Address) (exports : String → Address) :=
  ∀ op : NativeService, ExternalPC base (exports op.symbol)

theorem local_external (call : LocalCall) (external : call ≠ .cleanup) :
    ExternalPC base (LocalCall.target base call) := by
  have choices : ∃ d : Address, (d = 672 ∨ d = 816) ∧ LocalCall.target base call = base - d := by
    cases call with
    | now => exact ⟨_, Or.inl rfl, rfl⟩
    | endpoint => exact ⟨_, Or.inr rfl, rfl⟩
    | cleanup => exact (external rfl).elim
  obtain ⟨d, values, pc⟩ := choices
  rw [pc]
  constructor
  · intro j eq
    have table : ∀ k : Slot, let off := BitVec.ofNat 64 (4 * k.val); -672#64 ≠ off ∧ -816#64 ≠ off := by decide +kernel
    rw [sitePC,BitVec.sub_eq_add_neg,BitVec.add_right_inj] at eq
    rcases values with rfl | rfl
    · exact (table j).1 eq
    · exact (table j).2 eq
  · intro i m item site eq
    have table : armImages.all (fun i => (importSites i).all (fun item =>
        decide (-672#64 ≠ item.1 - Linked.base ∧ -816#64 ≠ item.1 - Linked.base))) = true := by decide +kernel
    have test := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table _ m) _ site)
    have diff : -d = item.1 - Linked.base := by
      have shifted : base + (item.1 - Linked.base) = item.1 + (base - Linked.base) := by
        simp only [BitVec.sub_eq_add_neg]
        ac_rfl
      rw [← shifted,BitVec.sub_eq_add_neg,BitVec.add_right_inj] at eq
      exact eq
    rcases values with rfl | rfl
    · exact test.1 diff
    · exact test.2 diff

inductive Action where
  | native (op : NativeService) (arg : Request) (sp link : Address)
      (abi : ABICompletion) (result : ServiceReturn)
  | endpoint (sender output sp : Address)

inductive Perform (base : Address) (exports : String → Address) :
    State → Action → List Observation → State → Prop where
  | native {s : State} {op : NativeService} {abi : ABICompletion} {result : ServiceReturn}
      (pc : s.pc = exports op.symbol) :
      Perform base exports s (.native op (request op s) s.sp (Discv5.ShellEndpoint.ARM64.continuation s) abi result) [] (resume s abi result)
  | endpoint {s t xs} (pc : s.pc = LocalCall.target base .endpoint)
      (entry : Discv5.ShellEndpoint.ARM64.Entry .macos s)
      (link : Discv5.ShellEndpoint.ARM64.continuation s = LocalCall.link base .endpoint)
      (done : Discv5.ShellEndpoint.ARM64.Completed .macos
        (LocalCall.target base .endpoint) (LocalCall.link base .endpoint) s xs t) :
      Perform base exports s
        (.endpoint (Discv5.ShellEndpoint.ARM64.input s) (Discv5.ShellEndpoint.ARM64.output s) s.sp) xs t

abbrev Replay (base stop : Address) (exports : String → Address) :=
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

def Recorded (base stop : Address) (exports : String → Address) (s : State) (xs : List Observation) (t : State) :=
  ∃ actions, Replay base stop exports s xs actions t

theorem Recorded.append (h : Recorded base stop exports s xs t)
    (g : Recorded base stop exports t ys u) : Recorded base stop exports s (xs ++ ys) u := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := g
  exact ⟨_,a.append b⟩

theorem Recorded.reply (h : Recorded base stop exports s xs t)
    (op : NativeService) (pc : t.pc = exports op.symbol)
    (abi : ABICompletion) (r : ServiceReturn) : Recorded base stop exports s xs (resume t abi r) := by
  have one : Recorded base stop exports t [] (resume t abi r) :=
    ⟨_,Series.one (.native (op := op) (abi := abi) (result := r) pc)⟩
  simpa only [List.append_nil] using h.append one

theorem Segment.recorded (run : Segment base stop s xs t) :
    Recorded base stop exports s xs t := ⟨_,.finish run.block⟩

end Discv5.ShellReceive.MacOS.ARM64
