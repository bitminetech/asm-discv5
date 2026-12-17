import ImportedProofs.Discv5LookupAdvance.RISCV64Nesting
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure DoneMapping (p : Placement) (s : Machine) (base : Address) (code : Address → Prop) : Prop where
  platform : EmitDone.RISCV64.Boundary p s base
  alignment : base.toNat % 4 = 0
  callerValid : (EmitDone.RISCV64.callerCode base).Valid
  callerLoaded : EmitDone.RISCV64.Loaded (view p s) base
  actionValid : (Discv5.Action.RISCV64.callerCode (EmitDone.RISCV64.actionPC base)).Valid
  actionLoaded : Discv5.Action.RISCV64.Loaded p s (EmitDone.RISCV64.actionPC base)
  zeroValid : (Discv5.Action.RISCV64.calleeCode (EmitDone.RISCV64.actionPC base)).Valid
  zeroLoaded : Discv5.Zero.RISCV64.CodeLoaded (Discv5.Action.RISCV64.zeroPlacement p) s
    (Discv5.Action.RISCV64.target (EmitDone.RISCV64.actionPC base))
  copyValid : (Discv5.Copy.RISCV64.codeRegion (EmitDone.RISCV64.copyPC base)).Valid
  copyLoaded : Discv5.Copy.RISCV64.CodeLoaded (EmitDone.RISCV64.copyPlacement p) (EmitDone.RISCV64.copyPC base) s
  codeBelow : 9328 ≤ base.toNat
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkApart : ¬ EmitDone.RISCV64.TextLoan base (link s)
  text : ∀ q, EmitDone.RISCV64.TextLoan base q → code q
  resume : code (link s)

variable {u : Machine}

theorem emit_separate (o : Start p base l i peers d code initial)
    (call : Handoff p l code s u (childPC base .emit_done) (sitePC base 76)) (facts : QueueData p l i u)
    (ready : ReadyDone l i d code (ramView p u))
    (map : DoneMapping p u (childPC base .emit_done) code) :
    ∀ q, EmitDone.RISCV64.TextLoan (childPC base .emit_done) q ∨ EmitDone.RISCV64.ReadOnly u q →
      ¬ EmitDone.RISCV64.PrivateStack u q ∧ ¬ (Action.RISCV64.bufferLoan p u).Contains q := by
  intro q hit
  rw [(facts.areas ready).1]
  have lift : Outside l q → ¬ EmitDone.RISCV64.PrivateStack u q ∧ ¬ (native l.actions).Contains q :=
    fun h => ⟨fun st => h.1 (call.nested o st),h.2⟩
  rcases hit with text|field|peer
  · exact lift (text_outside o.space (.inl (map.text q text)))
  · rw [facts.fieldArea] at field
    exact lift (context_outside o.space field)
  · rw [facts.targetArea] at peer
    exact lift (target_outside o.space i.lookup peer)

end Discv5.LookupAdvance.RISCV64
