import Proofs.Discv5SetEndpointARM64Dispatch
import Proofs.Discv5SetEndpointARM64TableCall
import Proofs.Discv5SetEndpointEthLib

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read64_same write_bytes_preserves_read)
open Discv5.EntrySet.ARM64 (piece)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option maxRecDepth 10000
set_option maxHeartbeats 2100000

def ipKey (s : State) (v6 : Bool) : Region :=
  literalRegion s.pc (if v6 then literalBindings[2]! else literalBindings[0]!)

def ipValue (s : State) (v6 : Bool) : Region :=
  piece (endpointRegion s) 16 (if v6 then 16 else 4)

def ipSite (v6 : Bool) : Site := if v6 then 30 else 18

def ipLinked (s : State) (v6 : Bool) : State :=
  linked s (ipCallState s (dispatchState s) v6) (ipSite v6) (entrySetPC s.pc)

theorem ip_subcall {s : State} (entry : Entry s) (v6 : Bool)
    (known : family s = if v6 then 6#64 else 4#64)
    (ready : Cursor s (dispatchSite s) (dispatchState s)) :
    Replay s.pc (continuation s) (dispatchState s)
      (((List.range 5).map fun n => marked s (ipInstruction v6 n)) ++ [marked s (ipSite v6)])
      (ipLinked s v6) := by
  have isKnown : dispatchSite s = ipInstruction v6 0 := by
    cases v6
    · change family s = 4#64 at known
      simp [dispatchSite,known]
      rfl
    · change family s = 6#64 at known
      simp [dispatchSite,known]
      rfl
  rw [isKnown] at ready
  obtain ⟨args,tail⟩ := ip_arguments entry v6 ready
  have reach : ipInstruction v6 5 = ipSite v6 := by cases v6 <;> rfl
  rw [reach] at tail
  let delta := if v6 then -776#64 else -728#64
  have opcode : instructions[(ipSite v6).val]! = .bl delta := by cases v6 <;> rfl
  have goes : sitePC s.pc (ipSite v6)+delta = entrySetPC s.pc := by
    cases v6
    · exact (entry_calls s.pc).1
    · exact (entry_calls s.pc).2.1
  exact args.append (tail.link entry delta _ opcode goes)

theorem ip_registers (s : State) (v6 : Bool) :
    (ipLinked s v6).readReg64 .x0 = s.readReg64 .x0 ∧
      Discv5.EntrySet.ARM64.keyLoan (ipLinked s v6) = ipKey s v6 ∧
      Discv5.EntrySet.ARM64.valueLoan (ipLinked s v6) = ipValue s v6 := by
  have a : (dispatchState s).readReg64 (.gpr 19) = s.readReg64 .x0 := rfl
  have b : (dispatchState s).readReg64 (.gpr 20) = s.readReg64 .x1 := rfl
  have key : ∀ family, sitePC s.pc (ipInstruction family 1)+ipDelta family = (ipKey s family).base := by
    intro variant
    cases variant
    · exact (literal_targets s.pc).1
    · exact (literal_targets s.pc).2.2.1
  refine ⟨?_,?_,?_⟩
  · change (dispatchState s).readReg64 (.gpr 19) = s.readReg64 .x0
    exact a
  · unfold Discv5.EntrySet.ARM64.keyLoan Discv5.EntrySet.ARM64.keyLength
    change (⟨sitePC s.pc (ipInstruction v6 1)+ipDelta v6,(BitVec.zeroExtend 64 (ipKeyLength v6)).toNat⟩ : Region) = _
    rw [key]
    cases v6 <;> rfl
  · unfold Discv5.EntrySet.ARM64.valueLoan Discv5.EntrySet.ARM64.valueLength
    change (⟨(dispatchState s).readReg64 (.gpr 20)+16#64,(BitVec.zeroExtend 64 (ipLength v6)).toNat⟩ : Region) = _
    rw [b]
    cases v6 <;> rfl

theorem ip_key_grant {s : State} (entry : Entry s) (v6 : Bool) :
    ChildInput s (ipLinked s v6) (ipKey s v6) := by
  have frame : Frame s (ipLinked s v6).mem := Frame.fromStack (spilled_frame entry 6 (by decide))
  have belongs : ipKey s v6 ∈ literals s := by
    cases v6 <;> simp [ipKey,literals,literalBindings,literalRegion]
  exact external_input entry frame _ (by simp [belongs]) (by simp [belongs]) (by simp [readRegions,belongs])

theorem ip_value_grant {s : State} (entry : Entry s) (v6 : Bool) :
    ChildInput s (ipLinked s v6) (ipValue s v6) := by
  have frame : Frame s (ipLinked s v6).mem := Frame.fromStack (spilled_frame entry 6 (by decide))
  exact endpoint_input entry frame _ (by cases v6 <;> decide)

end Discv5.SetEndpoint.ARM64
