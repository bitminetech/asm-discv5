import Requirements.Discv5SessionPutARM64Policy
import Requirements.Discv5SessionPutARM64View
import Proofs.Discv5SessionPutARM64PolicyEvents
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem expected_slot_address (s : State) :
    Discv5.SessionPut.ExpectedARM64.selectedAddress s = selectedAtEntry s := by
  simp [Discv5.SessionPut.ExpectedARM64.selectedAddress,selectedAtEntry,scanSlot,
    Discv5.SessionFind.ARM64.slotAddress,Discv5.SessionFind.slotSize,Nat.mul_comm]

theorem entry_facts_expected_slot {base stop : Address} {s t : State} {trace : List Access}
    (facts : EntryFacts base stop s t trace) : Discv5.SessionPut.ExpectedARM64.SlotEffect s t := by
  rcases facts with ⟨_,_,_,_,_,_,_,_,result,bytes⟩
  constructor
  · simpa only [expected_slot_address] using result
  · simpa only [Discv5.SessionPut.ExpectedARM64.expectedPayload,expected_slot_address] using bytes

theorem entry_facts_expected_abi {base stop : Address} {s t : State} {trace : List Access}
    (facts : EntryFacts base stop s t trace) : Discv5.SessionPut.ExpectedARM64.ABI s t := by
  exact ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1⟩

theorem entry_facts_expected_frame {base stop : Address} {s t : State} {trace : List Access}
    (facts : EntryFacts base stop s t trace) : Discv5.SessionPut.ExpectedARM64.Frame s t := by
  refine ⟨facts.2.2.2.2.2.2.1,?_⟩
  intro a caller callee slot
  apply facts.2.2.2.2.2.2.2.1 a
  · simpa [Discv5.Bucket.ARM64.stack] using caller
  · simpa [findEntryProxy,Discv5.SessionFind.ARM64.stack,Discv5.Bucket.ARM64.stack,State.setPC,State.writeReg64] using callee
  · simpa only [← expected_slot_address] using slot

theorem expected_public_to_entry {base : Address} {a b : State}
    (pub : Discv5.SessionPut.ExpectedARM64.PublicInputs a b) : EntryPublicEq base a b := by
  refine ⟨?_,pub.sp,pub.x0,pub.x1,pub.x2,pub.x3,pub.x4⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · simp [findEntryProxy,Discv5.SessionFind.ARM64.stack,Discv5.Bucket.ARM64.stack,pub.sp]
  · simp [findEntryProxy,Discv5.SessionFind.ARM64.returnPC,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]
  · simpa [findEntryProxy,Discv5.SessionFind.ARM64.context,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg (fun x => x+8#64) pub.x0
  · simpa [findEntryProxy,Discv5.SessionFind.ARM64.needle,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using pub.x1
  · simpa [findEntryProxy,Discv5.SessionFind.ARM64.endpoint,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using pub.x2
  · simpa [findEntryProxy,Discv5.SessionFind.ARM64.table,Discv5.SessionFind.ARM64.context,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using pub.table
  · intro i hi
    simpa [findEntryProxy,Discv5.SessionFind.ARM64.request,Discv5.SessionFind.ARM64.needle,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using pub.request i hi
  · intro i hi
    simpa [findEntryProxy,Discv5.SessionFind.ARM64.endpointBytes,Discv5.SessionFind.ARM64.endpoint,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using pub.endpoint i hi
  · intro j hj
    simpa [findEntryProxy,Discv5.SessionFind.ARM64.slotData,Discv5.SessionFind.ARM64.table,Discv5.SessionFind.ARM64.context,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using pub.markers j hj
  · intro j hj active i hi
    apply pub.identifier j hj ?_ i hi
    simpa [findEntryProxy,Discv5.SessionFind.ARM64.slotData,Discv5.SessionFind.ARM64.table,Discv5.SessionFind.ARM64.context,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using active
  · intro j hj active i hi
    apply pub.recordEndpoint j hj ?_ i hi
    simpa [findEntryProxy,Discv5.SessionFind.ARM64.slotData,Discv5.SessionFind.ARM64.table,Discv5.SessionFind.ARM64.context,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using active

theorem copy_access_expected {s : State} {pc ret stack dst src : Address}
    (h : Discv5.SessionPut.ExpectedARM64.CopyAccess s pc ret stack dst src) : CopyAccess s pc ret stack dst src := by
  cases h; constructor <;> assumption

theorem copy_frame_expected {pc ret dst src : Address} {untouched : Address → Prop}
    (h : Discv5.SessionPut.ExpectedARM64.CopyFramePolicy pc ret dst src untouched) : CopyFramePolicy pc ret dst src untouched := by
  cases h; constructor <;> assumption

theorem find_safety_expected {base : Address} {s : State}
    (h : Discv5.SessionPut.ExpectedARM64.FindSafety base s) : FindSafety base s := by
  cases h; constructor <;> assumption

theorem input_safety_expected {base : Address} {s : State}
    (h : Discv5.SessionPut.ExpectedARM64.InputSafety base s) : InputSafety base s := by
  cases h; constructor <;> assumption

theorem abi_safety_expected {base : Address} {s : State}
    (h : Discv5.SessionPut.ExpectedARM64.ABISafety base s) : ABISafety base s := by
  cases h; constructor <;> assumption

theorem write_safety_expected {base : Address} {s : State} {slot : Address} {untouched : Address → Prop}
    (h : Discv5.SessionPut.ExpectedARM64.WriteSafety base s slot untouched) : WriteSafety base s slot untouched := by
  cases h; constructor <;> assumption

theorem write_access_expected {base stop : Address} {s : State} {slot : Address}
    (h : Discv5.SessionPut.ExpectedARM64.WriteAccess base stop s slot) : WriteAccess base stop s slot := by
  cases h; constructor <;> assumption

theorem expected_entry_to_policy {base stop : Address} {s : State}
    (h : Discv5.SessionPut.ExpectedARM64.EntryPolicy base stop s) : EntryPolicy base stop s := by
  exact ⟨h.loaded,h.running,h.pc,h.stops,h.stop42,h.findStopOriginal,h.copyStop,h.copyStop2,
    h.lower,h.aligned,h.separate,h.writable,h.findEntry,copy_access_expected h.firstAccess,
    copy_access_expected h.secondAccess,write_access_expected h.writeAccess,find_safety_expected h.findSafety,
    copy_frame_expected h.firstFramePolicy,copy_frame_expected h.secondFramePolicy,h.sourceApartOriginal,
    h.putApartOriginal,abi_safety_expected h.abiSafety,input_safety_expected h.inputSafety,
    write_safety_expected h.writeSafety,h.apart,h.returnStop⟩

theorem entry_policy_expected_public {base stop : Address} {a b : State}
    (ha : Discv5.SessionPut.ExpectedARM64.EntryPolicy base stop a) (hb : Discv5.SessionPut.ExpectedARM64.EntryPolicy base stop b)
    (pub : Discv5.SessionPut.ExpectedARM64.PublicInputs a b) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      Discv5.SessionPut.ExpectedARM64.SlotEffect a ta ∧ Discv5.SessionPut.ExpectedARM64.SlotEffect b tb ∧
      Discv5.SessionPut.ExpectedARM64.ABI a ta ∧ Discv5.SessionPut.ExpectedARM64.ABI b tb ∧
      Discv5.SessionPut.ExpectedARM64.Frame a ta ∧ Discv5.SessionPut.ExpectedARM64.Frame b tb ∧
      EntryEventLoans base stop a b trace ta tb ∧ ta.pc = stop ∧ tb.pc = stop ∧
      ta.readReg64 .x0 = tb.readReg64 .x0 ∧
      (∀ ua ub xs ys, Replay base stop a xs ua → Replay base stop b ys ub → xs.length = ys.length → xs = ys) ∧
      (∀ ua xs, Replay base stop a xs ua → xs.length < trace.length → ∃ i, ua.status = .Running ∧ ua.pc ≠ stop ∧ (program base).fetchMem ua.mem ua.pc = some i) ∧
      (∀ ub ys, Replay base stop b ys ub → ys.length < trace.length → ∃ i, ub.status = .Running ∧ ub.pc ≠ stop ∧ (program base).fetchMem ub.mem ub.pc = some i) ∧
      (∀ ua xs, Replay base stop a xs ua → xs.length ≤ trace.length) ∧
      (∀ ub ys, Replay base stop b ys ub → ys.length ≤ trace.length) := by
  obtain ⟨trace,ta,tb,runA,runB,factsA,factsB,loans,stopA,stopB,ret,other⟩ :=
    entry_policy_equal_events (expected_entry_to_policy ha) (expected_entry_to_policy hb) (expected_public_to_entry pub)
  exact ⟨trace,ta,tb,runA,runB,entry_facts_expected_slot factsA,entry_facts_expected_slot factsB,entry_facts_expected_abi factsA,entry_facts_expected_abi factsB,entry_facts_expected_frame factsA,entry_facts_expected_frame factsB,
    loans,stopA,stopB,ret,other⟩

end Discv5.SessionPut.ARM64
