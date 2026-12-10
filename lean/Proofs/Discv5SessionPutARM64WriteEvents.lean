import Proofs.Discv5SessionPutARM64WriteTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
theorem write_return_public_events {base stop : Address} {a b : State}
    (ha : WriteReady base stop a) (hb : WriteReady base stop b)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (43 : Site)) (pb : b.pc = sitePC base (43 : Site))
    (key0 : a.readReg64 (.gpr 21) = b.readReg64 (.gpr 21))
    (key1 : a.readReg64 (.gpr 22) = b.readReg64 (.gpr 22))
    (slot : a.readReg64 (.gpr 23) = b.readReg64 (.gpr 23))
    (ctx : a.readReg64 (.gpr 28) = b.readReg64 (.gpr 28)) (sp : a.sp = b.sp) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧ trace = writeEvents base a ∧ trace = writeEvents base b ∧
      ta.pc = (finalWriteMem a).read64 (a.sp+8#64) ∧
      tb.pc = (finalWriteMem b).read64 (b.sp+8#64) ∧
      ta.readReg64 .x0 = tb.readReg64 .x0 := by
  obtain ⟨aSecond,aCounter,aClock,aMarker,aSaved⟩ := write_stage_loans a ha.rd2 ha.rd3 ha.wr2 ha.wr3 ha.counter ha.clock ha.marker ha.saved
  obtain ⟨bSecond,bCounter,bClock,bMarker,bSaved⟩ := write_stage_loans b hb.rd2 hb.rd3 hb.wr2 hb.wr3 hb.counter hb.clock hb.marker hb.saved
  obtain ⟨trace,ta,run,eq,tpc,_,_,_,tx0,_⟩ := keys_counter_marker_return_trace ha.loaded ra pa ha.stops ha.rd0 ha.rd1 ha.wr0 ha.wr1 aSecond aCounter aClock aMarker ha.separate ha.aligned aSaved
  obtain ⟨other,tb,run2,eq2,upc,_,_,_,ux0,_⟩ := keys_counter_marker_return_trace hb.loaded rb pb hb.stops hb.rd0 hb.rd1 hb.wr0 hb.wr1 bSecond bCounter bClock bMarker hb.separate hb.aligned bSaved
  have same : trace = other := by rw [eq,eq2,writeEvents,writeEvents,key0,key1,slot,ctx,sp]
  refine ⟨trace,ta,tb,run,?_,eq,same.trans eq2,tpc,upc,?_⟩
  · rw [same]; exact run2
  · exact tx0.trans (slot.trans ux0.symm)

end Discv5.SessionPut.ARM64
