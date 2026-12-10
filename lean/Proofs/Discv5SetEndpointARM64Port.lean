import Proofs.Discv5SetEndpointARM64IPCall
import Proofs.Discv5SetEndpointARM64Control

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option maxRecDepth 10000
set_option maxHeartbeats 2100000

def udpKey (s : State) (v6 : Bool) : Region :=
  literalRegion s.pc (if v6 then literalBindings[3]! else literalBindings[1]!)

def portReady (initial s : State) (v6 : Bool) : State :=
  let a := writeAt s 24 (s.readReg64 (.gpr 24) ||| s.readReg64 .x0)
    (sitePC initial.pc (if v6 then 32 else 20))
  let b := writeAt a 21 (udpKey initial v6).base (sitePC initial.pc (if v6 then 33 else 21))
  let c := writeAt b 22 (BitVec.ofNat 64 (udpKey initial v6).size)
    (sitePC initial.pc (if v6 then 34 else 22))
  c.setPC (sitePC initial.pc 34)

def portSetupEvents (initial : State) (v6 : Bool) : List Event :=
  (if v6 then [31,32,33] else [19,20,21,22]).map (marked initial)

theorem prepare_port {initial s : State} (entry : Entry initial) (v6 : Bool)
    (here : Cursor initial (afterIP v6) s) :
    Replay initial.pc (continuation initial) s (portSetupEvents initial v6) (portReady initial s v6) ∧
      Cursor initial 34 (portReady initial s v6) := by
  cases v6
  · obtain ⟨p,a⟩ := here.mergeStatus (j:=20) entry rfl (by decide)
    obtain ⟨q,b⟩ := a.adr (j:=21) entry 21 (-3576#64) rfl (by decide)
    obtain ⟨r,c⟩ := b.literal (j:=22) entry 22 3 (by decide) rfl (by decide)
    obtain ⟨d,done⟩ := c.jump (j:=34) entry 48#64 rfl (by decide)
    have key : sitePC initial.pc 20+(-3576#64) = (udpKey initial false).base := (literal_targets initial.pc).2.1
    rw [key] at q r d done
    exact ⟨p.append (q.append (r.append d)),done⟩
  · obtain ⟨p,a⟩ := here.mergeStatus (j:=32) entry rfl (by decide)
    obtain ⟨q,b⟩ := a.adr (j:=33) entry 21 (-3616#64) rfl (by decide)
    obtain ⟨r,c⟩ := b.literal (j:=34) entry 22 4 (by decide) rfl (by decide)
    have key : sitePC initial.pc 32+(-3616#64) = (udpKey initial true).base := (literal_targets initial.pc).2.2.2
    rw [key] at q r c
    exact ⟨p.append (q.append r),c⟩

def portSelected (initial s : State) (v6 : Bool) : State :=
  let u := writeAt (portReady initial s v6) 9 (port initial) (sitePC initial.pc 35)
  u.setPC (sitePC initial.pc (if port initial = 0#64 then 51 else 36))

def portDecisionEvents (initial : State) : List Event :=
  [.caller ⟨sitePC initial.pc 34,some ((endpointRegion initial).base,8),none⟩,marked initial 35]

theorem port_decision {initial s : State} (entry : Entry initial) (v6 : Bool) (done : IPDone initial s v6) :
    Replay initial.pc (continuation initial) s (portSetupEvents initial v6 ++ portDecisionEvents initial)
        (portSelected initial s v6) ∧
      Cursor initial (if port initial=0#64 then 51 else 36) (portSelected initial s v6) := by
  let u := portReady initial s v6
  obtain ⟨first,cursor⟩ := prepare_port entry v6 done.cursor
  have frame : Frame initial u.mem := done.frame
  have pointer : u.readReg64 (.gpr 20) = (endpointRegion initial).base := done.endpointPointer
  have readable : u.mem.canRead (u.readReg64 (.gpr 20)+0#64) 8 = true := by
    rw [pointer]
    exact endpoint_read frame entry 0 8 (by decide)
  obtain ⟨read,measured⟩ := cursor.load (j:=35) entry 9 20 0#64 (by decide) readable rfl (by decide)
  have prior : u.mem.read64 (u.readReg64 (.gpr 20)+0#64) = port initial := by
    rw [pointer]
    simpa only [BitVec.add_zero] using frame.endpointWord entry 0 (by decide)
  rw [prior] at read measured
  obtain ⟨test,selected⟩ := test_port entry measured
  have portRegister :
      (writeAt u 9 (port initial) (sitePC initial.pc 35)).readReg64 (.gpr 9) = port initial :=
    write_same u 9 (port initial) _ (by decide)
  rw [portRegister] at test selected
  rw [pointer,BitVec.add_zero] at read
  exact ⟨first.append (read.append test),selected⟩

end Discv5.SetEndpoint.ARM64
