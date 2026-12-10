import Proofs.Discv5SessionPutARM64CopyWrite
import Proofs.Discv5SessionPutARM64WriteLoans
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

structure WriteReady (base stop : Address) (s : State) : Prop where
  loaded : ImageLoaded base s.mem
  stops : ∀ i : Site, 43 ≤ i.val → i.val ≤ 59 → sitePC base i ≠ stop
  rd0 : s.mem.canRead (s.readReg64 (.gpr 21)) 8 = true
  rd1 : s.mem.canRead (s.readReg64 (.gpr 21)+8#64) 8 = true
  rd2 : s.mem.canRead (s.readReg64 (.gpr 22)) 8 = true
  rd3 : s.mem.canRead (s.readReg64 (.gpr 22)+8#64) 8 = true
  wr0 : s.mem.canWrite (s.readReg64 (.gpr 23)+72#64) 8 = true
  wr1 : s.mem.canWrite (s.readReg64 (.gpr 23)+72#64+8#64) 8 = true
  wr2 : s.mem.canWrite (s.readReg64 (.gpr 23)+88#64) 8 = true
  wr3 : s.mem.canWrite (s.readReg64 (.gpr 23)+88#64+8#64) 8 = true
  counter : s.mem.canWrite (s.readReg64 (.gpr 23)+104#64) 8 = true
  clock : s.mem.canRead (s.readReg64 (.gpr 28)+24#64) 8 = true
  marker : s.mem.canWrite (s.readReg64 (.gpr 23)+64#64) 8 = true
  separate : ∀ (i : Site) (j : Nat), j < 4 → ∀ off ∈ [64,72,80,88,96,104],
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (sitePC base i + BitVec.ofNat 64 j)
  aligned : s.spAligned = true
  saved : ∀ j < 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8*j)) 8 = true

theorem second_copy_through_return {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (42 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))))
    (calleeStop : ¬ Discv5.Copy.ARM64.Within
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))).pc 48 stop) :
    ∃ t events, Replay base stop s events t ∧ t.pc = sitePC base (43 : Site) ∧
      (WriteReady base stop t → ∃ u trace, Replay base stop s trace u ∧
        u.pc = (finalWriteMem t).read64 (t.sp+8#64) ∧ u.sp = t.sp+96#64 ∧
        u.mem = finalWriteMem t ∧ u.readReg64 .x0 = s.readReg64 (.gpr 23)) := by
  obtain ⟨t,events,copy,tpc,live,_,kept,_,_⟩ := second_copy_to_write loaded running pc outside entry calleeStop
  have keep := copy_write_keeps kept
  refine ⟨t,events,copy,tpc,?_⟩
  intro ready
  obtain ⟨second,counter,clock,marker,saved⟩ := write_stage_loans t ready.rd2 ready.rd3 ready.wr2 ready.wr3 ready.counter ready.clock ready.marker ready.saved
  obtain ⟨tail,u,run,upc,usp,umem,_,ux0,_⟩ := keys_counter_marker_return ready.loaded live tpc ready.stops ready.rd0 ready.rd1 ready.wr0 ready.wr1 second counter clock marker ready.separate ready.aligned saved
  exact ⟨u,_,Replay.append copy run,upc,usp,umem,ux0.trans keep.2.2.1⟩
end Discv5.SessionPut.ARM64
