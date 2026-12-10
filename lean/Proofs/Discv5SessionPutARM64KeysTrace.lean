import Proofs.Discv5SessionPutARM64Keys
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

structure KeyStageReady (base stop : Address) (s : State) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.status = .Running
  pc : s.pc = sitePC base (43 : Site)
  stops : ∀ i : Site, 43 ≤ i.val → i.val ≤ 46 → sitePC base i ≠ stop
  rd0 : s.mem.canRead (s.readReg64 (.gpr 21)) 8 = true
  rd1 : s.mem.canRead (s.readReg64 (.gpr 21)+8#64) 8 = true
  wr0 : s.mem.canWrite (s.readReg64 (.gpr 23)+72#64) 8 = true
  wr1 : s.mem.canWrite (s.readReg64 (.gpr 23)+72#64+8#64) 8 = true
  separate : ∀ (i : Site) (j : Nat), j < 4 →
    ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+72#64) 8 (sitePC base i + BitVec.ofNat 64 j) ∧
    ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+72#64+8#64) 8 (sitePC base i + BitVec.ofNat 64 j)
  second : (firstKeyMem s).canRead (s.readReg64 (.gpr 22)) 8 = true ∧
    (firstKeyMem s).canRead (s.readReg64 (.gpr 22)+8#64) 8 = true ∧
    (firstKeyMem s).canWrite (s.readReg64 (.gpr 23)+88#64) 8 = true ∧
    (firstKeyMem s).canWrite (s.readReg64 (.gpr 23)+88#64+8#64) 8 = true

theorem key_stage_address_trace_independent {base stop : Address} {s a : State}
    (hs : KeyStageReady base stop s) (ha : KeyStageReady base stop a)
    (source0 : s.readReg64 (.gpr 21) = a.readReg64 (.gpr 21))
    (source1 : s.readReg64 (.gpr 22) = a.readReg64 (.gpr 22))
    (slot : s.readReg64 (.gpr 23) = a.readReg64 (.gpr 23)) :
    ∃ trace t u, Replay base stop s trace t ∧ Replay base stop a trace u ∧
      trace.length = 4 ∧ t.pc = sitePC base (47 : Site) ∧ u.pc = sitePC base (47 : Site) := by
  obtain ⟨xs,t,run,tpc,xseq,_⟩ := both_key_pairs hs.loaded hs.running hs.pc hs.stops hs.rd0 hs.rd1 hs.wr0 hs.wr1 hs.separate hs.second
  obtain ⟨ys,u,run2,upc,yseq,_⟩ := both_key_pairs ha.loaded ha.running ha.pc ha.stops ha.rd0 ha.rd1 ha.wr0 ha.wr1 ha.separate ha.second
  have traces : xs = ys := by rw [xseq,yseq,source0,source1,slot]
  refine ⟨xs,t,u,run,?_,?_,tpc,upc⟩
  · rw [traces]; exact run2
  · simp [xseq]
end Discv5.SessionPut.ARM64
