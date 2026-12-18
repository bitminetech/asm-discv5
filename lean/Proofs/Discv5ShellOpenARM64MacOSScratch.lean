import Std.Tactic.BVDecide
import Proofs.Discv5ShellOpenARM64MacOSStore

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

theorem Working.stackOnly (e : Entry ep s) (w : Working s u v)
    (frameOK : Frame s z) (preserved : Saved s z)
    (same : ∀ a, ¬ (MacOS.frame s).Contains a → z.mem.cells a = u.mem.cells a)
    (state : z.status = u.status) (sp : z.sp = u.sp)
    (a : z.readReg64 (.gpr 19) = u.readReg64 (.gpr 19))
    (b : z.readReg64 (.gpr 20) = u.readReg64 (.gpr 20))
    (d : z.readReg64 (.gpr 21) = u.readReg64 (.gpr 21)) : Working s z v := by
  refine ⟨frameOK, preserved, state.trans w.running, sp.trans w.stack,
    a.trans w.inputAddr, b.trans w.contextAddr, d.trans w.eventAddr, ?_, ?_⟩
  · rw [← w.surface]
    funext cell
    exact Discv5.ENREndpoint.ARM64.read64_same _ (fun j hj =>
      same _ (fun inside => cell.off_stack e _ inside (cell.within e hj)))
  · intro j lo hi
    exact (same _ (fun inside => e.stackApart _ inside (Discv5.Bucket.ARM64.offset_in
      (e.regions (context s) (by simp [writableRegions, callerWrites])) hi))).trans (w.tail j lo hi)

theorem Working.write32 (e : Entry ep s) (w : Working s u v) (off : Nat)
    (after : 64 ≤ off) (limit : off + 4 ≤ 208) (x : BitVec 32) :
    Working s (u.setMem (u.mem.write32 (localBase s + BitVec.ofNat 64 off) x)).advancePC v := by
  have inside := local_span e limit
  have written := frame_write32 w.frame (localBase s + BitVec.ofNat 64 off) x
    (fun j hj => ⟨MacOS.frame s, by simp [writableRegions, callerWrites], inside j hj⟩)
  refine w.stackOnly e (frame_same_memory rfl written)
    (saved_same_memory rfl (saved_local32 w.saved after limit x)) ?_ rfl rfl rfl rfl rfl
  intro a outside
  change (u.mem.write32 _ x).cells _ = _
  rw [Discv5.ENREndpoint.ARM64.write32_bytes]
  exact Discv5.Copy.ARM64.writeBytes_outside _ _ _ _ (by
    rintro ⟨j, hj, rfl⟩
    exact outside (inside j hj))

theorem Path.store32 (p : Path s c t u v i n effects) (e : Entry ep s) (j : Slot)
    (off : Nat) (src : Reg) (x : BitVec 32) (after : 64 ≤ off) (limit : off + 4 ≤ 208)
    (encoding : decoded i = some (.str .W32 src (.Offset .sp (BitVec.ofNat 64 off))))
    (value : u.readReg32 src = x)
    (adjacent : i.val * 4 + 4 = j.val * 4) :
    Path s c t (u.setMem (u.mem.write32 (localBase s + BitVec.ofNat 64 off) x)).advancePC
      v j (n + 1) effects := by
  have aligned : u.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [p.work.stack]
    exact local_aligned e
  have loan : WriteLoan s u (u.sp + BitVec.ofNat 64 off) 4 := by
    rw [p.work.stack]
    exact local_write_loan e p.work.frame limit
  have step : (userProgram s.pc).evalInst (.str .W32 src (.Offset .sp (BitVec.ofNat 64 off))) u =
      (u.setMem (u.mem.write32 (u.sp + BitVec.ofNat 64 off) (u.readReg32 src))).advancePC := by
    change (if !u.spAligned then _ else _) = _
    rw [aligned]
    change (if !(u.mem.canWrite (u.sp + BitVec.ofNat 64 off) 4) then _ else _) = _
    rw [loan.2]
    rfl
  rw [p.work.stack, value] at step
  exact p.extend e encoding (by intro bad; cases bad) step (p.work.write32 e off after limit x)
    (by change u.pc + 4#64 = _; rw [p.pc]; exact pc_step adjacent) loan (congrArg (· + BitVec.ofNat 64 off) p.work.stack)

omit host in
set_option maxHeartbeats 1000000 in
theorem local_read32 (m : Memory) (a : Address) (v : BitVec 32) :
    (m.write32 a v).read32 a = v := by
  simp [Memory.read32, Memory.write32, Memory.read8, Memory.write8,
    BitVec.add_right_inj]
  bv_decide

end Discv5.ShellOpen.ARM64.MacOS
