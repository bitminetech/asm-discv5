import Proofs.Discv5SessionPutARM64CopyInputRegs
import Proofs.Discv5SessionPutARM64SlotFrame
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem both_copies_original_payloads_inputs {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (38 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
    (calleeStop : ¬ Discv5.Copy.ARM64.Within
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))).pc 48 stop)
    (dst : s.readReg64 .x0 = s.readReg64 (.gpr 23)) (len : s.readReg64 .x2 = 32#64)
    (sourceApart : ∀ i < 32, ¬Discv5.Copy.ARM64.Within (s.readReg64 (.gpr 23)) 32
      (s.readReg64 (.gpr 20)+BitVec.ofNat 64 i))
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Copy.ARM64.Within
        (Discv5.Copy.ARM64.destination ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
        (Discv5.Copy.ARM64.size ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
        (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    ∃ t events, Replay base stop s events t ∧ t.pc = sitePC base (42 : Site) ∧
      t.readReg64 .x0 = s.readReg64 (.gpr 23)+32#64 ∧ t.readReg64 .x1 = s.readReg64 (.gpr 20) ∧ t.readReg64 .x2 = 32#64 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ a, ¬Discv5.Copy.ARM64.Within (s.readReg64 (.gpr 23)) 32 a → t.mem.cells a = s.mem.cells a) ∧
      let linked := (t.writeReg64 .lr (t.pc + 4#64)).setPC (t.pc + (-7128#64))
      Discv5.Copy.ARM64.Entry linked → ¬Discv5.Copy.ARM64.Within linked.pc 48 stop → t.pc ≠ stop →
      ∃ u all, Replay base stop s all u ∧ u.pc = sitePC base (43 : Site) ∧ u.status = .Running ∧
        u.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
        Discv5.Copy.ARM64.readBytes u.mem (s.readReg64 (.gpr 23)) 32 =
          Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 .x1) 32) ∧
        Discv5.Copy.ARM64.readBytes u.mem (s.readReg64 (.gpr 23)+32#64) 32 =
          Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 (.gpr 20)) 32) ∧
        (∀ a, ¬Discv5.Copy.ARM64.Within (s.readReg64 (.gpr 23)) 64 a → u.mem.cells a = s.mem.cells a) ∧
        (∀ a, u.mem.perm a = s.mem.perm a) ∧ u.sp = s.sp ∧
        (∀ r : BitVec 5, (r = 21 ∨ r = 22 ∨ r = 28) → u.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  obtain ⟨t,events,first,tpc,x0,x1,x2,bytes,image,live,slot,firstFrame,firstPerm,firstSp,regs⟩ :=
    first_copy_setup_input_regs loaded running pc outside entry calleeStop separate stops
  simp [State.readReg64,RegFile.read] at dst len x0 x2
  have sourceStable : Discv5.Copy.ARM64.readBytes t.mem (t.readReg64 .x1) 32 = Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 (.gpr 20)) 32 := by
    rw [x1]
    apply read_bytes_cells
    intro i hi
    apply firstFrame
    simp [Discv5.Copy.ARM64.destination,Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,dst,len]
    exact sourceApart i hi
  have bytes1 : Discv5.Copy.ARM64.readBytes t.mem (s.readReg64 (.gpr 23)) 32 =
      Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 .x1) 32) := by
    simpa [Discv5.Copy.ARM64.destination,Discv5.Copy.ARM64.source,Discv5.Copy.ARM64.size,
      State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,dst,len] using bytes
  have midFrame : ∀ a, ¬Discv5.Copy.ARM64.Within (s.readReg64 (.gpr 23)) 32 a → t.mem.cells a = s.mem.cells a := by
    intro a h
    simpa [Discv5.Copy.ARM64.destination,Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,dst,len] using firstFrame a (by simpa [Discv5.Copy.ARM64.destination,Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,dst,len] using h)
  refine ⟨t,events,first,tpc,x0,x1,x2,firstSp,live,midFrame,?_⟩
  dsimp only
  intro second secondStop callStop
  obtain ⟨u,tail,run,upc,ulive,bytes2,kept,frame,secondPerm⟩ := second_copy_to_write image live tpc callStop second secondStop
  have frame2 : ∀ a, ¬Discv5.Copy.ARM64.Within (s.readReg64 (.gpr 23)+32#64) 32 a → u.mem.cells a = t.mem.cells a := by
    simpa [Discv5.Copy.ARM64.destination,Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write,x0,x2] using frame
  have b1 := second_copy_preserves_first (s.readReg64 (.gpr 23)) (s.readReg64 (.gpr 23)+32#64) 32 frame2 (adjacent_copy_apart _)
  have b2 : Discv5.Copy.ARM64.readBytes u.mem (s.readReg64 (.gpr 23)+32#64) 32 =
      Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes t.mem (t.readReg64 .x1) 32) := by
    simpa [Discv5.Copy.ARM64.destination,Discv5.Copy.ARM64.source,Discv5.Copy.ARM64.size,
      State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,x0,x2] using bytes2
  have keep := copy_write_keeps kept
  refine ⟨u,_,Replay.append first run,upc,ulive,keep.2.2.1.trans slot,b1.trans bytes1,b2.trans (congrArg Discv5.Copy.reference sourceStable),?_,?_,keep.2.2.2.2.trans firstSp,?_⟩
  · intro a apart
    obtain ⟨apart1,apart2⟩ := outside_slot_copies (s.readReg64 (.gpr 23)) a apart
    have b := frame a (by simpa [Discv5.Copy.ARM64.destination,Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,x0,x2] using apart2)
    have c := firstFrame a (by simpa [Discv5.Copy.ARM64.destination,Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,dst,len] using apart1)
    simpa [State.setPC,State.writeReg64] using b.trans c
  · intro a; simpa [State.setPC,State.writeReg64] using (secondPerm a).trans (firstPerm a)
  · intro r hr
    rcases hr with rfl | rfl | rfl
    · exact keep.1.trans (regs 21 (by simp))
    · exact keep.2.1.trans (regs 22 (by simp))
    · exact keep.2.2.2.1.trans (regs 28 (by simp))
end Discv5.SessionPut.ARM64
