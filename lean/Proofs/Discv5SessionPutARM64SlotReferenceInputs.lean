import Proofs.Discv5SessionPutARM64OriginalInputs
import Proofs.Discv5SessionPutARM64PayloadFrame
import Proofs.Discv5SessionPutARM64OriginalReadback
import Proofs.Discv5SessionPutARM64KeyBytes
import Proofs.Discv5SessionPutARM64ReferenceBytes
import Proofs.Discv5SessionPutARM64RawABI
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem slot_reference_inputs_through_return {base stop : Address} {s : State}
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
      ∃ u all, Replay base stop s all u ∧ u.pc = sitePC base (43 : Site) ∧
        u.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
        (∀ a, ¬Discv5.Copy.ARM64.Within (s.readReg64 (.gpr 23)) 64 a → u.mem.cells a = s.mem.cells a) ∧
        (∀ a, u.mem.perm a = s.mem.perm a) ∧ u.sp = s.sp ∧
        (∀ r : BitVec 5, (r = 21 ∨ r = 22 ∨ r = 28) → u.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
        (WriteReady base stop u →
          (∀ j < 2, ∀ k < 8, ∀ off ∈ [72,80], ¬Discv5.Zero.ARM64.Within (u.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (u.readReg64 (.gpr 22)+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) →
          (∀ k < 8, ∀ off ∈ [72,80,88,96,104], ¬Discv5.Zero.ARM64.Within (u.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (u.readReg64 (.gpr 28)+24#64+BitVec.ofNat 64 k)) →
          ∃ v trace, Replay base stop s trace v ∧ ReturnRaw u v ∧ v.mem = finalWriteMem u ∧
          v.readReg64 .x0 = s.readReg64 (.gpr 23) ∧
          Discv5.Copy.ARM64.readBytes v.mem (s.readReg64 (.gpr 23)) 112 =
            (List.range 112).map (Discv5.SessionPut.payloadByte (Discv5.SessionPut.inserted
              (fun i => s.mem.read8 (s.readReg64 .x1+BitVec.ofNat 64 i))
              (fun i => s.mem.read8 (s.readReg64 (.gpr 20)+BitVec.ofNat 64 i))
              (fun i => u.mem.read8 (u.readReg64 (.gpr 21)+BitVec.ofNat 64 i))
              (fun i => u.mem.read8 (u.readReg64 (.gpr 22)+BitVec.ofNat 64 i))
              (u.mem.read64 (u.readReg64 (.gpr 28)+24#64))))) := by
  obtain ⟨t,events,first,tpc,x0,x1,x2,tsp,live,midFrame,next⟩ := both_copies_original_payloads_inputs loaded running pc outside entry calleeStop dst len sourceApart separate stops
  refine ⟨t,events,first,tpc,x0,x1,x2,tsp,live,midFrame,?_⟩
  dsimp only
  intro second secondStop callStop
  obtain ⟨u,all,copies,upc,live,slot,b1,b2,frame,perms,usp,regs⟩ := next second secondStop callStop
  refine ⟨u,all,copies,upc,slot,frame,perms,usp,regs,?_⟩
  intro ready keyApart clockApart
  obtain ⟨secondLoans,counter,clock,marker,saved⟩ := write_stage_loans u ready.rd2 ready.rd3 ready.wr2 ready.wr3 ready.counter ready.clock ready.marker ready.saved
  obtain ⟨tail,v,run,rpc,rsp,mem,_,ret,fp,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28⟩ := keys_counter_marker_return ready.loaded live upc ready.stops ready.rd0 ready.rd1 ready.wr0 ready.wr1 secondLoans counter clock marker ready.separate ready.aligned saved
  have preserve := final_write_preserves_copies u
  have output := original_readback u keyApart clockApart
  have keys := key_bytes_readback u keyApart clockApart
  have idOut : Discv5.Copy.ARM64.readBytes v.mem (s.readReg64 (.gpr 23)) 32 = Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 .x1) 32 := by
    rw [mem, ← slot, (final_write_preserves_copies u).1]
    rw [slot]; simpa [Discv5.Copy.reference] using b1
  have epOut : Discv5.Copy.ARM64.readBytes v.mem (s.readReg64 (.gpr 23)+32#64) 32 = Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 (.gpr 20)) 32 := by
    rw [mem, ← slot, (final_write_preserves_copies u).2]
    rw [slot]; simpa [Discv5.Copy.reference] using b2
  refine ⟨v,_,Replay.append copies run,⟨rpc,rsp,fp,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28⟩,mem,ret.trans slot,?_⟩
  apply slot_matches_reference v.mem s.mem u.mem (s.readReg64 (.gpr 23)) (s.readReg64 .x1) (s.readReg64 (.gpr 20)) (u.readReg64 (.gpr 21)) (u.readReg64 (.gpr 22)) (u.mem.read64 (u.readReg64 (.gpr 28)+24#64)) idOut epOut
  · simpa only [mem,slot] using keys.1
  · simpa only [mem,slot] using keys.2
  · simpa only [mem,slot] using output.2.2.2.2.1
  · simpa only [mem,slot] using output.2.2.2.2.2
end Discv5.SessionPut.ARM64
