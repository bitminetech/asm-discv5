import Proofs.Discv5SessionPutARM64ScanLengths
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option maxHeartbeats 1000000

private theorem scanSlot_next (table : Address) (i : Nat) :
    scanSlot table i + 112#64 = scanSlot table (i+1) := by
  unfold scanSlot
  rw [BitVec.add_assoc, show 112#64 = BitVec.ofNat 64 112 from rfl, ← BitVec.ofNat_add]
  congr 1

private theorem count_decrement (n : Nat) :
    BitVec.ofNat 64 (n+1) - 1#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem count_one (n : Nat) (bound : n+1 ≤ 256) :
    BitVec.ofNat 64 (n+1) = 1#64 ↔ n = 0 := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at e
    rw [Nat.mod_eq_of_lt (by omega : n+1 < 2^64)] at e
    omega
  · rintro rfl
    rfl

theorem scan_loop_bounded (n : Nat) : ∀ {base stop table : Address} {s : State}
    (slots : Nat → Discv5.SessionFind.Slot) (index oldest : Nat),
    index + (n+1) ≤ 256 → oldest < 256 →
    ImageLoaded base s.mem → s.status = .Running → s.pc = sitePC base (26 : Site) →
    (∀ i : Site, 26 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop) →
    (∀ j < 256, s.mem.canRead (scanSlot table j + 64#64) 8 = true) →
    (∀ j < 256, s.mem.read64 (scanSlot table j + 64#64) = (slots j).marker) →
    s.readReg64 (.gpr 23) = scanSlot table index →
    s.readReg64 (.gpr 24) = BitVec.ofNat 64 (n+1) →
    s.readReg64 (.gpr 25) = scanSlot table oldest →
    ∃ trace t, Replay base stop s trace t ∧ trace.length ≤ 8*(n+1)+1 ∧ t.pc = sitePC base (35 : Site) ∧
      t.readReg64 (.gpr 23) = scanSlot table (chooseFreeOrOldest slots (n+1) index oldest) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction n with
  | zero =>
      intro base stop table s slots index oldest bound oldBound loaded running pc stops readable values r23 r24 r25
      have indexBound : index < 256 := by omega
      have currentRead : s.mem.canRead (s.readReg64 (.gpr 23)+64#64) 8 = true := by rw [r23]; exact readable index indexBound
      have oldestRead : s.mem.canRead (s.readReg64 (.gpr 25)+64#64) 8 = true := by rw [r25]; exact readable oldest oldBound
      have current : s.mem.read64 (s.readReg64 (.gpr 23)+64#64) = (slots index).marker := by rw [r23]; exact values index indexBound
      have previous : s.mem.read64 (s.readReg64 (.gpr 25)+64#64) = (slots oldest).marker := by rw [r25]; exact values oldest oldBound
      by_cases free : (slots index).marker = 0
      · obtain ⟨tr,t,run,len,tpc,t23,tm,ts,tsp,kept⟩ := scan_free_iteration_length loaded running pc (pc ▸ stops 26 (by decide) (by decide)) (stops 27 (by decide) (by decide)) currentRead (current.trans free)
        refine ⟨tr,t,run,by omega,tpc,?_,tm,ts,tsp,?_⟩
        · simpa [chooseFreeOrOldest, free] using t23.trans r23
        · intro r nr9 _ _ _ _; exact kept r nr9
      · obtain ⟨tr,t,run,len,tpc,t23,t24,tm,ts,t25,tsp,kept⟩ := scan_occupied_iteration_length loaded running pc
          (pc ▸ stops 26 (by decide) (by decide)) (stops 27 (by decide) (by decide))
          (stops 28 (by decide) (by decide)) (stops 29 (by decide) (by decide))
          (stops 30 (by decide) (by decide)) (stops 31 (by decide) (by decide))
          (stops 32 (by decide) (by decide)) (stops 33 (by decide) (by decide))
          currentRead oldestRead (by rw [current]; exact free)
        have exitPC : t.pc = sitePC base (34 : Site) := by
          rw [r24] at tpc
          exact tpc
        obtain ⟨last,u,tail,lastlen,upc,u23,um,us,usp,ukept⟩ := scan_exhausted_length (tm ▸ loaded) (ts.trans running) exitPC (exitPC ▸ stops 34 (by decide) (by decide))
        refine ⟨tr ++ last,u,run.append tail,by simp [List.length_append,len,lastlen],upc,?_,um.trans tm,us.trans ts,usp.trans tsp,?_⟩
        · rw [u23,t25,current,previous,r23,r25]
          simp only [chooseFreeOrOldest, beq_iff_eq, if_neg free]
          split <;> rfl
        · intro r nr9 nr10 nr23 nr24 nr25
          exact (ukept r nr23).trans (kept r nr9 nr10 nr23 nr24 nr25)
  | succ n ih =>
      intro base stop table s slots index oldest bound oldBound loaded running pc stops readable values r23 r24 r25
      have indexBound : index < 256 := by omega
      have currentRead : s.mem.canRead (s.readReg64 (.gpr 23)+64#64) 8 = true := by rw [r23]; exact readable index indexBound
      have oldestRead : s.mem.canRead (s.readReg64 (.gpr 25)+64#64) 8 = true := by rw [r25]; exact readable oldest oldBound
      have current : s.mem.read64 (s.readReg64 (.gpr 23)+64#64) = (slots index).marker := by rw [r23]; exact values index indexBound
      have previous : s.mem.read64 (s.readReg64 (.gpr 25)+64#64) = (slots oldest).marker := by rw [r25]; exact values oldest oldBound
      by_cases free : (slots index).marker = 0
      · obtain ⟨tr,t,run,len,tpc,t23,tm,ts,tsp,kept⟩ := scan_free_iteration_length loaded running pc (pc ▸ stops 26 (by decide) (by decide)) (stops 27 (by decide) (by decide)) currentRead (current.trans free)
        refine ⟨tr,t,run,by omega,tpc,?_,tm,ts,tsp,?_⟩
        · simpa [chooseFreeOrOldest, free] using t23.trans r23
        · intro r nr9 _ _ _ _; exact kept r nr9
      · obtain ⟨tr,t,run,len,tpc,t23,t24,tm,ts,t25,tsp,kept⟩ := scan_occupied_iteration_length loaded running pc
          (pc ▸ stops 26 (by decide) (by decide)) (stops 27 (by decide) (by decide))
          (stops 28 (by decide) (by decide)) (stops 29 (by decide) (by decide))
          (stops 30 (by decide) (by decide)) (stops 31 (by decide) (by decide))
          (stops 32 (by decide) (by decide)) (stops 33 (by decide) (by decide))
          currentRead oldestRead (by rw [current]; exact free)
        let next := if (slots index).marker.toNat < (slots oldest).marker.toNat then index else oldest
        have nextBound : next < 256 := by dsimp [next]; split <;> assumption
        have tpc' : t.pc = sitePC base (26 : Site) := by
          have ne : s.readReg64 (.gpr 24) ≠ 1#64 := by
            rw [r24]
            intro one
            have z := (count_one (n+1) (by omega)).mp one
            omega
          simpa only [if_neg ne] using tpc
        have tr23 : t.readReg64 (.gpr 23) = scanSlot table (index+1) := by rw [t23,r23,scanSlot_next]
        have tr24 : t.readReg64 (.gpr 24) = BitVec.ofNat 64 (n+1) := by rw [t24,r24,count_decrement]
        have tr25 : t.readReg64 (.gpr 25) = scanSlot table next := by
          rw [t25,current,previous,r23,r25]
          dsimp [next]
          split <;> rfl
        have tRead : ∀ j < 256, t.mem.canRead (scanSlot table j+64#64) 8 = true := by rw [tm]; exact readable
        have tValues : ∀ j < 256, t.mem.read64 (scanSlot table j+64#64) = (slots j).marker := by rw [tm]; exact values
        obtain ⟨tail,u,rest,taillen,upc,u23,um,us,usp,ukept⟩ := ih slots (index+1) next (by omega) nextBound (tm ▸ loaded) (ts.trans running) tpc' stops tRead tValues tr23 tr24 tr25
        refine ⟨tr ++ tail,u,run.append rest,by simp only [List.length_append,len]; omega,upc,?_,um.trans tm,us.trans ts,usp.trans tsp,?_⟩
        · have reduction : chooseFreeOrOldest slots (n+1+1) index oldest =
              chooseFreeOrOldest slots (n+1) (index+1) next := by
            simp only [chooseFreeOrOldest, beq_iff_eq, if_neg free]
            rfl
          rw [reduction]
          exact u23
        · intro r nr9 nr10 nr23 nr24 nr25
          exact (ukept r nr9 nr10 nr23 nr24 nr25).trans (kept r nr9 nr10 nr23 nr24 nr25)


end Discv5.SessionPut.ARM64
