import Proofs.Discv5SessionPutARM64Exit
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (stack savedBytes saved_length firstPushed pushed saveOrder wordBytes
  savePair save_first save_offset add_imm sp_aligned write64_bytes append_word_pair)
open Discv5.Copy.ARM64 (writeBytes_append)
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem prologue_first {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site)) (outside : s.pc ≠ stop)
    (aligned : s.spAligned = true)
    (left : s.mem.canWrite (s.sp-96#64) 8 = true)
    (right : s.mem.canWrite (s.sp-96#64+8#64) 8 = true) :
    Replay base stop s [⟨s.pc,none,some (s.sp-96#64,16)⟩] (firstPushed s) := by
  let op : Instr := .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))
  have dec : instructions[0]! = op := by decide +kernel
  have fetch : (program base).fetchMem s.mem s.pc = some op := by rw [pc]; simpa only [dec] using fetch_image loaded (0 : Site)
  have effect : (program base).evalInst op s = firstPushed s := by
    rw [show (program base).evalInst op s =
      ((savePair s (s.sp-96#64) (.gpr 29) .lr).writeReg64 .sp (s.sp-96#64)).advancePC from save_first base s aligned left right]
    unfold firstPushed savePair
    rw [write64_bytes,write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (stack s).base (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
      ((stack s).base + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
      (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (stack s).base).advancePC = _
    rw [← writeBytes_append]
    rfl
  have event : observe s op = ⟨s.pc,none,some (s.sp-96#64,16)⟩ := by
    change (⟨s.pc,none,some (s.sp + (-96#64),16)⟩ : Access) = _
    rw [← BitVec.sub_eq_add_neg]
  have h := Replay.next running outside fetch (Replay.done ((program base).evalInst op s))
  simpa only [event,effect] using h

theorem prologue_fp {base stop : Address} {s : State}
    (loaded : ImageLoaded base (firstPushed s).mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site)) (outside : sitePC base (1 : Site) ≠ stop) :
    Replay base stop (firstPushed s) [⟨sitePC base (1 : Site),none,none⟩] (pushed s 1) := by
  let op : Instr := .addSubImm .W64 .ADD (.gpr 29) .sp 0 false
  have dec : instructions[1]! = op := by decide +kernel
  have upc : (firstPushed s).pc = sitePC base (1 : Site) := by
    simp [firstPushed,State.advancePC,State.setPC,State.writeReg64,State.setMem,pc,sitePC]
  have fetch : (program base).fetchMem (firstPushed s).mem (firstPushed s).pc = some op := by
    rw [upc]; simpa only [dec] using fetch_image loaded (1 : Site)
  have effect : (program base).evalInst op (firstPushed s) = pushed s 1 := by
    rw [show (program base).evalInst op (firstPushed s) =
      ((firstPushed s).writeReg64 (.gpr 29) ((firstPushed s).readReg64 .sp + (0#12).zeroExtend 64)).advancePC from add_imm base _ _ _ _]
    change ((firstPushed s).writeReg64 (.gpr 29) ((stack s).base + 0#64)).advancePC = _
    rw [BitVec.add_zero]
    unfold firstPushed pushed
    simp only [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    rfl
  have event : observe (firstPushed s) op = ⟨sitePC base (1 : Site),none,none⟩ := by
    change (⟨(firstPushed s).pc,none,none⟩ : Access) = _
    rw [upc]
  have live : (firstPushed s).status = .Running := running
  have h := Replay.next live (upc ▸ outside) fetch (Replay.done ((program base).evalInst op (firstPushed s)))
  simpa only [event,effect] using h


theorem prologue_pair {base stop : Address} {s : State} (k : Nat) (positive : 0 < k) (fit : k < 6)
    (loaded : ImageLoaded base (pushed s k).mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site)) (outside : sitePC base ⟨k+1,by omega⟩ ≠ stop)
    (aligned : (pushed s k).spAligned = true)
    (left : (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)) 8 = true)
    (right : (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)+8#64) 8 = true) :
    Replay base stop (pushed s k)
      [⟨s.pc + BitVec.ofNat 64 (4*(k+1)),none,some ((stack s).base+BitVec.ofNat 64 (16*k),16)⟩]
      (pushed s (k+1)) := by
  let site : Site := ⟨k+1,by omega⟩
  let op : Instr := .stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16*k)))
  have dec : instructions[site.val]! = op := by
    have one : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases one with rfl|rfl|rfl|rfl|rfl <;> rfl
  have upc : (pushed s k).pc = sitePC base site := by
    have pc0 : s.pc = base := by simpa [sitePC] using pc
    simp [pushed,State.setPC,pc0,sitePC,site]
  have fetch : (program base).fetchMem (pushed s k).mem (pushed s k).pc = some op := by
    rw [upc]; simpa only [dec] using fetch_image loaded site
  have av : (pushed s k).readReg64 (saveOrder k).1 = s.readReg64 (saveOrder k).1 ∧
      (pushed s k).readReg64 (saveOrder k).2 = s.readReg64 (saveOrder k).2 := by
    have one : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases one with rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  have effect : (program base).evalInst op (pushed s k) = pushed s (k+1) := by
    rw [show (program base).evalInst op (pushed s k) =
      (savePair (pushed s k) ((pushed s k).sp+BitVec.ofNat 64 (16*k)) (saveOrder k).1 (saveOrder k).2).advancePC from
      save_offset base _ _ _ _ aligned left right]
    unfold savePair
    rw [av.1,av.2]
    have merged := append_word_pair s.mem (stack s).base (savedBytes s k)
      (s.readReg64 (saveOrder k).1) (s.readReg64 (saveOrder k).2)
    change ((((s.mem.writeBytes (stack s).base (savedBytes s k)).write64
      ((stack s).base+BitVec.ofNat 64 (savedBytes s k).length) (s.readReg64 (saveOrder k).1)).write64
      ((stack s).base+BitVec.ofNat 64 (savedBytes s k).length+8#64) (s.readReg64 (saveOrder k).2))) =
      s.mem.writeBytes (stack s).base (savedBytes s (k+1)) at merged
    rw [saved_length] at merged
    change ((pushed s k).setMem (((s.mem.writeBytes (stack s).base (savedBytes s k)).write64
      ((stack s).base+BitVec.ofNat 64 (16*k)) (s.readReg64 (saveOrder k).1)).write64
      ((stack s).base+BitVec.ofNat 64 (16*k)+8#64) (s.readReg64 (saveOrder k).2))).advancePC = _
    rw [merged]
    have edge : s.pc + BitVec.ofNat 64 (4*(k+1)) + 4#64 = s.pc + BitVec.ofNat 64 (4*(k+1+1)) := by
      rw [BitVec.add_assoc]
      change s.pc + (BitVec.ofNat 64 (4*(k+1)) + BitVec.ofNat 64 4) = _
      rw [← BitVec.ofNat_add, show 4*(k+1)+4 = 4*(k+1+1) by omega]
    simp only [pushed,State.setMem,State.setPC,State.advancePC,edge]
    rfl
  have event : observe (pushed s k) op =
      ⟨s.pc+BitVec.ofNat 64 (4*(k+1)),none,some ((stack s).base+BitVec.ofNat 64 (16*k),16)⟩ := rfl
  have live : (pushed s k).status = .Running := running
  have h := Replay.next live (upc ▸ outside) fetch (Replay.done ((program base).evalInst op (pushed s k)))
  simpa only [event,effect] using h


theorem prologue_saves (n : Nat) {base stop : Address} {s : State} (bound : n ≤ 5)
    (running : s.status = .Running) (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, 2 ≤ i.val → i.val ≤ 6 → sitePC base i ≠ stop)
    (loans : ∀ k, 0 < k → k < 6 → ImageLoaded base (pushed s k).mem ∧
      (pushed s k).spAligned = true ∧
      (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)) 8 = true ∧
      (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)+8#64) 8 = true) :
    ∃ trace, Replay base stop (pushed s 1) trace (pushed s (n+1)) := by
  induction n with
  | zero => exact ⟨[],.done _⟩
  | succ n ih =>
    obtain ⟨first,run⟩ := ih (by omega)
    have grants := loans (n+1) (by omega) (by omega)
    have next := prologue_pair (n+1) (by omega) (by omega) grants.1 running pc
      (stops ⟨n+2,by omega⟩ (by change 2 ≤ n+2; omega) (by change n+2 ≤ 6; omega))
      grants.2.1 grants.2.2.1 grants.2.2.2
    exact ⟨_,Replay.append run next⟩

theorem prologue_saved {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 6 → sitePC base i ≠ stop)
    (aligned : s.spAligned = true)
    (left : s.mem.canWrite (s.sp-96#64) 8 = true)
    (right : s.mem.canWrite (s.sp-96#64+8#64) 8 = true)
    (afterFirst : ImageLoaded base (firstPushed s).mem)
    (loans : ∀ k, 0 < k → k < 6 → ImageLoaded base (pushed s k).mem ∧
      (pushed s k).spAligned = true ∧
      (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)) 8 = true ∧
      (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)+8#64) 8 = true) :
    ∃ trace, Replay base stop s trace (pushed s 6) := by
  have first := prologue_first loaded running pc (pc ▸ stops 0 (by decide)) aligned left right
  have fp := prologue_fp afterFirst running pc (stops 1 (by decide))
  obtain ⟨tail,rest⟩ := prologue_saves 5 (by decide) running pc
    (fun i _ hi => stops i hi) loans
  exact ⟨_,Replay.append (Replay.append first fp) rest⟩


theorem prologue_image_after {base : Address} {s : State} (n : Nat) (bound : n ≤ 6)
    (loaded : ImageLoaded base s.mem)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (stack s).base 96 (sitePC base i + BitVec.ofNat 64 j)) :
    ImageLoaded base (s.mem.writeBytes (stack s).base (savedBytes s n)) := by
  intro i
  obtain ⟨align,exec,word⟩ := loaded i
  refine ⟨align,?_,?_⟩
  · have perms : (s.mem.writeBytes (stack s).base (savedBytes s n)).perm = s.mem.perm := by
      funext p; exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _
    simpa [Memory.canExec,Memory.allPerm,perms] using exec
  · apply (Discv5.Bucket.ARM64.read32_agrees (before := s.mem) ?_).trans word
    intro j hj
    apply Discv5.Copy.ARM64.writeBytes_outside
    intro hit
    apply separate i j hj
    obtain ⟨off,within,eq⟩ := hit
    refine ⟨off,?_,eq⟩
    rw [saved_length] at within
    omega

theorem prologue_loans {base : Address} {s : State}
    (loaded : ImageLoaded base s.mem)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (stack s).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (stackAligned : (stack s).base.toNat % 16 = 0)
    (writable : ∀ k < 12, s.mem.canWrite ((stack s).base + BitVec.ofNat 64 (8*k)) 8 = true) :
    ImageLoaded base (firstPushed s).mem ∧
    ∀ k, 0 < k → k < 6 → ImageLoaded base (pushed s k).mem ∧
      (pushed s k).spAligned = true ∧
      (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)) 8 = true ∧
      (pushed s k).mem.canWrite ((stack s).base+BitVec.ofNat 64 (16*k)+8#64) 8 = true := by
  constructor
  · exact prologue_image_after 1 (by decide) loaded separate
  intro k positive fit
  refine ⟨prologue_image_after k (by omega) loaded separate,?_,?_,?_⟩
  · apply sp_aligned
    exact stackAligned
  · have w := writable (2*k) (by omega)
    have eq : 8*(2*k) = 16*k := by omega
    rw [eq] at w
    simpa [pushed,State.setPC,State.writeReg64,State.setMem,Memory.canWrite,
      Discv5.Copy.ARM64.writeBytes_allPerm] using w
  · have w := writable (2*k+1) (by omega)
    have eq : 8*(2*k+1) = 16*k+8 := by omega
    rw [eq,BitVec.ofNat_add,← BitVec.add_assoc] at w
    simpa [pushed,State.setPC,State.writeReg64,State.setMem,Memory.canWrite,
      Discv5.Copy.ARM64.writeBytes_allPerm] using w


theorem prologue_complete {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 6 → sitePC base i ≠ stop)
    (lower : 96 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (stack s).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writable : ∀ k < 12, s.mem.canWrite ((stack s).base + BitVec.ofNat 64 (8*k)) 8 = true) :
    ∃ trace, Replay base stop s trace (pushed s 6) := by
  have sa : (stack s).base.toNat % 16 = 0 := by
    change (s.sp-96#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le lower]
    simp only [BitVec.toNat_ofNat]
    omega
  have loans := prologue_loans loaded separate sa writable
  have left : s.mem.canWrite (s.sp-96#64) 8 = true := by
    have w := writable 0 (by decide)
    simpa [stack] using w
  have right : s.mem.canWrite (s.sp-96#64+8#64) 8 = true := by
    have w := writable 1 (by decide)
    simpa [stack] using w
  exact prologue_saved loaded running pc stops (sp_aligned aligned) left right loans.1 loans.2

end Discv5.SessionPut.ARM64
