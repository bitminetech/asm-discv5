import ImportedProofs.Discv5ChallengeNew.ARM64.Prefix

namespace Discv5.ChallengeNew.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice)
set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

theorem nonce_advance {s v : State} {sha calls} (entry : Entry s sha calls) (phase : Phase s v 120)
    (pointer : v.readReg64 .x0 = challenge s + 94#64) :
    ∃ t events, Replay s.pc v events t ∧ Phase s t 152 ∧
      t.mem = (v.mem.writeBytes (challenge s + 94#64) [0, 1, 1]).writeBytes (challenge s + 97#64)
        (Copy.ARM64.readBytes (v.mem.writeBytes (challenge s + 94#64) [0, 1, 1]) (nonceAddress s) 12) ∧
      t.readReg64 .x0 = challenge s + 109#64 := by
  have w0 : v.mem.canWrite (v.readReg64 .x0) 1 = true := by
    rw [pointer]
    exact slot_writable entry phase.mem (off := 94) (len := 1) (by decide)
  have w1 : v.mem.canWrite (v.readReg64 .x0 + 1#64) 1 = true := by
    rw [pointer, BitVec.add_assoc]
    exact slot_writable entry phase.mem (off := 95) (len := 1) (by decide)
  have w2 : v.mem.canWrite (v.readReg64 .x0 + 2#64) 1 = true := by
    rw [pointer, BitVec.add_assoc]
    exact slot_writable entry phase.mem (off := 96) (len := 1) (by decide)
  have args := nonce_arguments v w0 w1 w2
  have frame : Frame s (v.mem.writeBytes (v.readReg64 .x0) [0, 1, 1]) := by
    rw [pointer]
    exact phase.mem.writeBytes_slot (off := 94) entry [0, 1, 1] (by decide)
  obtain ⟨body, ready⟩ := after_linear entry phase (by decide +kernel)
    args (nonce_registers v w0 w1 w2) frame (.writeBytes _ _ _)
  obtain ⟨t, trace, native, next, memory, advanced, _, _, _⟩ :=
    copy_stage (off := 148) (offset := 97) (src := nonceBytes s) (delta := -0x2734#64)
      entry ready (by simp [dataRegions]) (by change 97 + 12 ≤ 135; decide)
      (by decide) (by decide) (by decide +kernel)
      (relative_call_adds s.pc).2.2.2.2.1
      (by simpa [pointer, regionSlice, slotLoan, BitVec.add_assoc] using args.x0)
      (by simpa [phase.x22, nonceAddress, nonceBytes, BitVec.add_assoc] using args.x1)
      (by rw [args.x2]; rfl)
  refine ⟨t, _, body.append native, next, ?_, ?_⟩
  · rw [memory, args.mem, pointer]
    rfl
  · rw [advanced]
    change challenge s + 97#64 + 12#64 = _
    bv_omega

theorem id_nonce_advance {s v : State} {sha calls} (entry : Entry s sha calls)
    (phase : Phase s v 152) (pointer : v.readReg64 .x0 = challenge s + 109#64) :
    let u := runDecoded secondDrawCode v
    ∃ t events, Replay s.pc v events t ∧ Phase s t 188 ∧
      u.mem = v.mem.writeBytes (challenge s + 109#64) [0, 24] ∧
      DrawResult s u.mem t.mem 111 ∧
      (∀ p, ¬(childStack s).Contains p → ¬(counterBytes s).Contains p →
        ¬(regionSlice (slotLoan s) 111 16).Contains p → t.mem.cells p = u.mem.cells p) ∧
      t.readReg64 .x20 = challenge s + 111#64 := by
  dsimp only
  have w0 : v.mem.canWrite (v.readReg64 .x0) 1 = true := by
    rw [pointer]
    exact slot_writable entry phase.mem (off := 109) (len := 1) (by decide)
  have w1 : v.mem.canWrite (v.readReg64 .x0 + 1#64) 1 = true := by
    rw [pointer, BitVec.add_assoc]
    exact slot_writable entry phase.mem (off := 110) (len := 1) (by decide)
  obtain ⟨args, x20⟩ := second_draw_arguments v w0 w1
  have frame : Frame s (v.mem.writeBytes (v.readReg64 .x0) [0, 24]) := by
    rw [pointer]
    exact phase.mem.writeBytes_slot (off := 109) entry [0, 24] (by decide)
  obtain ⟨body, ready⟩ := after_linear entry phase (by decide +kernel)
    args (second_registers v w0 w1) frame (.writeBytes _ _ _)
  obtain ⟨t, events, native, next, functional, footprint, owned⟩ :=
    random_stage (off := 184) (offset := 111) (delta := -0x2488#64)
      entry ready (by decide) (by decide) (by decide +kernel)
      (relative_call_adds s.pc).2.2.2.2.2.1
      (args.x0.trans phase.x21)
      (by simpa [pointer, regionSlice, slotLoan, BitVec.add_assoc] using args.x1)
      args.x2
  refine ⟨t, _, body.append native, next, ?_, functional, footprint, ?_⟩
  · rw [args.mem, pointer]
  · rw [owned, x20, pointer, BitVec.add_assoc]
    rfl

theorem lookup_advance {s v : State} {sha calls} (entry : Entry s sha calls)
    (phase : Phase s v 188) (pointer : v.readReg64 .x20 = challenge s + 111#64) :
    ∃ t events, Replay s.pc v events t ∧ t.pc = site s.pc 200 ∧ t.status = .Running ∧
      t.sp = s.sp - 96#64 ∧ Frame s t.mem ∧
      t.readReg64 .x0 = ((matchedSlot s).map (nodeAddress s)).getD 0#64 ∧
      t.readReg64 .x20 = challenge s + 111#64 ∧
      (∀ p, ¬(findStack s).Contains p → t.mem.cells p = v.mem.cells p) := by
  have args := lookup_arguments v
  obtain ⟨body, ready⟩ := after_linear entry phase (by decide +kernel)
    args (lookup_registers v) phase.mem (.refl _)
  let u := runDecoded lookupCode v
  let linkedState := linked u (nodeFindBase s.pc)
  have before : FindCall s linkedState := {
    pc := rfl, link := linked_resume ready.pc, live := ready.live, sp := ready.sp
    mem := ready.mem, reads := ready.reads
    contextArg := (linked_regs _ _ 0 (by decide)).trans (args.x0.trans phase.x28)
    senderArg := (linked_regs _ _ 1 (by decide)).trans
      (by simpa [phase.x22, senderAddress, BitVec.add_assoc] using args.x1)
  }
  obtain ⟨t, trace, actual, _, pc, sp, _, regs, result, frame, outside⟩ :=
    find_advance entry before
  have branch := linked_branch_at entry ready (by decide) (by decide +kernel)
    (relative_call_adds s.pc).2.2.2.2.2.2.1
  have certified := NodeFind.ARM64.classified_completed (find_entry entry before) actual
  obtain ⟨events, replay, _⟩ := find_replay (base := s.pc) certified
  have same : u.readReg64 .x20 = v.readReg64 .x20 := by rfl
  refine ⟨t, _, body.append (branch.append replay), pc, actual.2.2, sp.trans ready.sp, frame,
    result, (regs 20 (by decide)).trans ((linked_regs _ _ 20 (by decide)).trans (same.trans pointer)), ?_⟩
  intro p away
  have kept := outside p away
  change t.mem.cells p = u.mem.cells p at kept
  exact kept.trans (congrArg (fun m : Memory => m.cells p) args.mem)

end Discv5.ChallengeNew.ARM64
