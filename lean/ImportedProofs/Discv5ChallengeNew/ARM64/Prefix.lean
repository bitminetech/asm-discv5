import ImportedProofs.Discv5ChallengeNew.ARM64.WrapperGrants

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Poly1305.ARM64 (decodeAt checkStraightLine)

set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

theorem initial_setup {s : State} {sha calls} (entry : Entry s sha calls) :
    Replay s.pc s (decodedEvents setupCode s) (runDecoded setupCode s) :=
  native_fragment setup_verify (by simp [site]) entry.wrapper (setup_effect entry).live

theorem relative_call_adds (pc : Word) :
    site pc 56 + (-0x26d8#64) = copyBase pc ∧
    site pc 72 + (-0x26e8#64) = copyBase pc ∧
    site pc 100 + (-0x2434#64) = randomBase pc ∧
    site pc 116 + (-0x2714#64) = copyBase pc ∧
    site pc 148 + (-0x2734#64) = copyBase pc ∧
    site pc 184 + (-0x2488#64) = randomBase pc ∧
    site pc 196 + (-0x884#64) = nodeFindBase pc ∧
    site pc 220 + (-0x268c#64) = storeBase pc ∧
    site pc 108 + (-0x165c#64) = protocolAddress pc := by
  simpa only [BitVec.sub_eq_add_neg] using relative_calls pc

theorem initial_sender {s : State} {sha calls} (entry : Entry s sha calls) :
    ∃ t events, Replay s.pc s events t ∧ Phase s t 60 ∧
      t.mem = (Discv5.Reseed.ARM64.frameMem s 96#64).writeBytes (challenge s)
        (Copy.ARM64.readBytes (Discv5.Reseed.ARM64.frameMem s 96#64) (senderAddress s) 32) ∧
      TraceVerified s sha events ∧
      (∃ child, events = decodedEvents setupCode s ++ child ∧
        CopyObservation s (runDecoded setupCode s) (senderBytes s) 0 56 (-0x26d8#64) child) := by
  let v := runDecoded setupCode s
  have init := setup_effect entry
  have ready := phase_setup entry
  obtain ⟨t, trace, run, next, memory, _, _, _, grant, child⟩ :=
    copy_stage (off := 56) (offset := 0) (src := senderBytes s) (delta := -0x26d8#64)
      entry ready (by simp [dataRegions]) (by change 0 + 32 ≤ 135; decide)
      (by decide) (by decide) (by decide +kernel)
      (relative_call_adds s.pc).1 (by simpa [regionSlice, slotLoan] using init.x0)
      init.x1 (by rw [init.x2]; rfl)
  refine ⟨t, _, (initial_setup entry).append run, next, ?_, ?_, ?_⟩
  · rw [memory, init.mem]
    simp [regionSlice, slotLoan, senderBytes]
  · exact TraceVerified.append (wrapper_fragment_verified entry setup_verify (by simp [site])
      init.live (by decide) (setup_data entry)) grant
  · exact ⟨_, rfl, child⟩

theorem endpoint_advance {s v : State} {sha calls} (entry : Entry s sha calls) (phase : Phase s v 60) :
    ∃ t events, Replay s.pc v events t ∧ Phase s t 76 ∧
      t.mem = v.mem.writeBytes (challenge s + 32#64) (Copy.ARM64.readBytes v.mem (endpointAddress s) 32) ∧ TraceVerified s sha events ∧
      (∃ child, events = decodedEvents endpointCode v ++ child ∧
        CopyObservation s (runDecoded endpointCode v) (endpointBytes s) 32 72 (-0x26e8#64) child) := by
  let u := runDecoded endpointCode v
  have args := endpoint_arguments v
  obtain ⟨body, ready⟩ := after_linear entry phase (by decide +kernel) (by decide +kernel)
    args (endpoint_registers v) phase.mem (.refl _)
  obtain ⟨t, events, native, next, memory, _, _, _, grant, child⟩ :=
    copy_stage (off := 72) (offset := 32) (src := endpointBytes s) (delta := -0x26e8#64)
      entry ready (by simp [dataRegions]) (by change 32 + 32 ≤ 135; decide)
      (by decide) (by decide) (by decide +kernel)
      (relative_call_adds s.pc).2.1
      (by simpa [phase.x19, regionSlice, slotLoan] using args.x0)
      (by simpa [phase.x28, endpointAddress, endpointBytes] using args.x1)
      (by rw [args.x2]; rfl)
  refine ⟨t, _, body.append native, next, ?_, ?_, ?_⟩
  · rw [memory, args.mem]
    rfl
  · apply TraceVerified.append _ grant
    apply wrapper_pure_verified entry (by decide +kernel) phase.pc ready.live (by decide)
    intro op hit q
    simp only [endpointCode, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl <;> rfl
  · exact ⟨_, rfl, child⟩

theorem iv_advance {s v : State} {sha calls} (entry : Entry s sha calls) (phase : Phase s v 76) :
    let u := runDecoded firstDrawCode v
    ∃ t events, Replay s.pc v events t ∧ Phase s t 104 ∧
      u.mem = v.mem.write64 (sentAddress s) ((input s).clock + 1#64) ∧
      DrawResult s u.mem t.mem 72 ∧
      (∀ p, ¬(childStack s).Contains p → ¬(counterBytes s).Contains p →
        ¬(regionSlice (slotLoan s) 72 16).Contains p → t.mem.cells p = u.mem.cells p) ∧ TraceVerified s sha events ∧
      (∃ child, events = decodedEvents firstDrawCode v ++ child ∧
        RandomObservation s (runDecoded firstDrawCode v) sha calls 72 100 (-0x2434#64) child) := by
  dsimp only
  have read : v.mem.canRead (v.readReg64 .x28 + 24#64) 8 = true := by
    rw [phase.x28]
    exact phase.mem.keepsSharedRead entry (r := clockBytes s) (by simp [dataRegions])
      (by change 8 ≤ 8; decide)
  have write : v.mem.canWrite (v.readReg64 .x19 + 64#64) 8 = true := by
    rw [phase.x19]
    exact slot_writable entry phase.mem (off := 64) (len := 8) (by decide)
  have args := first_draw_arguments v read write
  have clock : v.mem.read64 (v.readReg64 .x28 + 24#64) = (input s).clock := by
    rw [phase.x28]
    exact phase.mem.keepsRead64 entry (r := clockBytes s) (by simp [dataRegions])
      (by change 8 ≤ 8; decide)
  have memory : (runDecoded firstDrawCode v).mem = v.mem.write64 (sentAddress s) ((input s).clock + 1#64) := by
    rw [args.mem, phase.x19, clock]
    rfl
  have frame : Frame s (v.mem.write64 (v.readReg64 .x19 + 64#64)
      (v.mem.read64 (v.readReg64 .x28 + 24#64) + 1#64)) := by
    rw [phase.x19]
    exact timestamp_frame entry phase.mem _
  obtain ⟨body, ready⟩ := after_linear entry phase (by decide +kernel) (by decide +kernel)
    args (first_registers v read write) frame (.writeWord _ _ _)
  obtain ⟨t, events, native, next, functional, footprint, _, grant, child⟩ :=
    random_stage (off := 100) (offset := 72) (delta := -0x2434#64)
      entry ready (by decide) (by decide) (by decide +kernel)
      (relative_call_adds s.pc).2.2.1
      (args.x0.trans phase.x21)
      (by simpa [phase.x19, regionSlice, slotLoan] using args.x1)
      args.x2
  exact ⟨t, _, body.append native, next, memory, functional, footprint,
    TraceVerified.append (wrapper_fragment_verified entry (by decide +kernel) phase.pc ready.live
      (by decide) (first_draw_data entry phase)) grant, _, rfl, child⟩

theorem protocol_advance {s v : State} {sha calls} (entry : Entry s sha calls) (phase : Phase s v 104) :
    ∃ t events, Replay s.pc v events t ∧ Phase s t 120 ∧
      t.mem = v.mem.writeBytes (challenge s + 88#64) (Copy.ARM64.readBytes v.mem (protocolAddress s.pc) 6) ∧
      t.readReg64 .x0 = challenge s + 94#64 ∧ TraceVerified s sha events ∧
      (∃ child, events = decodedEvents protocolCode v ++ child ∧
        CopyObservation s (runDecoded protocolCode v) (protocolBytes s.pc) 88 116 (-0x2714#64) child) := by
  have args := protocol_arguments v
  obtain ⟨body, ready⟩ := after_linear entry phase (by decide +kernel) (by decide +kernel)
    args (protocol_registers v _) phase.mem (.refl _)
  have protocol : (runDecoded protocolCode v).readReg64 .x1 = (protocolBytes s.pc).base := by
    rw [args.x1, phase.pc]
    change site s.pc 104 + 4#64 + (-0x165c#64) = protocolAddress s.pc
    rw [show site s.pc 104 + 4#64 = site s.pc 108 by unfold site; bv_omega]
    exact (relative_call_adds s.pc).2.2.2.2.2.2.2.2
  obtain ⟨t, trace, native, next, memory, advanced, _, _, grant, child⟩ :=
    copy_stage (off := 116) (offset := 88) (src := protocolBytes s.pc) (delta := -0x2714#64)
      entry ready (by simp [dataRegions]) (by change 88 + 6 ≤ 135; decide)
      (by decide) (by decide) (by decide +kernel)
      (relative_call_adds s.pc).2.2.2.1 (by simpa [phase.x19, regionSlice, slotLoan] using args.x0)
      protocol (by rw [args.x2]; rfl)
  refine ⟨t, _, body.append native, next, ?_, ?_, ?_, ?_⟩
  · rw [memory, args.mem]
    rfl
  · rw [advanced]
    change challenge s + 88#64 + 6#64 = _
    bv_omega
  · apply TraceVerified.append _ grant
    apply wrapper_pure_verified entry (by decide +kernel) phase.pc ready.live (by decide)
    intro op hit q
    simp only [protocolCode, protocolSetup, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl <;> rfl
  · exact ⟨_, rfl, child⟩

end Discv5.ChallengeNew.ARM64
