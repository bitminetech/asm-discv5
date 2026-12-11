import ImportedProofs.Discv5HashX86_64.Payload

namespace Discv5.Hash.X86_64

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option cbv.warning false
attribute [local irreducible] Mem.readSize Mem.writeSize

private theorem loaded_write_word (base localAddr : Val) (m : Mem) (value : Val) (off : Nat)
    (sha keccak : UInt32) (loaded : imageLoaded base m sha keccak)
    (bound : off + 8 ≤ 392)
    (outside : ∀ i < extent, 392 ≤ (base + BitVec.ofNat 64 i - localAddr).toNat) :
    imageLoaded base (m.writeSize .q (localAddr + BitVec.ofNat 64 off) value) sha keccak := by
  unfold imageLoaded readImage at loaded ⊢
  rw [← loaded]
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i member
  exact congrArg UInt8.ofBitVec (local_write_outside m localAddr _ value off bound
    (outside i (List.mem_range.mp member)))

theorem fetched_setup (base : Val) (s : Cpu) (sha keccak : UInt32)
    (live : s.ms = none) (start : s.rip = base)
    (loaded : imageLoaded base s.mem sha keccak)
    (outside : ∀ i < extent, 392 ≤ (base + BitVec.ofNat 64 i - localBase s).toNat) :
    DispatchTrace base s setupInstructions (setup s) ∧ imageLoaded base (setup s).mem sha keccak := by
  let c0 := s
  have live0 : c0.ms = none := live
  have pc0 : c0.rip = base + 0#64 := by simpa using start
  have pm0 : imageLoaded base c0.mem sha keccak := loaded
  have sp0 : c0.regs.get .rsp = s.regs.get .rsp := rfl
  let c1 := step (save .rbx 1) c0
  have e1 := save_step c0 live0 .rbx 1
  have fetch0 : fetch base c0 = some (save .rbx 1) := by
    rw [fetched_at (offset := 0) (by decide) (by decide) pc0 pm0, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[0]?) setup_decode
    change some (decode archive 0) = some (some (save .rbx 1)) at decoded
    exact Option.some.inj decoded
  have live1 : c1.ms = none := by simp [c1, e1, live0]
  have pc1 : c1.rip = base + 1#64 := by simp [c1, e1, pc0]
  have sp1 : c1.regs.get .rsp = s.regs.get .rsp - 8#64 := by
    simp [c1, e1, sp0, BitVec.sub_eq_add_neg]
  have pm1 : imageLoaded base c1.mem sha keccak := by
    simp only [c1, e1, sp0]
    have pointer : (s.regs.get .rsp - 8#64) =
        localBase s + BitVec.ofNat 64 384 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c0.mem _ 384 sha keccak pm0 (by decide) outside
  let c2 := step (save .rbp 1) c1
  have e2 := save_step c1 live1 .rbp 1
  have fetch1 : fetch base c1 = some (save .rbp 1) := by
    rw [fetched_at (offset := 1) (by decide) (by decide) pc1 pm1, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[1]?) setup_decode
    change some (decode archive 1) = some (some (save .rbp 1)) at decoded
    exact Option.some.inj decoded
  have live2 : c2.ms = none := by simp [c2, e2, live1]
  have pc2 : c2.rip = base + 2#64 := by simp [c2, e2, pc1, BitVec.add_assoc]
  have sp2 : c2.regs.get .rsp = s.regs.get .rsp - 16#64 := by
    simp [c2, e2, sp1, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have pm2 : imageLoaded base c2.mem sha keccak := by
    simp only [c2, e2, sp1]
    have pointer : (s.regs.get .rsp - 8#64 - 8#64) =
        localBase s + BitVec.ofNat 64 376 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c1.mem _ 376 sha keccak pm1 (by decide) outside
  let c3 := step (save .r12 2) c2
  have e3 := save_step c2 live2 .r12 2
  have fetch2 : fetch base c2 = some (save .r12 2) := by
    rw [fetched_at (offset := 2) (by decide) (by decide) pc2 pm2, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[2]?) setup_decode
    change some (decode archive 2) = some (some (save .r12 2)) at decoded
    exact Option.some.inj decoded
  have live3 : c3.ms = none := by simp [c3, e3, live2]
  have pc3 : c3.rip = base + 4#64 := by simp [c3, e3, pc2, BitVec.add_assoc]
  have sp3 : c3.regs.get .rsp = s.regs.get .rsp - 24#64 := by
    simp [c3, e3, sp2, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have pm3 : imageLoaded base c3.mem sha keccak := by
    simp only [c3, e3, sp2]
    have pointer : (s.regs.get .rsp - 16#64 - 8#64) =
        localBase s + BitVec.ofNat 64 368 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c2.mem _ 368 sha keccak pm2 (by decide) outside
  let c4 := step (save .r13 2) c3
  have e4 := save_step c3 live3 .r13 2
  have fetch3 : fetch base c3 = some (save .r13 2) := by
    rw [fetched_at (offset := 4) (by decide) (by decide) pc3 pm3, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[3]?) setup_decode
    change some (decode archive 4) = some (some (save .r13 2)) at decoded
    exact Option.some.inj decoded
  have live4 : c4.ms = none := by simp [c4, e4, live3]
  have pc4 : c4.rip = base + 6#64 := by simp [c4, e4, pc3, BitVec.add_assoc]
  have sp4 : c4.regs.get .rsp = s.regs.get .rsp - 32#64 := by
    simp [c4, e4, sp3, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have pm4 : imageLoaded base c4.mem sha keccak := by
    simp only [c4, e4, sp3]
    have pointer : (s.regs.get .rsp - 24#64 - 8#64) =
        localBase s + BitVec.ofNat 64 360 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c3.mem _ 360 sha keccak pm3 (by decide) outside
  let c5 := step (save .r14 2) c4
  have e5 := save_step c4 live4 .r14 2
  have fetch4 : fetch base c4 = some (save .r14 2) := by
    rw [fetched_at (offset := 6) (by decide) (by decide) pc4 pm4, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[4]?) setup_decode
    change some (decode archive 6) = some (some (save .r14 2)) at decoded
    exact Option.some.inj decoded
  have live5 : c5.ms = none := by simp [c5, e5, live4]
  have pc5 : c5.rip = base + 8#64 := by simp [c5, e5, pc4, BitVec.add_assoc]
  have sp5 : c5.regs.get .rsp = s.regs.get .rsp - 40#64 := by
    simp [c5, e5, sp4, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have pm5 : imageLoaded base c5.mem sha keccak := by
    simp only [c5, e5, sp4]
    have pointer : (s.regs.get .rsp - 32#64 - 8#64) =
        localBase s + BitVec.ofNat 64 352 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c4.mem _ 352 sha keccak pm4 (by decide) outside
  let c6 := step (save .r15 2) c5
  have e6 := save_step c5 live5 .r15 2
  have fetch5 : fetch base c5 = some (save .r15 2) := by
    rw [fetched_at (offset := 8) (by decide) (by decide) pc5 pm5, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[5]?) setup_decode
    change some (decode archive 8) = some (some (save .r15 2)) at decoded
    exact Option.some.inj decoded
  have live6 : c6.ms = none := by simp [c6, e6, live5]
  have pc6 : c6.rip = base + 10#64 := by simp [c6, e6, pc5, BitVec.add_assoc]
  have sp6 : c6.regs.get .rsp = s.regs.get .rsp - 48#64 := by
    simp [c6, e6, sp5, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have pm6 : imageLoaded base c6.mem sha keccak := by
    simp only [c6, e6, sp5]
    have pointer : (s.regs.get .rsp - 40#64 - 8#64) =
        localBase s + BitVec.ofNat 64 344 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c5.mem _ 344 sha keccak pm5 (by decide) outside
  let c7 := step (allocate) c6
  have e7 := allocate_step c6 live6
  have fetch6 : fetch base c6 = some (allocate) := by
    rw [fetched_at (offset := 10) (by decide) (by decide) pc6 pm6, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[6]?) setup_decode
    change some (decode archive 10) = some (some (allocate)) at decoded
    exact Option.some.inj decoded
  have live7 : c7.ms = none := by simp [c7, e7, live6]
  have pc7 : c7.rip = base + 17#64 := by simp [c7, e7, pc6, BitVec.add_assoc]
  have sp7 : c7.regs.get .rsp = s.regs.get .rsp - 392#64 := by
    simp [c7, e7, sp6, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have pm7 : imageLoaded base c7.mem sha keccak := by
    simpa only [c7, e7] using pm6
  let c8 := step (move .rbx .rdx) c7
  have e8 := move_step c7 live7 .rbx .rdx
  have fetch7 : fetch base c7 = some (move .rbx .rdx) := by
    rw [fetched_at (offset := 17) (by decide) (by decide) pc7 pm7, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[7]?) setup_decode
    change some (decode archive 17) = some (some (move .rbx .rdx)) at decoded
    exact Option.some.inj decoded
  have live8 : c8.ms = none := by simp [c8, e8, live7]
  have pc8 : c8.rip = base + 20#64 := by simp [c8, e8, pc7, BitVec.add_assoc]
  have sp8 : c8.regs.get .rsp = s.regs.get .rsp - 392#64 := by
    simp [c8, e8, sp7, Regs.get_set_ne]
  have pm8 : imageLoaded base c8.mem sha keccak := by
    simpa only [c8, e8] using pm7
  let c9 := step (move .rbp .rcx) c8
  have e9 := move_step c8 live8 .rbp .rcx
  have fetch8 : fetch base c8 = some (move .rbp .rcx) := by
    rw [fetched_at (offset := 20) (by decide) (by decide) pc8 pm8, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[8]?) setup_decode
    change some (decode archive 20) = some (some (move .rbp .rcx)) at decoded
    exact Option.some.inj decoded
  have live9 : c9.ms = none := by simp [c9, e9, live8]
  have pc9 : c9.rip = base + 23#64 := by simp [c9, e9, pc8, BitVec.add_assoc]
  have sp9 : c9.regs.get .rsp = s.regs.get .rsp - 392#64 := by
    simp [c9, e9, sp8, Regs.get_set_ne]
  have pm9 : imageLoaded base c9.mem sha keccak := by
    simpa only [c9, e9] using pm8
  let c10 := step (header 0 328 8) c9
  have e10 := header_step c9 live9 0 328 8
  have fetch9 : fetch base c9 = some (header 0 328 8) := by
    rw [fetched_at (offset := 23) (by decide) (by decide) pc9 pm9, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[9]?) setup_decode
    change some (decode archive 23) = some (some (header 0 328 8)) at decoded
    exact Option.some.inj decoded
  have live10 : c10.ms = none := by simp [c10, e10, live9]
  have pc10 : c10.rip = base + 31#64 := by simp [c10, e10, pc9, BitVec.add_assoc]
  have sp10 : c10.regs.get .rsp = s.regs.get .rsp - 392#64 := by
    simp [c10, e10, sp9]
  have pm10 : imageLoaded base c10.mem sha keccak := by
    simp only [c10, e10, sp9]
    change imageLoaded base (c9.mem.writeSize .q (s.regs.get .rsp - 392#64 + 0#64) 328) sha keccak
    have pointer : (s.regs.get .rsp - 392#64 + 0#64) =
        localBase s + BitVec.ofNat 64 0 := rfl
    rw [pointer]
    exact loaded_write_word base (localBase s) c9.mem _ 0 sha keccak pm9 (by decide) outside
  let c11 := step (header 8 24 9) c10
  have e11 := header_step c10 live10 8 24 9
  have fetch10 : fetch base c10 = some (header 8 24 9) := by
    rw [fetched_at (offset := 31) (by decide) (by decide) pc10 pm10, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[10]?) setup_decode
    change some (decode archive 31) = some (some (header 8 24 9)) at decoded
    exact Option.some.inj decoded
  have live11 : c11.ms = none := by simp [c11, e11, live10]
  have pc11 : c11.rip = base + 40#64 := by simp [c11, e11, pc10, BitVec.add_assoc]
  have sp11 : c11.regs.get .rsp = s.regs.get .rsp - 392#64 := by
    simp [c11, e11, sp10]
  have pm11 : imageLoaded base c11.mem sha keccak := by
    simp only [c11, e11, sp10]
    change imageLoaded base (c10.mem.writeSize .q (s.regs.get .rsp - 392#64 + 8#64) 24) sha keccak
    have pointer : (s.regs.get .rsp - 392#64 + 8#64) =
        localBase s + BitVec.ofNat 64 8 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c10.mem _ 8 sha keccak pm10 (by decide) outside
  let c12 := step (writeCount) c11
  have e12 := count_step c11 live11
  have fetch11 : fetch base c11 = some (writeCount) := by
    rw [fetched_at (offset := 40) (by decide) (by decide) pc11 pm11, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[11]?) setup_decode
    change some (decode archive 40) = some (some (writeCount)) at decoded
    exact Option.some.inj decoded
  have live12 : c12.ms = none := by simp [c12, e12, live11]
  have pc12 : c12.rip = base + 45#64 := by simp [c12, e12, pc11, BitVec.add_assoc]
  have pm12 : imageLoaded base c12.mem sha keccak := by
    simp only [c12, e12, sp11]
    have pointer : (s.regs.get .rsp - 392#64 + 16#64) =
        localBase s + BitVec.ofNat 64 16 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c11.mem _ 16 sha keccak pm11 (by decide) outside
  let c13 := step (move .rcx .rsi) c12
  have e13 := move_step c12 live12 .rcx .rsi
  have fetch12 : fetch base c12 = some (move .rcx .rsi) := by
    rw [fetched_at (offset := 45) (by decide) (by decide) pc12 pm12, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[12]?) setup_decode
    change some (decode archive 45) = some (some (move .rcx .rsi)) at decoded
    exact Option.some.inj decoded
  have live13 : c13.ms = none := by simp [c13, e13, live12]
  have pc13 : c13.rip = base + 48#64 := by simp [c13, e13, pc12, BitVec.add_assoc]
  have pm13 : imageLoaded base c13.mem sha keccak := by
    simpa only [c13, e13] using pm12
  let c14 := step (move .rsi .rdi) c13
  have e14 := move_step c13 live13 .rsi .rdi
  have fetch13 : fetch base c13 = some (move .rsi .rdi) := by
    rw [fetched_at (offset := 48) (by decide) (by decide) pc13 pm13, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[13]?) setup_decode
    change some (decode archive 48) = some (some (move .rsi .rdi)) at decoded
    exact Option.some.inj decoded
  have live14 : c14.ms = none := by simp [c14, e14, live13]
  have pc14 : c14.rip = base + 51#64 := by simp [c14, e14, pc13, BitVec.add_assoc]
  have pm14 : imageLoaded base c14.mem sha keccak := by
    simpa only [c14, e14] using pm13
  let c15 := step (payload) c14
  have e15 := payload_step c14 live14
  have fetch14 : fetch base c14 = some (payload) := by
    rw [fetched_at (offset := 51) (by decide) (by decide) pc14 pm14, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[14]?) setup_decode
    change some (decode archive 51) = some (some (payload)) at decoded
    exact Option.some.inj decoded
  have pm15 : imageLoaded base c15.mem sha keccak := by
    simpa only [c15, e15] using pm14
  refine ⟨.cons fetch0 (.cons fetch1 (.cons fetch2 (.cons fetch3 (.cons fetch4 (.cons fetch5 (.cons fetch6 (.cons fetch7 (.cons fetch8 (.cons fetch9 (.cons fetch10 (.cons fetch11 (.cons fetch12 (.cons fetch13 (.cons fetch14 (.nil _))))))))))))))), pm15⟩

end Discv5.Hash.X86_64
