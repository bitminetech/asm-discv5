import ImportedProofs.Discv5HashX86_64.Audit

namespace Discv5.Hash.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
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

def prologueEvents (base frame : Val) : List Event :=
  [(base + 0#64, (save .rbx 1), [⟨true, frame + BitVec.ofNat 64 384, 8⟩]),
   (base + 1#64, (save .rbp 1), [⟨true, frame + BitVec.ofNat 64 376, 8⟩]),
   (base + 2#64, (save .r12 2), [⟨true, frame + BitVec.ofNat 64 368, 8⟩]),
   (base + 4#64, (save .r13 2), [⟨true, frame + BitVec.ofNat 64 360, 8⟩]),
   (base + 6#64, (save .r14 2), [⟨true, frame + BitVec.ofNat 64 352, 8⟩]),
   (base + 8#64, (save .r15 2), [⟨true, frame + BitVec.ofNat 64 344, 8⟩]),
   (base + 10#64, (allocate), []),
   (base + 17#64, (move .rbx .rdx), []),
   (base + 20#64, (move .rbp .rcx), []),
   (base + 23#64, (header 0 328 8), [⟨true, frame + BitVec.ofNat 64 0, 8⟩]),
   (base + 31#64, (header 8 24 9), [⟨true, frame + BitVec.ofNat 64 8, 8⟩]),
   (base + 40#64, (writeCount), [⟨true, frame + BitVec.ofNat 64 16, 8⟩]),
   (base + 45#64, (move .rcx .rsi), []),
   (base + 48#64, (move .rsi .rdi), []),
   (base + 51#64, (payload), [])]

theorem audited_setup {base sha keccak : Val} {s : Cpu} {n : Nat} (shaWord keccakWord : UInt32)
    (regions : WrapperRegions base sha keccak s n) (direction : s.flags.df = false)
    (live : s.ms = none) (start : s.rip = base)
    (loaded : imageLoaded base s.mem shaWord keccakWord)
    (outside : ∀ i < extent, 392 ≤ (base + BitVec.ofNat 64 i - localBase s).toNat) :
    LocalPath base s (prologueEvents base (localBase s)) (setup s) ∧
      (∀ e ∈ prologueEvents base (localBase s), AllowedEvent (scope s n base sha keccak) e) := by
  let c0 := s
  have live0 : c0.ms = none := live
  have pc0 : c0.rip = base + 0#64 := by simpa using start
  have pm0 : imageLoaded base c0.mem shaWord keccakWord := loaded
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
  have pm1 : imageLoaded base c1.mem shaWord keccakWord := by
    simp only [c1, e1, sp0]
    have pointer : (s.regs.get .rsp - 8#64) =
        localBase s + BitVec.ofNat 64 384 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c0.mem _ 384 shaWord keccakWord pm0 (by decide) outside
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
  have pm2 : imageLoaded base c2.mem shaWord keccakWord := by
    simp only [c2, e2, sp1]
    have pointer : (s.regs.get .rsp - 8#64 - 8#64) =
        localBase s + BitVec.ofNat 64 376 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c1.mem _ 376 shaWord keccakWord pm1 (by decide) outside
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
  have pm3 : imageLoaded base c3.mem shaWord keccakWord := by
    simp only [c3, e3, sp2]
    have pointer : (s.regs.get .rsp - 16#64 - 8#64) =
        localBase s + BitVec.ofNat 64 368 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c2.mem _ 368 shaWord keccakWord pm2 (by decide) outside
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
  have pm4 : imageLoaded base c4.mem shaWord keccakWord := by
    simp only [c4, e4, sp3]
    have pointer : (s.regs.get .rsp - 24#64 - 8#64) =
        localBase s + BitVec.ofNat 64 360 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c3.mem _ 360 shaWord keccakWord pm3 (by decide) outside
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
  have pm5 : imageLoaded base c5.mem shaWord keccakWord := by
    simp only [c5, e5, sp4]
    have pointer : (s.regs.get .rsp - 32#64 - 8#64) =
        localBase s + BitVec.ofNat 64 352 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c4.mem _ 352 shaWord keccakWord pm4 (by decide) outside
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
  have pm6 : imageLoaded base c6.mem shaWord keccakWord := by
    simp only [c6, e6, sp5]
    have pointer : (s.regs.get .rsp - 40#64 - 8#64) =
        localBase s + BitVec.ofNat 64 344 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c5.mem _ 344 shaWord keccakWord pm5 (by decide) outside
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
  have pm7 : imageLoaded base c7.mem shaWord keccakWord := by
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
  have pm8 : imageLoaded base c8.mem shaWord keccakWord := by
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
  have pm9 : imageLoaded base c9.mem shaWord keccakWord := by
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
  have pm10 : imageLoaded base c10.mem shaWord keccakWord := by
    simp only [c10, e10, sp9]
    change imageLoaded base (c9.mem.writeSize .q (s.regs.get .rsp - 392#64 + 0#64) 328) shaWord keccakWord
    have pointer : (s.regs.get .rsp - 392#64 + 0#64) =
        localBase s + BitVec.ofNat 64 0 := rfl
    rw [pointer]
    exact loaded_write_word base (localBase s) c9.mem _ 0 shaWord keccakWord pm9 (by decide) outside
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
  have pm11 : imageLoaded base c11.mem shaWord keccakWord := by
    simp only [c11, e11, sp10]
    change imageLoaded base (c10.mem.writeSize .q (s.regs.get .rsp - 392#64 + 8#64) 24) shaWord keccakWord
    have pointer : (s.regs.get .rsp - 392#64 + 8#64) =
        localBase s + BitVec.ofNat 64 8 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c10.mem _ 8 shaWord keccakWord pm10 (by decide) outside
  let c12 := step (writeCount) c11
  have e12 := count_step c11 live11
  have fetch11 : fetch base c11 = some (writeCount) := by
    rw [fetched_at (offset := 40) (by decide) (by decide) pc11 pm11, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[11]?) setup_decode
    change some (decode archive 40) = some (some (writeCount)) at decoded
    exact Option.some.inj decoded
  have live12 : c12.ms = none := by simp [c12, e12, live11]
  have pc12 : c12.rip = base + 45#64 := by simp [c12, e12, pc11, BitVec.add_assoc]
  have pm12 : imageLoaded base c12.mem shaWord keccakWord := by
    simp only [c12, e12, sp11]
    have pointer : (s.regs.get .rsp - 392#64 + 16#64) =
        localBase s + BitVec.ofNat 64 16 := by
      simp [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [pointer]
    exact loaded_write_word base (localBase s) c11.mem _ 16 shaWord keccakWord pm11 (by decide) outside
  let c13 := step (move .rcx .rsi) c12
  have e13 := move_step c12 live12 .rcx .rsi
  have fetch12 : fetch base c12 = some (move .rcx .rsi) := by
    rw [fetched_at (offset := 45) (by decide) (by decide) pc12 pm12, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[12]?) setup_decode
    change some (decode archive 45) = some (some (move .rcx .rsi)) at decoded
    exact Option.some.inj decoded
  have live13 : c13.ms = none := by simp [c13, e13, live12]
  have pc13 : c13.rip = base + 48#64 := by simp [c13, e13, pc12, BitVec.add_assoc]
  have pm13 : imageLoaded base c13.mem shaWord keccakWord := by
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
  have pm14 : imageLoaded base c14.mem shaWord keccakWord := by
    simpa only [c14, e14] using pm13
  let c15 := step (payload) c14
  have fetch14 : fetch base c14 = some (payload) := by
    rw [fetched_at (offset := 51) (by decide) (by decide) pc14 pm14, image_prologue _ _ _ (by decide)]
    have decoded := congrArg (fun code : List (Option Instr) => code[14]?) setup_decode
    change some (decode archive 51) = some (some (payload)) at decoded
    exact Option.some.inj decoded
  have code0 : LocallySupported (save .rbx 1) := .scalar ⟨.push .rbx, rfl⟩
  have df0 : c0.flags.df = false := direction
  have data0 : accesses (save .rbx 1) c0 = some [⟨true, localBase s + BitVec.ofNat 64 384, 8⟩] := by
    simp [accesses, Crypto.X86_64.dataAccesses, save, sp0, localBase,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have owned0 : AllowedEvent (scope s n base sha keccak) (c0.rip, (save .rbx 1), [⟨true, localBase s + BitVec.ofNat 64 384, 8⟩]) := by
    rw [pc0]
    exact stack_write_owned (off := 0) (stackOff := 384) (width := 8) (i := (save .rbx 1)) regions (by decide) (by decide)
  have code1 : LocallySupported (save .rbp 1) := .scalar ⟨.push .rbp, rfl⟩
  have df1 : c1.flags.df = false := by simp [c1, e1, df0]
  have data1 : accesses (save .rbp 1) c1 = some [⟨true, localBase s + BitVec.ofNat 64 376, 8⟩] := by
    simp [accesses, Crypto.X86_64.dataAccesses, save, sp1, localBase,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have owned1 : AllowedEvent (scope s n base sha keccak) (c1.rip, (save .rbp 1), [⟨true, localBase s + BitVec.ofNat 64 376, 8⟩]) := by
    rw [pc1]
    exact stack_write_owned (off := 1) (stackOff := 376) (width := 8) (i := (save .rbp 1)) regions (by decide) (by decide)
  have code2 : LocallySupported (save .r12 2) := .scalar ⟨.push .r12, rfl⟩
  have df2 : c2.flags.df = false := by simp [c2, e2, df1]
  have data2 : accesses (save .r12 2) c2 = some [⟨true, localBase s + BitVec.ofNat 64 368, 8⟩] := by
    simp [accesses, Crypto.X86_64.dataAccesses, save, sp2, localBase,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have owned2 : AllowedEvent (scope s n base sha keccak) (c2.rip, (save .r12 2), [⟨true, localBase s + BitVec.ofNat 64 368, 8⟩]) := by
    rw [pc2]
    exact stack_write_owned (off := 2) (stackOff := 368) (width := 8) (i := (save .r12 2)) regions (by decide) (by decide)
  have code3 : LocallySupported (save .r13 2) := .scalar ⟨.push .r13, rfl⟩
  have df3 : c3.flags.df = false := by simp [c3, e3, df2]
  have data3 : accesses (save .r13 2) c3 = some [⟨true, localBase s + BitVec.ofNat 64 360, 8⟩] := by
    simp [accesses, Crypto.X86_64.dataAccesses, save, sp3, localBase,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have owned3 : AllowedEvent (scope s n base sha keccak) (c3.rip, (save .r13 2), [⟨true, localBase s + BitVec.ofNat 64 360, 8⟩]) := by
    rw [pc3]
    exact stack_write_owned (off := 4) (stackOff := 360) (width := 8) (i := (save .r13 2)) regions (by decide) (by decide)
  have code4 : LocallySupported (save .r14 2) := .scalar ⟨.push .r14, rfl⟩
  have df4 : c4.flags.df = false := by simp [c4, e4, df3]
  have data4 : accesses (save .r14 2) c4 = some [⟨true, localBase s + BitVec.ofNat 64 352, 8⟩] := by
    simp [accesses, Crypto.X86_64.dataAccesses, save, sp4, localBase,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have owned4 : AllowedEvent (scope s n base sha keccak) (c4.rip, (save .r14 2), [⟨true, localBase s + BitVec.ofNat 64 352, 8⟩]) := by
    rw [pc4]
    exact stack_write_owned (off := 6) (stackOff := 352) (width := 8) (i := (save .r14 2)) regions (by decide) (by decide)
  have code5 : LocallySupported (save .r15 2) := .scalar ⟨.push .r15, rfl⟩
  have df5 : c5.flags.df = false := by simp [c5, e5, df4]
  have data5 : accesses (save .r15 2) c5 = some [⟨true, localBase s + BitVec.ofNat 64 344, 8⟩] := by
    simp [accesses, Crypto.X86_64.dataAccesses, save, sp5, localBase,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have owned5 : AllowedEvent (scope s n base sha keccak) (c5.rip, (save .r15 2), [⟨true, localBase s + BitVec.ofNat 64 344, 8⟩]) := by
    rw [pc5]
    exact stack_write_owned (off := 8) (stackOff := 344) (width := 8) (i := (save .r15 2)) regions (by decide) (by decide)
  have code6 : LocallySupported (allocate) := .scalar ⟨.bin .sub .q (.reg .rsp) (.imm 344), rfl⟩
  have df6 : c6.flags.df = false := by simp [c6, e6, df5]
  have data6 : accesses (allocate) c6 = some [] := by
    rfl
  have owned6 : AllowedEvent (scope s n base sha keccak) (c6.rip, (allocate), []) := by
    rw [pc6]
    exact quiet_owned (off := 10) (i := (allocate)) regions (by decide)
  have code7 : LocallySupported (move .rbx .rdx) := .scalar ⟨.mov .q (.reg .rbx) (.reg .rdx), rfl⟩
  have df7 : c7.flags.df = false := by simp [c7, e7, df6, Flags.sub, Flags.subResult, Flags.fromResult]
  have data7 : accesses (move .rbx .rdx) c7 = some [] := by
    rfl
  have owned7 : AllowedEvent (scope s n base sha keccak) (c7.rip, (move .rbx .rdx), []) := by
    rw [pc7]
    exact quiet_owned (off := 17) (i := (move .rbx .rdx)) regions (by decide)
  have code8 : LocallySupported (move .rbp .rcx) := .scalar ⟨.mov .q (.reg .rbp) (.reg .rcx), rfl⟩
  have df8 : c8.flags.df = false := by simp [c8, e8, df7]
  have data8 : accesses (move .rbp .rcx) c8 = some [] := by
    rfl
  have owned8 : AllowedEvent (scope s n base sha keccak) (c8.rip, (move .rbp .rcx), []) := by
    rw [pc8]
    exact quiet_owned (off := 20) (i := (move .rbp .rcx)) regions (by decide)
  have code9 : LocallySupported (header 0 328 8) := .scalar ⟨.mov .q (.mem (adr .rsp 0)) (.imm 328), rfl⟩
  have df9 : c9.flags.df = false := by simp [c9, e9, df8]
  have data9 : accesses (header 0 328 8) c9 = some [⟨true, localBase s + BitVec.ofNat 64 0, 8⟩] := by
    simp [accesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      header, sp9, localBase, adr, Ea.addr, Ea.offset, Size.bytes]
  have owned9 : AllowedEvent (scope s n base sha keccak) (c9.rip, (header 0 328 8), [⟨true, localBase s + BitVec.ofNat 64 0, 8⟩]) := by
    rw [pc9]
    exact stack_write_owned (off := 23) (stackOff := 0) (width := 8) (i := (header 0 328 8)) regions (by decide) (by decide)
  have code10 : LocallySupported (header 8 24 9) := .scalar ⟨.mov .q (.mem (adr .rsp 8)) (.imm 24), rfl⟩
  have df10 : c10.flags.df = false := by simp [c10, e10, df9]
  have data10 : accesses (header 8 24 9) c10 = some [⟨true, localBase s + BitVec.ofNat 64 8, 8⟩] := by
    simp [accesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      header, sp10, localBase, adr, Ea.addr, Ea.offset, Size.bytes]
  have owned10 : AllowedEvent (scope s n base sha keccak) (c10.rip, (header 8 24 9), [⟨true, localBase s + BitVec.ofNat 64 8, 8⟩]) := by
    rw [pc10]
    exact stack_write_owned (off := 31) (stackOff := 8) (width := 8) (i := (header 8 24 9)) regions (by decide) (by decide)
  have code11 : LocallySupported (writeCount) := .scalar ⟨.mov .q (.mem (adr .rsp 16)) (.reg .rsi), rfl⟩
  have df11 : c11.flags.df = false := by simp [c11, e11, df10]
  have data11 : accesses (writeCount) c11 = some [⟨true, localBase s + BitVec.ofNat 64 16, 8⟩] := by
    simp [accesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      writeCount, sp11, localBase, adr, Ea.addr, Ea.offset, Size.bytes]
  have owned11 : AllowedEvent (scope s n base sha keccak) (c11.rip, (writeCount), [⟨true, localBase s + BitVec.ofNat 64 16, 8⟩]) := by
    rw [pc11]
    exact stack_write_owned (off := 40) (stackOff := 16) (width := 8) (i := (writeCount)) regions (by decide) (by decide)
  have code12 : LocallySupported (move .rcx .rsi) := .scalar ⟨.mov .q (.reg .rcx) (.reg .rsi), rfl⟩
  have df12 : c12.flags.df = false := by simp [c12, e12, df11]
  have data12 : accesses (move .rcx .rsi) c12 = some [] := by
    rfl
  have owned12 : AllowedEvent (scope s n base sha keccak) (c12.rip, (move .rcx .rsi), []) := by
    rw [pc12]
    exact quiet_owned (off := 45) (i := (move .rcx .rsi)) regions (by decide)
  have code13 : LocallySupported (move .rsi .rdi) := .scalar ⟨.mov .q (.reg .rsi) (.reg .rdi), rfl⟩
  have df13 : c13.flags.df = false := by simp [c13, e13, df12]
  have data13 : accesses (move .rsi .rdi) c13 = some [] := by
    rfl
  have owned13 : AllowedEvent (scope s n base sha keccak) (c13.rip, (move .rsi .rdi), []) := by
    rw [pc13]
    exact quiet_owned (off := 48) (i := (move .rsi .rdi)) regions (by decide)
  have code14 : LocallySupported (payload) := .scalar ⟨.lea .q .rdi (adr .rsp 24), rfl⟩
  have df14 : c14.flags.df = false := by simp [c14, e14, df13]
  have data14 : accesses (payload) c14 = some [] := by
    rfl
  have owned14 : AllowedEvent (scope s n base sha keccak) (c14.rip, (payload), []) := by
    rw [pc14]
    exact quiet_owned (off := 51) (i := (payload)) regions (by decide)
  have prepared : c15 = setup s := rfl
  rw [← prepared]
  have path : LocalPath base s
      [(c0.rip, (save .rbx 1), [⟨true, localBase s + BitVec.ofNat 64 384, 8⟩]),
       (c1.rip, (save .rbp 1), [⟨true, localBase s + BitVec.ofNat 64 376, 8⟩]),
       (c2.rip, (save .r12 2), [⟨true, localBase s + BitVec.ofNat 64 368, 8⟩]),
       (c3.rip, (save .r13 2), [⟨true, localBase s + BitVec.ofNat 64 360, 8⟩]),
       (c4.rip, (save .r14 2), [⟨true, localBase s + BitVec.ofNat 64 352, 8⟩]),
       (c5.rip, (save .r15 2), [⟨true, localBase s + BitVec.ofNat 64 344, 8⟩]),
       (c6.rip, (allocate), []),
       (c7.rip, (move .rbx .rdx), []),
       (c8.rip, (move .rbp .rcx), []),
       (c9.rip, (header 0 328 8), [⟨true, localBase s + BitVec.ofNat 64 0, 8⟩]),
       (c10.rip, (header 8 24 9), [⟨true, localBase s + BitVec.ofNat 64 8, 8⟩]),
       (c11.rip, (writeCount), [⟨true, localBase s + BitVec.ofNat 64 16, 8⟩]),
       (c12.rip, (move .rcx .rsi), []),
       (c13.rip, (move .rsi .rdi), []),
       (c14.rip, (payload), [])] c15 :=
    .step live0 df0 code0 fetch0 data0 (.step live1 df1 code1 fetch1 data1 (.step live2 df2 code2 fetch2 data2 (.step live3 df3 code3 fetch3 data3 (.step live4 df4 code4 fetch4 data4 (.step live5 df5 code5 fetch5 data5 (.step live6 df6 code6 fetch6 data6 (.step live7 df7 code7 fetch7 data7 (.step live8 df8 code8 fetch8 data8 (.step live9 df9 code9 fetch9 data9 (.step live10 df10 code10 fetch10 data10 (.step live11 df11 code11 fetch11 data11 (.step live12 df12 code12 fetch12 data12 (.step live13 df13 code13 fetch13 data13 (.step live14 df14 code14 fetch14 data14 (.done _)))))))))))))))
  refine ⟨?_, ?_⟩
  · simpa only [prologueEvents, pc0, pc1, pc2, pc3, pc4, pc5, pc6, pc7, pc8, pc9, pc10, pc11, pc12, pc13, pc14] using path
  intro e member
  simp only [prologueEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [pc0] using owned0
  · simpa only [pc1] using owned1
  · simpa only [pc2] using owned2
  · simpa only [pc3] using owned3
  · simpa only [pc4] using owned4
  · simpa only [pc5] using owned5
  · simpa only [pc6] using owned6
  · simpa only [pc7] using owned7
  · simpa only [pc8] using owned8
  · simpa only [pc9] using owned9
  · simpa only [pc10] using owned10
  · simpa only [pc11] using owned11
  · simpa only [pc12] using owned12
  · simpa only [pc13] using owned13
  · simpa only [pc14] using owned14

end Discv5.Hash.X86_64
