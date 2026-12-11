import ImportedProofs.Discv5HashX86_64.Keccak
import Proofs.HMACSHA256.X86Return

namespace Discv5.Hash.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (returnCode restoredState release_step releaseFrame pop_step
  popInstruction restoreSlot return_run restored_stack_and_link restored_register)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem image_between_calls (sha keccak : UInt32) (i : Nat) (first : 74 ≤ i) (last : i < 77) :
    (image sha keccak)[i]? = archive[i]? := by
  have byteSize (word : UInt32) : (bytes32 word).size = 4 := by simp [bytes32]
  unfold image
  rw [Array.getElem?_append_right (by change 70 ≤ i; omega)]
  rw [Array.getElem?_append_right (by rw [byteSize]; change 4 ≤ i - 70; omega)]
  rw [Array.getElem?_append_left (by change i - 70 - 4 < 3; omega)]
  rw [Array.getElem?_extract]
  have normalize : i - (archive.extract 0 70).size - (bytes32 sha).size = i - 74 := by
    rw [byteSize]
    change i - 70 - 4 = i - 74
    omega
  rw [normalize]
  rw [if_pos (by change i - 74 < 3; omega), show 74 + (i - 74) = i by omega]

def skipKeccak : Instr := ⟨.jmp (.rel 5), 2⟩

theorem sha_resume_image (sha keccak : UInt32) :
    decode (image sha keccak) 74 = some skipKeccak := by
  rw [decode, if_neg (by decide : ¬81 ≤ 74), if_neg (by decide : ¬74 < 56), decodePrefix,
    image_between_calls sha keccak 74 (by decide) (by decide),
    image_between_calls sha keccak 75 (by decide) (by decide)]
  all_goals rfl

theorem fetched_sha_resume (base : Val) (s : Cpu) (sha keccak : UInt32)
    (atResume : s.rip = base + 74#64) (live : s.ms = none)
    (loaded : imageLoaded base s.mem sha keccak) (target : canonical (base + 81#64) = true) :
    fetch base s = some skipKeccak ∧ step skipKeccak s = {s with rip := base + 81#64} := by
  refine ⟨(fetched_at (offset := 74) (by decide) (by decide) atResume loaded).trans
    (sha_resume_image sha keccak), ?_⟩
  simp [skipKeccak, step, Cpu.stopped, live, Cpu.setRipChecked, atResume,
    BitVec.add_assoc, target]

theorem image_after_calls (sha keccak : UInt32) (i : Nat) (after : 81 ≤ i) :
    (image sha keccak)[i]? = archive[i]? := by
  have byteSize (word : UInt32) : (bytes32 word).size = 4 := by simp [bytes32]
  unfold image
  rw [Array.getElem?_append_right (by change 70 ≤ i; omega)]
  rw [Array.getElem?_append_right (by rw [byteSize]; change 4 ≤ i - 70; omega)]
  rw [Array.getElem?_append_right (by change 3 ≤ i - 70 - 4; omega)]
  rw [Array.getElem?_append_right (by rw [byteSize, byteSize]; change 4 ≤ i - (70 + (4 + 3)); omega)]
  rw [Array.getElem?_extract]
  have normalize : i - (archive.extract 0 70).size - (bytes32 sha).size -
      (archive.extract 74 77).size - (bytes32 keccak).size = i - 81 := by
    rw [byteSize, byteSize]
    change i - 70 - 4 - 3 - 4 = i - 81
    omega
  rw [normalize]
  have cut : min extent archive.size - 81 = 18 := rfl
  rw [cut]
  by_cases inside : i - 81 < 18
  · rw [if_pos inside, show 81 + (i - 81) = i by omega]
  · rw [if_neg inside, Array.getElem?_eq_none (by change 99 ≤ i; omega)]

def restoreOffsets : List Nat := [81, 88, 90, 92, 94, 96, 97, 98]

theorem restore81 (sha keccak : UInt32) :
    decode (image sha keccak) 81 = some ⟨.bin .add .q (.reg .rsp) (.imm 344), 7⟩ := by
  rw [decode, if_pos (by decide : 81 ≤ 81), decodeReturn]
  rw [image_after_calls sha keccak 81 (by decide), image_after_calls sha keccak (81 + 1) (by decide), image_after_calls sha keccak (81 + 2) (by decide), image_after_calls sha keccak (81 + 3) (by decide), image_after_calls sha keccak (81 + 4) (by decide), image_after_calls sha keccak (81 + 5) (by decide), image_after_calls sha keccak (81 + 6) (by decide)]
  all_goals rfl

theorem restore88 (sha keccak : UInt32) :
    decode (image sha keccak) 88 = some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [decode, if_pos (by decide : 81 ≤ 88), decodeReturn]
  rw [image_after_calls sha keccak 88 (by decide), image_after_calls sha keccak (88 + 1) (by decide)]
  all_goals rfl

theorem restore90 (sha keccak : UInt32) :
    decode (image sha keccak) 90 = some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [decode, if_pos (by decide : 81 ≤ 90), decodeReturn]
  rw [image_after_calls sha keccak 90 (by decide), image_after_calls sha keccak (90 + 1) (by decide)]
  all_goals rfl

theorem restore92 (sha keccak : UInt32) :
    decode (image sha keccak) 92 = some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [decode, if_pos (by decide : 81 ≤ 92), decodeReturn]
  rw [image_after_calls sha keccak 92 (by decide), image_after_calls sha keccak (92 + 1) (by decide)]
  all_goals rfl

theorem restore94 (sha keccak : UInt32) :
    decode (image sha keccak) 94 = some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [decode, if_pos (by decide : 81 ≤ 94), decodeReturn]
  rw [image_after_calls sha keccak 94 (by decide), image_after_calls sha keccak (94 + 1) (by decide)]
  all_goals rfl

theorem restore96 (sha keccak : UInt32) :
    decode (image sha keccak) 96 = some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [decode, if_pos (by decide : 81 ≤ 96), decodeReturn]
  rw [image_after_calls sha keccak 96 (by decide)]
  all_goals rfl

theorem restore97 (sha keccak : UInt32) :
    decode (image sha keccak) 97 = some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [decode, if_pos (by decide : 81 ≤ 97), decodeReturn]
  rw [image_after_calls sha keccak 97 (by decide)]
  all_goals rfl

theorem restore98 (sha keccak : UInt32) :
    decode (image sha keccak) 98 = some ⟨.ret, 1⟩ := by
  rw [decode, if_pos (by decide : 81 ≤ 98), decodeReturn]
  rw [image_after_calls sha keccak 98 (by decide)]
  all_goals rfl

theorem restore_image (sha keccak : UInt32) :
    restoreOffsets.map (decode (image sha keccak)) = (returnCode 344#64 7).map some := by
  simp only [restoreOffsets, List.map_cons, List.map_nil, restore81 sha keccak, restore88 sha keccak, restore90 sha keccak, restore92 sha keccak, restore94 sha keccak, restore96 sha keccak, restore97 sha keccak, restore98 sha keccak]
  rfl

theorem DispatchTrace.run_eq {base : Val} {s out : Cpu} {code : List Instr}
    (trace : DispatchTrace base s code out) : X86.run code s = out := by
  induction trace with
  | nil => rfl
  | @cons _ _ _ rest _ _ ih => exact ih

theorem fetched_restore (base : Val) (s : Cpu) (sha keccak : UInt32)
    (atRestore : s.rip = base + 81#64) (live : s.ms = none)
    (loaded : imageLoaded base s.mem sha keccak)
    (canonicalReturn : canonical (s.mem.readSize .q (s.regs.get .rsp + 344#64 + 48#64)) = true) :
    DispatchTrace base s (returnCode 344#64 7) (restoredState s 344#64 7) := by
  let release : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 344), 7⟩
  let s1 := step release s
  have e1 : s1 = releaseFrame s 344#64 7 := release_step s 344#64 7 live
  have pc1 : s1.rip = base + 88#64 := by simp [e1, releaseFrame, atRestore, BitVec.add_assoc]
  have live1 : s1.ms = none := by simp [e1, releaseFrame, live]
  have loaded1 : imageLoaded base s1.mem sha keccak := by simpa only [e1, releaseFrame] using loaded
  let p1 : GPR × Nat := (.r15, 2)
  let s2 := step (popInstruction p1) s1
  have e2 : s2 = restoreSlot s1 p1 := pop_step s1 p1 live1
  have pc2 : s2.rip = base + 90#64 := by simp [e2, restoreSlot, p1, pc1, BitVec.add_assoc]
  have loaded2 : imageLoaded base s2.mem sha keccak := by simpa only [e2, restoreSlot] using loaded1
  have live2 : s2.ms = none := by simp [e2, restoreSlot, live1]
  let p2 : GPR × Nat := (.r14, 2)
  let s3 := step (popInstruction p2) s2
  have e3 : s3 = restoreSlot s2 p2 := pop_step s2 p2 live2
  have pc3 : s3.rip = base + 92#64 := by simp [e3, restoreSlot, p2, pc2, BitVec.add_assoc]
  have loaded3 : imageLoaded base s3.mem sha keccak := by simpa only [e3, restoreSlot] using loaded2
  have live3 : s3.ms = none := by simp [e3, restoreSlot, live2]
  let p3 : GPR × Nat := (.r13, 2)
  let s4 := step (popInstruction p3) s3
  have e4 : s4 = restoreSlot s3 p3 := pop_step s3 p3 live3
  have pc4 : s4.rip = base + 94#64 := by simp [e4, restoreSlot, p3, pc3, BitVec.add_assoc]
  have loaded4 : imageLoaded base s4.mem sha keccak := by simpa only [e4, restoreSlot] using loaded3
  have live4 : s4.ms = none := by simp [e4, restoreSlot, live3]
  let p4 : GPR × Nat := (.r12, 2)
  let s5 := step (popInstruction p4) s4
  have e5 : s5 = restoreSlot s4 p4 := pop_step s4 p4 live4
  have pc5 : s5.rip = base + 96#64 := by simp [e5, restoreSlot, p4, pc4, BitVec.add_assoc]
  have loaded5 : imageLoaded base s5.mem sha keccak := by simpa only [e5, restoreSlot] using loaded4
  have live5 : s5.ms = none := by simp [e5, restoreSlot, live4]
  let p5 : GPR × Nat := (.rbp, 1)
  let s6 := step (popInstruction p5) s5
  have e6 : s6 = restoreSlot s5 p5 := pop_step s5 p5 live5
  have pc6 : s6.rip = base + 97#64 := by simp [e6, restoreSlot, p5, pc5, BitVec.add_assoc]
  have loaded6 : imageLoaded base s6.mem sha keccak := by simpa only [e6, restoreSlot] using loaded5
  have live6 : s6.ms = none := by simp [e6, restoreSlot, live5]
  let p6 : GPR × Nat := (.rbx, 1)
  let s7 := step (popInstruction p6) s6
  have e7 : s7 = restoreSlot s6 p6 := pop_step s6 p6 live6
  have pc7 : s7.rip = base + 98#64 := by simp [e7, restoreSlot, p6, pc6, BitVec.add_assoc]
  have loaded7 : imageLoaded base s7.mem sha keccak := by simpa only [e7, restoreSlot] using loaded6
  let out := step ⟨.ret, 1⟩ s7
  have trace : DispatchTrace base s (returnCode 344#64 7) out :=
    .cons ((fetched_at (offset := 81) (by decide) (by decide) atRestore loaded).trans (restore81 sha keccak)) (
       .cons ((fetched_at (offset := 88) (by decide) (by decide) pc1 loaded1).trans (restore88 sha keccak)) (
        .cons ((fetched_at (offset := 90) (by decide) (by decide) pc2 loaded2).trans (restore90 sha keccak)) (
         .cons ((fetched_at (offset := 92) (by decide) (by decide) pc3 loaded3).trans (restore92 sha keccak)) (
          .cons ((fetched_at (offset := 94) (by decide) (by decide) pc4 loaded4).trans (restore94 sha keccak)) (
           .cons ((fetched_at (offset := 96) (by decide) (by decide) pc5 loaded5).trans (restore96 sha keccak)) (
            .cons ((fetched_at (offset := 97) (by decide) (by decide) pc6 loaded6).trans (restore97 sha keccak)) (
             .cons ((fetched_at (offset := 98) (by decide) (by decide) pc7 loaded7).trans (restore98 sha keccak)) (.nil _))))))))
  have actual := trace.run_eq
  rw [return_run s 344#64 7 live canonicalReturn] at actual
  exact actual.symm ▸ trace

end Discv5.Hash.X86_64
