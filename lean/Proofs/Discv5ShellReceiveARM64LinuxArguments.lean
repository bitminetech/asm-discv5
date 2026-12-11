import Proofs.Discv5ShellReceiveARM64LinuxPublish
import Std.Tactic.BVDecide

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

set_option maxHeartbeats 1000000

private theorem local_read32 (m : Memory) (a : Address) (v : BitVec 32) :
    (m.write32 a v).read32 a = v := by
  simp [Memory.read32, Memory.write32, Memory.read8, Memory.write8,
    BitVec.add_right_inj]
  bv_decide

theorem receive_arguments {s t : State} (socket : Socket)
    (stack : t.sp = localBase s) (eventAddr : t.readReg64 (.gpr 21) = (eventStorage s).base) :
    receiveCall (readyReceive socket t) =
      ⟨207, socket.descriptor.toBitVec, (eventStorage s).base + 56, 1280, 64,
        localBase s + 64, localBase s + 192, 128⟩ := by
  have capacity : (t.mem.write32 (t.sp + 192#64) 128).read32 (t.sp + 192#64) = 128 :=
    local_read32 _ _ _
  have concrete : receiveCall (readyReceive socket t) =
      ⟨207, socket.descriptor.toBitVec, t.readReg64 (.gpr 21) + 56, 1280, 64, t.sp + 64, t.sp + 192,
        (t.mem.write32 (t.sp + 192#64) 128).read32 (t.sp + 192#64)⟩ := rfl
  rw [concrete, capacity, stack, eventAddr]

theorem poll_arguments (socket : Socket) (t : State) :
    pollCall (readyPoll socket t) =
      ⟨73, t.sp + 200, 1, t.readReg64 .x2, 0, 8, socket.descriptor.toBitVec.truncate 32, 1,
        if t.readReg64 .x2 = 0 then none
        else some ((pollRecord socket t).mem.read64 (t.readReg64 .x2),
          (pollRecord socket t).mem.read64 (t.readReg64 .x2 + 8))⟩ := by
  have descriptor : (pollRecord socket t).mem.read32 (t.sp + 200) =
      socket.descriptor.toBitVec.truncate 32 := by
    change ((t.mem.write32 (t.sp + 200#64) (socket.descriptor.toBitVec.truncate 32)).write32
      (t.sp + 204#64) 1).read32 (t.sp + 200#64) = _
    calc
      _ = (t.mem.write32 (t.sp + 200#64) (socket.descriptor.toBitVec.truncate 32)).read32
          (t.sp + 200#64) := by
        generalize t.mem.write32 (t.sp + 200#64) (socket.descriptor.toBitVec.truncate 32) = m
        simp [Memory.read32, Memory.write32, Memory.read8, Memory.write8,
          BitVec.add_assoc, BitVec.add_right_inj]
      _ = _ := local_read32 _ _ _
  have events : (pollRecord socket t).mem.read16 (t.sp + 200 + 4) = 1 := by
    change ((t.mem.write32 (t.sp + 200#64) (socket.descriptor.toBitVec.truncate 32)).write32
      (t.sp + 204#64) 1).read16 (t.sp + 200#64 + 4#64) = _
    generalize t.mem.write32 (t.sp + 200#64) (socket.descriptor.toBitVec.truncate 32) = m
    simp [Memory.read16, Memory.write32, Memory.read8, Memory.write8,
      BitVec.add_assoc, BitVec.add_right_inj]
  have concrete : pollCall (readyPoll socket t) =
      ⟨73, t.sp + 200, 1, t.readReg64 .x2, 0, 8,
        (pollRecord socket t).mem.read32 (t.sp + 200), (pollRecord socket t).mem.read16 (t.sp + 200 + 4),
        if t.readReg64 .x2 = 0 then none
        else some ((pollRecord socket t).mem.read64 (t.readReg64 .x2),
          (pollRecord socket t).mem.read64 (t.readReg64 .x2 + 8))⟩ := rfl
  simp only [concrete, descriptor, events]

private theorem read_timeout_after_poll_record (m : Memory) (a : Address)
    (value : BitVec 32) (offset : Nat) (lo : 208 ≤ offset) (hi : offset ≤ 216) :
    ((m.write32 (a + 200) value).write32 (a + 204) 1).read64
      (a + BitVec.ofNat 64 offset) = m.read64 (a + BitVec.ofNat 64 offset) := by
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro i inside
  have away (word : Nat) (low : 200 ≤ word) (high : word ≤ 204) :
      ¬ Discv5.ShellSockaddr.ARM64.Within (a + BitVec.ofNat 64 word) 4
        (a + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
    rintro ⟨j, fit, same⟩
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      BitVec.add_right_inj] at same
    have nums := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset + i < 2^64),
      Nat.mod_eq_of_lt (by omega : word + j < 2^64)] at nums
    omega
  rw [Discv5.ENREndpoint.ARM64.write32_bytes, Discv5.Copy.ARM64.writeBytes_outside]
  · rw [Discv5.ENREndpoint.ARM64.write32_bytes, Discv5.Copy.ARM64.writeBytes_outside]
    intro ⟨j, fit, loc⟩
    exact away 200 (by decide) (by decide) ⟨j, by simpa using fit, loc⟩
  · intro ⟨j, fit, loc⟩
    exact away 204 (by decide) (by decide) ⟨j, by simpa using fit, loc⟩

private theorem timeout_pair (m : Memory) (a secs nanos : Address) :
    let written := (m.write64 a secs).write64 (a + 8) nanos
    written.read64 a = secs ∧ written.read64 (a + 8) = nanos := by
  dsimp only
  refine ⟨?_, Discv5.Bucket.ARM64.read64_write64 _ _ _⟩
  rw [Discv5.Bucket.ARM64.read64_write64_disjoint]
  · exact Discv5.Bucket.ARM64.read64_write64 _ _ _
  · rintro i irange ⟨j, jrange, same⟩
    rw [BitVec.add_assoc, BitVec.add_right_inj, ← show BitVec.ofNat 64 8 = 8 from rfl,
      ← BitVec.ofNat_add] at same
    have nums := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : 8 + j < 2^64)] at nums
    omega

private theorem finite_poll_arguments_of_setup {s setup : State} (socket : Socket)
    (stackRoom : 240 ≤ s.sp.toNat) (sp : setup.sp = localBase s)
    (pointer : setup.readReg64 .x2 = localBase s + 208) :
    pollCall (readyPoll socket setup) =
      ⟨73, localBase s + 200, 1, localBase s + 208, 0, 8, socket.descriptor.toBitVec.truncate 32, 1,
        some (setup.mem.read64 (localBase s + 208), setup.mem.read64 (localBase s + 208 + 8))⟩ := by
  rw [poll_arguments]
  have nonnull : localBase s + (208 : Address) ≠ 0 := by
    unfold localBase
    intro no
    have same : s.sp = 16#64 := by
      change s.sp - 224#64 + 208#64 = 0#64 at no
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at no
      have congr := congrArg (fun a : Address => a + 16#64) no
      change s.sp + (-224#64 + 208#64) + 16#64 = 0#64 + 16#64 at congr
      rw [BitVec.add_assoc, show (-224#64 + 208#64) + 16#64 = 0#64 by decide +kernel,
        BitVec.add_zero, BitVec.zero_add] at congr
      exact congr
    rw [same] at stackRoom
    exact (by decide : ¬ (240 ≤ (16#64).toNat)) stackRoom
  rw [sp, pointer, if_neg nonnull]
  have readSec : (pollRecord socket setup).mem.read64 (localBase s + (208 : Address)) =
      setup.mem.read64 (localBase s + (208 : Address)) := by
    have eq := read_timeout_after_poll_record setup.mem setup.sp (socket.descriptor.toBitVec.truncate 32)
      208 (by decide) (by decide)
    change (pollRecord socket setup).mem.read64 (setup.sp + 208#64) = _ at eq
    rw [sp] at eq
    exact eq
  have readNano : (pollRecord socket setup).mem.read64 (localBase s + (208 : Address) + (8 : Address)) =
      setup.mem.read64 (localBase s + (208 : Address) + (8 : Address)) := by
    have eq := read_timeout_after_poll_record setup.mem setup.sp (socket.descriptor.toBitVec.truncate 32)
      216 (by decide) (by decide)
    change (pollRecord socket setup).mem.read64 (setup.sp + 216#64) = _ at eq
    rw [sp] at eq
    exact (by simpa only [BitVec.add_assoc] using eq)
  rw [readSec, readNano]

theorem finite_poll_arguments {s t : State} (socket : Socket)
    (stackRoom : 240 ≤ s.sp.toNat) (stack : t.sp = localBase s) :
    pollCall (readyPoll socket (finiteTimeout s (timeoutWords t))) =
      ⟨73, localBase s + 200, 1, localBase s + 208, 0, 8, socket.descriptor.toBitVec.truncate 32, 1,
        some (timeoutSeconds (t.readReg64 (.gpr 9)), timeoutNanoseconds (t.readReg64 (.gpr 9)))⟩ := by
  let setup := finiteTimeout s (timeoutWords t)
  have sp : setup.sp = localBase s := stack
  have pointer : setup.readReg64 .x2 = localBase s + 208 := rfl
  have args := finite_poll_arguments_of_setup socket stackRoom sp pointer
  change pollCall (readyPoll socket setup) = _
  rw [args]
  have pair := timeout_pair t.mem (localBase s + 208#64)
    (timeoutSeconds (t.readReg64 (.gpr 9))) (timeoutNanoseconds (t.readReg64 (.gpr 9)))
  change setup.mem.read64 (localBase s + 208#64) = _ ∧
    setup.mem.read64 (localBase s + 208#64 + 8#64) = _ at pair
  congr 2
  exact Prod.ext pair.1 pair.2

theorem infinite_poll_arguments (socket : Socket) (t : State)
    (unarmed : t.readReg64 .x2 = 0) :
    pollCall (readyPoll socket t) =
      ⟨73, t.sp + 200, 1, 0, 0, 8, socket.descriptor.toBitVec.truncate 32, 1, none⟩ := by
  simp only [poll_arguments, unarmed, if_true]

end Discv5.ShellReceive.ARM64.Linux
