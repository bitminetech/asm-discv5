import Proofs.Discv5ShellClockARM64LinuxBranch
import Proofs.Discv5ShellClockARM64LinuxMemory

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_constant)

def randomAddress (s : State) : State := writeAt s 0 (s.readReg64 (.gpr 19) + 8#64) (s.pc + 4#64)
def randomLength (s : State) : State := writeAt (randomAddress s) 1 32 ((randomAddress s).pc + 4#64)
def randomFlags (s : State) : State := writeAt (randomLength s) 2 0 ((randomLength s).pc + 4#64)
def randomReady (s : State) : State := writeAt (randomFlags s) 8 278 ((randomFlags s).pc + 4#64)

theorem address_effect (base : Address) (reply : Discv5.ShellClock.RISCV64.Linux.RandomReply) (s : State) :
    (program base reply).evalInst instructions[10]! s = randomAddress s := by
  change (Discv5.Bucket.ARM64.program base).evalInst
    (.addSubImm .W64 .ADD .x0 (.gpr 19) 8 false) s = _
  rw [Discv5.Bucket.ARM64.add_imm]
  rfl

theorem length_effect (base : Address) (reply : Discv5.ShellClock.RISCV64.Linux.RandomReply) (s : State) :
    (program base reply).evalInst instructions[11]! (randomAddress s) = randomLength s := by
  change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.constant 1 32) (randomAddress s) = _
  rw [eval_constant _ 1 32 (by decide)]
  rfl

theorem flags_effect (base : Address) (reply : Discv5.ShellClock.RISCV64.Linux.RandomReply) (s : State) :
    (program base reply).evalInst instructions[12]! (randomLength s) = randomFlags s := by
  change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.constant 2 0) (randomLength s) = _
  rw [eval_constant _ 2 0 (by decide)]
  rfl

theorem number_effect (base : Address) (reply : Discv5.ShellClock.RISCV64.Linux.RandomReply) (s : State) :
    (program base reply).evalInst instructions[13]! (randomFlags s) = randomReady s := by
  change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.constant 8 278) (randomFlags s) = _
  rw [eval_constant _ 8 278 (by decide)]
  rfl

theorem random_arguments (s : State) :
    (randomReady s).readReg64 (.gpr 8) = 278#64 ∧
    (randomReady s).readReg64 .x0 = s.readReg64 (.gpr 19) + 8#64 ∧
    (randomReady s).readReg64 .x1 = 32#64 ∧ (randomReady s).readReg64 .x2 = 0#64 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem random_setup {initial current : State} (entry : Entry initial)
    (reply : Discv5.ShellClock.RISCV64.Linux.RandomReply)
    (image : ImageLoaded initial.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC initial.pc 10) :
    Replay initial.pc (continuation initial) reply current
      [⟨sitePC initial.pc 10, none, none, none⟩, ⟨sitePC initial.pc 11, none, none, none⟩,
       ⟨sitePC initial.pc 12, none, none, none⟩, ⟨sitePC initial.pc 13, none, none, none⟩] (randomReady current) := by
  have pc11 : (randomAddress current).pc = sitePC initial.pc 11 := by
    change current.pc + 4#64 = _
    rw [pc, site_advance]
  have pc12 : (randomLength current).pc = sitePC initial.pc 12 := by
    change (randomAddress current).pc + 4#64 = _
    rw [pc11, site_advance]
  have pc13 : (randomFlags current).pc = sitePC initial.pc 13 := by
    change (randomLength current).pc + 4#64 = _
    rw [pc12, site_advance]
  have h10 := retire reply entry ⟨10, by decide⟩ image running pc (address_effect initial.pc reply current)
  have image11 : ImageLoaded initial.pc (randomAddress current).mem := image
  have h11 := retire reply entry ⟨11, by decide⟩ image11 running pc11 (length_effect initial.pc reply current)
  have image12 : ImageLoaded initial.pc (randomLength current).mem := image
  have h12 := retire reply entry ⟨12, by decide⟩ image12 running pc12 (flags_effect initial.pc reply current)
  have image13 : ImageLoaded initial.pc (randomFlags current).mem := image
  have h13 := retire reply entry ⟨13, by decide⟩ image13 running pc13 (number_effect initial.pc reply current)
  change Replay initial.pc (continuation initial) reply current [⟨current.pc, none, none, none⟩] _ at h10
  change Replay initial.pc (continuation initial) reply (randomAddress current) [⟨(randomAddress current).pc, none, none, none⟩] _ at h11
  change Replay initial.pc (continuation initial) reply (randomLength current) [⟨(randomLength current).pc, none, none, none⟩] _ at h12
  change Replay initial.pc (continuation initial) reply (randomFlags current) [⟨(randomFlags current).pc, none, none, none⟩] _ at h13
  rw [pc] at h10
  rw [pc11] at h11
  rw [pc12] at h12
  rw [pc13] at h13
  exact h10.append (h11.append (h12.append h13))

theorem syscall_replay {initial current : State} (entry : Entry initial)
    (reply : Discv5.ShellClock.RISCV64.Linux.RandomReply)
    (image : ImageLoaded initial.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC initial.pc 14)
    (number : current.readReg64 (.gpr 8) = 278#64)
    (length : current.readReg64 .x1 = 32#64) (flags : current.readReg64 .x2 = 0#64)
    (grant : current.mem.canWrite (current.readReg64 .x0) 32 = true) :
    Replay initial.pc (continuation initial) reply current
      [⟨sitePC initial.pc 14, none, none, some ⟨278, current.readReg64 .x0, 32, 0,
        reply.bytes.zipIdx.map (fun (_, n) => current.readReg64 .x0 + BitVec.ofNat 64 n)⟩⟩]
      (((current.setMem (randomMemory reply current.mem (current.readReg64 .x0))).writeReg64 .x0 reply.status).advancePC) := by
  have step := syscall_effect initial.pc reply current number length flags grant
  have retired := retire reply entry ⟨14, by decide⟩ image running pc step
  change Replay initial.pc (continuation initial) reply current
    [⟨current.pc, none, none, some ⟨current.readReg64 (.gpr 8), current.readReg64 .x0,
      current.readReg64 .x1, current.readReg64 .x2,
      reply.bytes.zipIdx.map (fun (_, n) => current.readReg64 .x0 + BitVec.ofNat 64 n)⟩⟩] _ at retired
  rwa [pc, number, length, flags] at retired

theorem image_after_entropy {initial current : State} (entry : Entry initial)
    (reply : Discv5.ShellClock.RISCV64.Linux.RandomReply)
    (same : ∀ a, (code initial).Contains a → current.mem.cells a = initial.mem.cells a)
    (pointer : current.readReg64 .x0 = destination initial + 8#64) :
    ImageLoaded initial.pc (randomMemory reply current.mem (current.readReg64 .x0)) := by
  apply image_from_code_cells entry
  intro a inCode
  have apart : ¬ Discv5.ShellSockaddr.ARM64.Within (current.readReg64 .x0) 32 a := by
    rintro ⟨i, hi, eq⟩
    have inTick : (tick initial).Contains a := by
      rw [eq, pointer, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply Discv5.Bucket.ARM64.offset_in entry.tickValid
      change 8 + i < 40
      omega
    exact (entry.codeApart (tick initial) (by simp)).1 a inCode inTick
  exact ((random_memory_frame reply (current.readReg64 .x0) current.mem).1 a apart).trans (same a inCode)

end Discv5.ShellClock.ARM64.Linux
