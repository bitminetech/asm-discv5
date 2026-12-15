import Proofs.Discv5ShellReceiveMacOSArm64Trampoline

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

/-- Exact loaded trampoline instructions and the already resolved
two-level libSystem import pointer supplied by dyld at process entry. -/
structure ResolvedImports (slide : Address) (exports : String → Address) (memory : Memory) : Prop where
  executable : ∀ i ∈ armImages, ∀ n : Fin 3,
    let pc := i.trampoline + BitVec.ofNat 64 (4 * n.val) + slide
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = i.trampolineCode[n.val]!
  pointer : ∀ i ∈ armImages, memory.canRead (i.pointerSlot + slide) 8 = true ∧
    memory.read64 (i.pointerSlot + slide) = exports i.symbol

theorem resolved_transfer {base slide : Address} {exports : String → Address} {s : State}
    (mapped : ResolvedImports slide exports s.mem) {i : Image (BitVec 32)}
    (image : i ∈ armImages) (live : s.status = .Running)
    (slideAligned : slide &&& 0xfff#64 = 0)
    (pc : s.pc = i.trampoline + slide) :
    ∃ trace, ImportedExec base slide i s trace ((s.writeReg64 (.gpr 16) (exports i.symbol)).setPC
      (exports i.symbol)) ∧ trace.length = 3 :=
  trampoline_transfer (mapped.executable i image) (mapped.pointer i image) image live slideAligned pc

theorem imports_peer {slide : Address} {exports : String → Address} {m : Memory}
    (mapped : ResolvedImports slide exports m) (a : Address) (byte : BitVec 8)
    (code : ∀ i ∈ armImages, ∀ n : Fin 3,
      Apart a (i.trampoline + BitVec.ofNat 64 (4 * n.val) + slide) 4)
    (slots : ∀ i ∈ armImages, Apart a (i.pointerSlot + slide) 8) :
    ResolvedImports slide exports (m.write8 a byte) := by
  constructor
  · intro i member n
    obtain ⟨aligned, execute, read⟩ := mapped.executable i member n
    let pc := i.trampoline + BitVec.ofNat 64 (4 * n.val) + slide
    have grant : (m.write8 a byte).canExec pc 4 = true :=
      (patch_allPerm m a pc byte (·.x) 4).trans execute
    exact ⟨aligned, grant, (patch_read32 m a pc byte (code i member n)).trans read⟩
  · intro i member
    obtain ⟨readable, pointer⟩ := mapped.pointer i member
    exact ⟨(patch_readable m a (i.pointerSlot + slide) byte 8 (slots i member)).trans readable,
      (patch_read64 m a (i.pointerSlot + slide) byte (slots i member)).trans pointer⟩

end Discv5.ShellReceive.MacOS.ARM64
