import Proofs.Discv5ShellReceiveMacOSArm64ImportRun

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

private theorem stub_site_data {i : Image (BitVec 32)} (image : i ∈ armImages) :
    ∀ n : Fin 3,
      (i.trampoline + BitVec.ofNat 64 (4 * n.val), i.trampolineCode[n.val]!) ∈ importSites i := by
  have all : armImages.all (fun i => decide (∀ n : Fin 3,
      (i.trampoline + BitVec.ofNat 64 (4 * n.val), i.trampolineCode[n.val]!) ∈ importSites i)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all i image)

private theorem stub_decodes {i : Image (BitVec 32)} {delta off : Address}
    (code : i.trampolineCode.map decode = (stubPath delta off).map some) :
    ∀ n : Fin 3, decode i.trampolineCode[n.val]! = some (stubPath delta off)[n.val]! := by
  intro n
  have length := congrArg List.length code
  simp only [List.length_map] at length
  have within : n.val < i.trampolineCode.length := by rw [length]; exact n.isLt
  have sub := congrArg (fun xs : List (Option Instr) => xs[n.val]!) code
  dsimp only at sub
  have m : n.val < (i.trampolineCode.map decode).length := by simpa using within
  have p : n.val < ((stubPath delta off).map some).length := n.isLt
  rw [getElem!_pos (i.trampolineCode.map decode) n.val m,
    getElem!_pos ((stubPath delta off).map some) n.val p, List.getElem_map, List.getElem_map] at sub
  rw [getElem!_pos i.trampolineCode n.val within, getElem!_pos (stubPath delta off) n.val (show n.val < (stubPath delta off).length from n.isLt)]
  exact sub

set_option maxHeartbeats 2400000 in
theorem resolved_transfer {base slide : Address} {exports : String → Address} {s : State}
    (mapped : ResolvedImports slide exports s.mem) {i : Image (BitVec 32)}
    (image : i ∈ armImages) (live : s.status = .Running)
    (slideAligned : slide &&& 0xfff#64 = 0)
    (pc : s.pc = i.trampoline + slide) :
    ∃ trace, ImportedExec base slide i s trace ((s.writeReg64 (.gpr 16) (exports i.symbol)).setPC
      (exports i.symbol)) ∧ trace.length = 3 := by
  obtain ⟨delta, off, encoding, slot⟩ := stub_encoding image
  have targetSlot : page s.pc + delta + off = i.pointerSlot + slide := by
    rw [pc, slide_page _ _ slideAligned, show page i.trampoline + slide + delta + off =
      (page i.trampoline + delta + off) + slide by ac_rfl, slot]
  let p := linkedProgram base
  let adr : Instr := .adr true (.gpr 16) delta
  let ldr : Instr := .ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) off)
  let br : Instr := .br (.gpr 16)
  let t := (s.writeReg64 (.gpr 16) (page s.pc + delta)).advancePC
  let u := (t.writeReg64 (.gpr 16) (exports i.symbol)).advancePC
  let v := ((s.writeReg64 (.gpr 16) (exports i.symbol)).setPC (exports i.symbol))
  have first : p.evalInst adr s = t := rfl
  have next : p.evalInst ldr t = u := by
    change (if !(s.mem.canRead (page s.pc + delta + off) 8) then _ else _) = _
    rw [targetSlot, (mapped.pointer i image).1]
    change (t.writeReg64 (.gpr 16) (s.mem.read64 (page s.pc + delta + off))).advancePC = _
    rw [targetSlot, (mapped.pointer i image).2]
  have final : p.evalInst br u = v := by
    simp [br, u, t, v, Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    funext j
    by_cases same : j = 16#5 <;> simp [same]
  have pc0 : s.pc = i.trampoline + BitVec.ofNat 64 (4 * (0 : Fin 3).val) + slide := by
    change s.pc = i.trampoline + 0#64 + slide
    rw [BitVec.add_zero, pc]
  have pc1 : t.pc = i.trampoline + BitVec.ofNat 64 (4 * (1 : Fin 3).val) + slide := by
    change s.pc + 4#64 = i.trampoline + 4#64 + slide
    rw [pc]
    ac_rfl
  have pc2 : u.pc = i.trampoline + BitVec.ofNat 64 (4 * (2 : Fin 3).val) + slide := by
    change s.pc + 4#64 + 4#64 = i.trampoline + 8#64 + slide
    rw [pc]
    calc
      i.trampoline + slide + 4#64 + 4#64 = i.trampoline + (4#64 + 4#64) + slide := by ac_rfl
      _ = _ := rfl
  obtain ⟨align0, exec0, raw0⟩ := mapped.executable i image 0
  obtain ⟨align1, exec1, raw1⟩ := mapped.executable i image 1
  obtain ⟨align2, exec2, raw2⟩ := mapped.executable i image 2
  have begin := stub_decodes encoding 0
  have middle := stub_decodes encoding 1
  have endInsn := stub_decodes encoding 2
  refine ⟨[observe adr s, observe ldr t, observe br u], ?_, rfl⟩
  apply import_retire (stub_site_data image 0) live pc0 begin
    (pc0.symm ▸ align0) (pc0.symm ▸ exec0) (pc0.symm ▸ raw0)
  change ImportedExec base slide i (p.evalInst adr s) _ v
  rw [first]
  apply import_retire (stub_site_data image 1) (show t.status = .Running from live) pc1 middle
    (pc1.symm ▸ align1) (pc1.symm ▸ exec1) (pc1.symm ▸ raw1)
  change ImportedExec base slide i (p.evalInst ldr t) _ v
  rw [next]
  apply import_retire (stub_site_data image 2) (show u.status = .Running from live) pc2 endInsn
    (pc2.symm ▸ align2) (pc2.symm ▸ exec2) (pc2.symm ▸ raw2)
  change ImportedExec base slide i (p.evalInst br u) [] v
  rw [final]
  exact .done _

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
