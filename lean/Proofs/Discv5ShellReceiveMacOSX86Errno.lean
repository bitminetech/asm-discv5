import Proofs.Discv5ShellReceiveMacOSX86ReceiveNative
import Proofs.Discv5ShellReceiveMacOSX86Output
import Proofs.Discv5ShellEndpointX86_64Words

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellClose.X86_64.MacOS (ripJump)

def errnoImport : Image UInt8 := intelImages[17]

private theorem errnoImport_mem : errnoImport ∈ intelImages :=
  List.getElem_mem (by decide : 17 < intelImages.length)

theorem errnoImport_location : errnoImport.callOffset = 866 ∧ errnoImport.symbol = "___error" := by
  decide +kernel

def beforeErrnoStub (s : Cpu) : Cpu := step (importedCall errnoImport) s

def atErrno (exports : String → Val) (s : Cpu) : Cpu :=
  (beforeErrnoStub s).setRip (exports errnoImport.symbol)

def completedErrno (exports : String → Val) (process : ProcessView)
    (s : Cpu) (volatile : NativeVolatile) : Cpu :=
  let u := atErrno exports s
  nativeReturn u volatile process.errnoAddress u.mem

set_option maxRecDepth 5000 in
theorem errno_native_segment {base stop : Val} {exports : String → Val}
    {s : Cpu}
    (image : loaded s.mem base linkedBody) (mapped : ResolvedImports base exports s.mem)
    (target : canonical (rebaseAddress base errnoImport.trampoline) = true)
    (disjoint : ImportDisjoint base (s.regs.rsp - 8))
    (pc : s.rip = base + 866) (live : s.ms = none) (away : s.rip ≠ stop)
    (process : ProcessView) (volatile : NativeVolatile) :
    let api := atErrno exports s
    let resumed := completedErrno exports process s volatile
    Segment base stop s [observe s (importedCall errnoImport)] (beforeErrnoStub s) ∧
      ImportedExec base errnoImport (beforeErrnoStub s)
        [observe (beforeErrnoStub s) (ripJump (errnoImport.lazyPointer - (errnoImport.trampoline + 6)))]
        api ∧
      api.rip = exports "___error" ∧ resumed.rip = pcAt base 175 ∧ resumed.regs.rsp = s.regs.rsp ∧
      resumed.ms = none ∧ resumed.regs.rax = process.errnoAddress ∧
      resumed.mem = api.mem := by
  obtain ⟨service, named, symbol, caller, imported, reached, result, memory, continued⟩ :=
    invocation_resume errnoImport_mem image mapped target disjoint
      (show s.rip = base + BitVec.ofNat 64 errnoImport.callOffset from pc)
      live away volatile process.errnoAddress (atErrno exports s).mem
  change _ ∧ _ ∧ _ ∧ _
  have atExport : (atErrno exports s).rip = exports "___error" := by
    unfold atErrno beforeErrnoStub
    rw [reached, symbol, errnoImport_location.2]
  have continuedPC : (completedErrno exports process s volatile).rip = pcAt base 175 := by
    have next := continued.1
    have width : importLink base errnoImport = pcAt base 175 := by
      unfold importLink pcAt
      have endpoint : errnoImport.callOffset + 5 = offset 175 := by decide +kernel
      change base + BitVec.ofNat 64 errnoImport.callOffset + BitVec.ofNat 64 5 = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, endpoint]
    exact next.trans width
  have outerSP : (completedErrno exports process s volatile).regs.rsp = s.regs.rsp :=
    continued.2
  have resumedLive : (completedErrno exports process s volatile).ms = none := by
    change (atErrno exports s).ms = none
    unfold atErrno beforeErrnoStub
    rw [import_execution base errnoImport s live pc target]
    exact live
  exact ⟨caller, imported, atExport, continuedPC, outerSP, resumedLive, result, memory⟩

open Discv5.Bucket.X86_64 (writeN_outside readN_bit read_written_byte)

theorem read_errno (m : Mem) (process : ProcessView) (code : UInt32) :
    (setErrno process m code).readSize .d process.errnoAddress = code.toBitVec.zeroExtend 64 := by
  let bits := code.toBitVec.zeroExtend 64
  change (m.writeN process.errnoAddress bits 4).readN process.errnoAddress 4 = bits
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases low : i < 32
  · have split : 8 * (i / 8) + i % 8 = i := by omega
    have fit : i / 8 < 4 := by omega
    calc
      _ = ((m.writeN process.errnoAddress bits 4).readN process.errnoAddress 4).getLsbD (8 * (i / 8) + i % 8) := by rw [split]
      _ = bits.getLsbD i := by
        rw [readN_bit _ _ 4 _ _ fit (by omega) (by omega),
          read_written_byte _ _ _ 4 _ fit (by decide), BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
        simp [show i % 8 < 8 by omega, split]
  · rw [Discv5.ShellEndpoint.X86_64.readN_high _ _ _ _ (by omega)]
    simp [bits, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge code.toBitVec i (by omega)]

theorem failed_receive_errno {req : ReceiveRequest}
    (process : ProcessView) (s : Cpu) (reply : NativeReceive req)
    (errno : UInt32) {writes} (failed : reply.reply = .failed errno writes) :
    (receiveReturn process s reply).memory.readSize .d process.errnoAddress = errno.toBitVec.zeroExtend 64 := by
  simp only [receiveReturn, failed, ordinaryReturn, Option.elim_some]
  exact read_errno _ _ _

def loadErrno : Instr := ⟨.mov .d (.reg .r13) (.mem {base := some .rax}), 3⟩

theorem load_errno_execution (s : Cpu) (live : s.ms = none)
    (code : UInt32) (read : s.mem.readSize .d s.regs.rax = code.toBitVec.zeroExtend 64) :
    step loadErrno s =
      {s with rip := s.rip + 3, regs := {s.regs with r13 := code.toBitVec.zeroExtend 64}} := by
  unfold loadErrno
  rw [step_mov_reg_mem _ _ _ live rfl]
  have low := Discv5.ShellEndpoint.X86_64.narrow_read s.mem s.regs.rax .d .d (Nat.le_refl _)
  rw [read] at low
  simp [Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView, read]
  exact low

end Discv5.ShellReceive.MacOS.X86_64
