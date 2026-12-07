import Models.Discv5ENREndpointARM64
import Proofs.Discv5ENREndpoint
import Proofs.Discv5IPLANARM64

namespace Discv5.ENREndpoint.ARM64

open Arm64

theorem decode_image : instructionWords.map decode = instructions.map some := by
  decide +kernel

theorem fetch_image {base : Addr} {mem : Memory} (image : ImageLoaded base mem) (i : Site) :
    (program base).fetchMem mem (sitePC base i) = some (instructionAt i) := by
  have decoded : ∀ j : Site, decode instructionWords[j.val]! = some (instructionAt j) := by
    decide +kernel
  obtain ⟨aligned, executable, word⟩ := image i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoded i

theorem Replay.append {base stop : Addr} {s t u : State} {head tail : List Observation}
    (a : Replay base stop s head t) (b : Replay base stop t tail u) :
    Replay base stop s (head ++ tail) u := by
  induction a with
  | done => exact b
  | next running inside opcode _ ih => exact .next running inside opcode (ih b)

theorem Replay.native {base stop : Addr} {s t : State} {events : List Observation}
    (run : Replay base stop s events t) : StepsUntil (program base) (fun st => st.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next running inside opcode _ ih => exact .step inside (.exec running opcode) ih

theorem Replay.prefix {base stop : Addr} {s t u : State} {events head : List Observation}
    (complete : Replay base stop s events t) (returned : t.pc = stop)
    (partialRun : Replay base stop s head u) :
    ∃ tail, events = head ++ tail ∧ Replay base stop u tail t := by
  induction complete generalizing u head with
  | done =>
    cases partialRun with
    | done => exact ⟨[], rfl, .done _⟩
    | next _ before _ _ => exact (before returned).elim
  | next running inside op rest ih =>
    cases partialRun with
    | done => exact ⟨_, rfl, .next running inside op rest⟩
    | next _ _ op' rest' =>
      cases Option.some.inj (op.symm.trans op')
      obtain ⟨tail, traceEq, suffix⟩ := ih returned rest'
      exact ⟨tail, congrArg (List.cons _) traceEq, suffix⟩

theorem Replay.unique {base stop : Addr} {s t u : State} {events alternate : List Observation}
    (a : Replay base stop s events t) (b : Replay base stop s alternate u)
    (left : t.pc = stop) (right : u.pc = stop) :
    t = u ∧ events = alternate := by
  obtain ⟨tail, traceEq, suffix⟩ := a.prefix left b
  cases suffix with
  | done => exact ⟨rfl, by simpa using traceEq⟩
  | next _ inside _ _ => exact (inside right).elim

theorem compare_imm (base : Addr) (s : State) (r : BitVec 5) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr r) imm false) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr r)) (~~~imm.zeroExtend 64) true).2).advancePC := rfl

theorem compare_flag (s : State) (r : BitVec 5) (imm : BitVec 12) :
    (AddWithCarry64 (s.readReg64 (.gpr r)) (~~~imm.zeroExtend 64) true).2.z =
      (s.readReg64 (.gpr r) == imm.zeroExtend 64) :=
  Discv5.IPLAN.ARM64.cmp64_eq _ _

theorem load64 (base : Addr) (s : State) (dst src : BitVec 5) (off : Addr)
    (readable : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s =
      (s.writeReg64 (.gpr dst) (s.mem.read64 (s.readReg64 (.gpr src) + off))).advancePC :=
  Discv5.IPLAN.ARM64.ldr64_effect base s dst src off readable

theorem load32 (base : Addr) (s : State) (dst src : BitVec 5) (off : Addr)
    (readable : s.mem.canRead (s.readReg64 (.gpr src) + off) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false (.gpr dst) (.Offset (.gpr src) off)) s =
      (s.writeReg64 (.gpr dst) ((s.mem.read32 (s.readReg64 (.gpr src) + off)).zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, readable, Memory.readSized, State.writeReg]

theorem store64 (base : Addr) (s : State) (src dst : BitVec 5) (off : Addr)
    (writable : s.mem.canWrite (s.readReg64 (.gpr dst) + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr src) (.Offset (.gpr dst) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr dst) + off) (s.readReg64 (.gpr src)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, writable, Memory.writeSized]

theorem store32 (base : Addr) (s : State) (src dst : BitVec 5) (off : Addr)
    (writable : s.mem.canWrite (s.readReg64 (.gpr dst) + off) 4 = true) :
    (program base).evalInst (.str .W32 (.gpr src) (.Offset (.gpr dst) off)) s =
      (s.setMem (s.mem.write32 (s.readReg64 (.gpr dst) + off) (s.readReg32 (.gpr src)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, writable, Memory.writeSized, State.readReg32]

theorem store_pair (base : Addr) (s : State) (a b : Reg) (dst : BitVec 5) (off : Addr)
    (left : s.mem.canWrite (s.readReg64 (.gpr dst) + off) 8 = true)
    (right : s.mem.canWrite (s.readReg64 (.gpr dst) + off + 8#64) 8 = true) :
    (program base).evalInst (.stp .W64 a b (.Offset (.gpr dst) off)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 (.gpr dst) + off) (s.readReg64 a)).write64
        (s.readReg64 (.gpr dst) + off + 8#64) (s.readReg64 b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, left, right, Memory.writeSized]

theorem load_pair (base : Addr) (s : State) (a b : Reg) (src : BitVec 5) (off : Addr)
    (left : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true)
    (right : s.mem.canRead (s.readReg64 (.gpr src) + off + 8#64) 8 = true) :
    (program base).evalInst (.ldp .W64 false a b (.Offset (.gpr src) off)) s =
      ((s.writeReg64 a (s.mem.read64 (s.readReg64 (.gpr src) + off))).writeReg64 b
        (s.mem.read64 (s.readReg64 (.gpr src) + off + 8#64))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, left, right, State.writeReg, Memory.readSized]

end Discv5.ENREndpoint.ARM64
