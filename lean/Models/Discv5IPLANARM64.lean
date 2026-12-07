import Arm64.Trusted.ISA.Semantics
import Models.Discv5IPLANImage
import Reference.Discv5IPLAN

namespace Discv5.IPLAN.ARM64

open Arm64

abbrev Addr := BitVec 64

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 0x1) (.Offset (.gpr 0x0) 0x8),
   .addSubImm .W64 .ADD (.gpr 0x2) (.gpr 0x0) 0x10 false,
   .addSubImm .W64 .SUBS .xzr (.gpr 0x1) 0x4 false,
   .bCond .EQ 0x64,
   .ldr .W64 .X64 false (.gpr 0x3) (.Offset (.gpr 0x2) 0x0),
   .ldr .W64 .X64 false (.gpr 0x4) (.Offset (.gpr 0x2) 0x8),
   .cbz .W64 true (.gpr 0x3) 0x2c,
   .moveWide .W64 .MOVZ (.gpr 0x5) 0x1 0,
   .bitfield .W64 .UBFM (.gpr 0x5) (.gpr 0x5) 8 7,
   .addSubShift .W64 .SUBS .xzr (.gpr 0x4) (.gpr 0x5) .LSL 0,
   .bCond .EQ 0xa4,
   .logicalImm .W64 .AND (.gpr 0x5) (.gpr 0x4) 0xffffffff,
   .moveWide .W64 .MOVZ (.gpr 0x6) 0xffff 16,
   .addSubShift .W64 .SUBS .xzr (.gpr 0x5) (.gpr 0x6) .LSL 0,
   .bCond .NE 0x8c,
   .addSubImm .W64 .ADD (.gpr 0x2) (.gpr 0x2) 0xc false,
   .b 0x30,
   .ldr .W32 .B8 false (.gpr 0x5) (.Offset (.gpr 0x2) 0x0),
   .logicalImm .W32 .AND (.gpr 0x6) (.gpr 0x5) 0xfe000000fe,
   .addSubImm .W32 .SUBS .xzr (.gpr 0x6) 0xfc false,
   .bCond .EQ 0x7c,
   .addSubImm .W32 .SUBS .xzr (.gpr 0x5) 0xfe false,
   .bCond .NE 0x6c,
   .ldr .W32 .B8 false (.gpr 0x6) (.Offset (.gpr 0x2) 0x1),
   .logicalImm .W32 .AND (.gpr 0x6) (.gpr 0x6) 0xc0000000c0,
   .addSubImm .W32 .SUBS .xzr (.gpr 0x6) 0x80 false,
   .bCond .EQ 0x64,
   .b 0x58,
   .ldr .W32 .B8 false (.gpr 0x5) (.Offset (.gpr 0x2) 0x0),
   .ldr .W32 .B8 false (.gpr 0x6) (.Offset (.gpr 0x2) 0x1),
   .addSubImm .W32 .SUBS .xzr (.gpr 0x5) 0x7f false,
   .bCond .EQ 0x50,
   .addSubImm .W32 .SUBS .xzr (.gpr 0x5) 0xa false,
   .bCond .EQ 0x48,
   .addSubImm .W32 .SUBS .xzr (.gpr 0x5) 0xac false,
   .bCond .NE 0x14,
   .logicalImm .W32 .AND (.gpr 0x9) (.gpr 0x6) 0xf0000000f0,
   .addSubImm .W32 .SUBS .xzr (.gpr 0x9) 0x10 false,
   .bCond .EQ 0x34,
   .b 0x28,
   .addSubImm .W32 .SUBS .xzr (.gpr 0x5) 0xc0 false,
   .bCond .NE 0x10,
   .addSubImm .W32 .SUBS .xzr (.gpr 0x6) 0xa8 false,
   .bCond .EQ 0x20,
   .b 0x14,
   .addSubImm .W32 .SUBS .xzr (.gpr 0x5) 0xa9 false,
   .bCond .NE 0xc,
   .addSubImm .W32 .SUBS .xzr (.gpr 0x6) 0xfe false,
   .bCond .EQ 0xc,
   .moveWide .W64 .MOVZ (.gpr 0x0) 0x0 0,
   .ret (.gpr 0x1e),
   .moveWide .W64 .MOVZ (.gpr 0x0) 0x1 0,
   .ret (.gpr 0x1e)]

def program (base : Addr) : Program := Program.ofWords base Image.arm64 [] noSyscalls

def ImageLoaded (base : Addr) (memory : Memory) : Prop :=
  ∀ index : Fin 53,
    let pc := base + BitVec.ofNat 64 (4 * index.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = Image.arm64[index.val]!

def addressBytes (m : Memory) (endpoint : Addr) : AddressBytes :=
  ⟨m.read64 (endpoint + 16), m.read64 (endpoint + 24)⟩

structure Observation where
  pc : Addr
  instruction : Instr
  read : Option (Addr × Nat)
  deriving DecidableEq

def observe (s : State) (instruction : Instr) : Observation :=
  ⟨s.pc, instruction, match instruction with
    | .ldr _ width _ _ mode => some ((evalAddrMode s mode).1, width.bytes)
    | _ => none⟩

inductive Replay (base returnPC : Addr) : State → List Observation → State → Prop where
  | done (s : State) : Replay base returnPC s [] s
  | next {s final : State} {i : Instr} {trace : List Observation} :
      s.status = .Running → s.pc ≠ returnPC →
      (program base).fetchMem s.mem s.pc = some i →
      Replay base returnPC ((program base).evalInst i s) trace final →
      Replay base returnPC s (observe s i :: trace) final

abbrev Volatile (i : BitVec 5) : Prop := i.toNat ≤ 6 ∨ i = 9#5

def kept (s : State) : State :=
  { s with
    pc := 0
    pstate := default
    regs := ⟨fun i => if i.toNat ≤ 6 ∨ i = 9#5 then 0 else s.regs.read i⟩ }

end Discv5.IPLAN.ARM64
