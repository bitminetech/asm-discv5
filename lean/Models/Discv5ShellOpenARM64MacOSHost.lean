import Proofs.Discv5ShellOpenARM64MacOSDecode
import Requirements.Discv5ShellNowARM64System

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)

def continuation (s : State) : Address := s.readReg64 .lr
def userProgram (base : Address) : Program := program base
def code (s : State) : Region := ⟨s.pc, 320⟩
def sockaddrCode (s : State) : Region := ⟨sockaddrBase s.pc, 164⟩
def endpointCode (s : State) : Region := ⟨endpointBase s.pc, 136⟩
def localBase (s : State) : Address := s.sp - 208
def frame (s : State) : Region := ⟨localBase s, 208⟩
def input (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def context (s : State) : Region := ⟨s.readReg64 .x1, 64⟩
def eventStorage (s : State) : Region := ⟨s.readReg64 .x2, 56⟩
def scratch (s : State) : Scratch := ⟨localBase s + 64, localBase s + 192, localBase s + 196⟩

/-- A single invocation has a stable thread, image slide and directory
of two-level libSystem exports. A slot initially points to the import
helper or to the matching export. -/
class Host where
  tls : Address
  exportPC : Operation → Address
  resolver : Address
  unresolved : Operation → Bool

abbrev Completion := Discv5.ShellNow.ARM64.System.Completion

structure Environment extends Exchange where
  volatile : Operation → Completion
  binding : Operation → Completion

variable [host : Host]

def slide (base addr : Address) := base + (addr - linkBase .pinned)
def stub (base : Address) (op : Operation) := slide base (route .pinned op).stub
def helper (base : Address) (op : Operation) := slide base (route .pinned op).helper
def pointer (base : Address) (op : Operation) := slide base (route .pinned op).slot
def resolverCode (base : Address) := slide base (common .pinned)
def resolverSlot (base : Address) := slide base (binder .pinned)
def key (base : Address) := slide base (cookie .pinned)
def initialTarget (base : Address) (op : Operation) :=
  if host.unresolved op then helper base op else host.exportPC op

def stubRegion (s : State) (op : Operation) : Region := ⟨stub s.pc op, 12⟩
def helperRegion (s : State) (op : Operation) : Region := ⟨helper s.pc op, 8⟩
def indexRegion (s : State) (op : Operation) : Region := ⟨helper s.pc op + 8, 4⟩
def pointerRegion (s : State) (op : Operation) : Region := ⟨pointer s.pc op, 8⟩
def resolverRegion (s : State) : Region := ⟨resolverCode s.pc, 24⟩
def binderRegion (s : State) : Region := ⟨resolverSlot s.pc, 8⟩
def loaderFrame (s : State) : Region := ⟨localBase s - 16, 16⟩
def errnoRegion : Region := ⟨host.tls, 4⟩

def executableRegions (s : State) : List Region :=
  [code s, sockaddrCode s, endpointCode s, resolverRegion s] ++
    imports.map (stubRegion s) ++ imports.map (helperRegion s)
def protectedData (s : State) : List Region :=
  [input s, binderRegion s] ++ imports.map (indexRegion s)
def readableRegions (s : State) : List Region :=
  [frame s, context s, errnoRegion, loaderFrame s] ++ protectedData s ++ imports.map (pointerRegion s)
def callerWrites (s : State) : List Region := [frame s, context s, eventStorage s]
def systemWrites (s : State) : List Region := [errnoRegion, loaderFrame s] ++ imports.map (pointerRegion s)
def writableRegions (s : State) := callerWrites s ++ systemWrites s

def Writable (s : State) (addr : Address) : Prop :=
  ∃ r ∈ writableRegions s, r.Contains addr

def InLoan (regions : List Region) (addr : Address) (size : Nat) : Prop :=
  ∀ j < size, ∃ r ∈ regions, r.Contains (addr + BitVec.ofNat 64 j)

def ReadLoan (owner s : State) (addr : Address) (size : Nat) : Prop :=
  InLoan (readableRegions owner) addr size ∧ s.mem.canRead addr size = true

def WriteLoan (owner s : State) (addr : Address) (size : Nat) : Prop :=
  InLoan (callerWrites owner) addr size ∧ s.mem.canWrite addr size = true

def UserLoan (owner s : State) (instr : Instr) : Prop :=
  match instr with
  | .ldr _ width _ _ mode => ReadLoan owner s (evalAddrMode s mode).1 width.bytes
  | .str width _ mode => WriteLoan owner s (evalAddrMode s mode).1 width.bytes
  | .ldp width _ _ _ mode => ReadLoan owner s (evalAddrMode s mode).1 (width.bits / 4)
  | .stp width _ _ mode => WriteLoan owner s (evalAddrMode s mode).1 (width.bits / 4)
  | _ => True

def SystemLoan (owner s : State) (addr : Address) (size : Nat) : Prop :=
  InLoan (systemWrites owner) addr size ∧ s.mem.canWrite addr size = true

def arguments (s : State) : Operation → Call
  | .socket => .socket ((s.readReg64 .x0).truncate 32) ((s.readReg64 .x1).truncate 32)
      ((s.readReg64 .x2).truncate 32)
  | .setOption => .setOption ((s.readReg64 .x0).truncate 32) ((s.readReg64 .x1).truncate 32)
      ((s.readReg64 .x2).truncate 32) (s.readReg64 (.gpr 3)) ((s.readReg64 (.gpr 4)).truncate 32)
      (s.mem.read32 (s.readReg64 (.gpr 3)))
  | .bind => .bind ((s.readReg64 .x0).truncate 32) (s.readReg64 .x1) ((s.readReg64 .x2).truncate 32)
      ((List.range ((s.readReg64 .x2).truncate 32).toNat).map fun i =>
        UInt8.ofBitVec (s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i)))
  | .name => .name ((s.readReg64 .x0).truncate 32) (s.readReg64 .x1) (s.readReg64 .x2)
      (s.mem.read32 (s.readReg64 .x2))
  | .errnoAddress => .errnoAddress
  | .close => .close ((s.readReg64 .x0).truncate 32)

def NativeLoan (owner s : State) : Operation → Prop
  | .setOption => ReadLoan owner s (s.readReg64 (.gpr 3)) 4
  | .bind => ReadLoan owner s (s.readReg64 .x1) ((s.readReg64 .x2).truncate 32).toNat
  | .name => WriteLoan owner s (s.readReg64 .x1) 128 ∧ ReadLoan owner s (s.readReg64 .x2) 4 ∧
      WriteLoan owner s (s.readReg64 .x2) 4
  | _ => True

def applyWrites (m : Memory) (edits : List (Address × UInt8)) : Memory :=
  edits.foldl (fun mem pair => mem.write8 pair.1 pair.2.toBitVec) m

def resultReg (c : Environment) (op : Operation) : Address :=
  let value := returned c.toExchange op
  if op = .errnoAddress then value
  else ((c.volatile op).scratch 0).extractLsb' 32 32 ++ value.truncate 32

def resume (c : Environment) (op : Operation) (s : State) : State :=
  let m := applyWrites s.mem (writes c.toExchange (arguments s op))
  let regs := { c.volatile op with value := resultReg c op }
  (regs.state s).setMem (m.write32 host.tls (errno c.toExchange op))

/-- The binder restores the incoming call's argument registers and LR,
consumes the two resolver words, and publishes the target in its slot. -/
def resolved (base : Address) (c : Environment) (op : Operation) (s : State) : State :=
  let regs := c.binding op
  {s with
    pc := host.exportPC op, sp := s.sp + 16
    mem := s.mem.write64 (pointer base op) (host.exportPC op)
    regs := ⟨fun i => if 8 ≤ i.toNat ∧ i.toNat < 18 then regs.scratch i else s.regs.read i⟩
    vregs := ⟨fun i => if 8 ≤ i.toNat ∧ i.toNat < 16 then
      (regs.vectors i).extractLsb' 64 64 ++ (s.vregs.read i).truncate 64 else regs.vectors i⟩
    pstate := regs.flags, fpsr := regs.fpsr}

def callSite : Operation → Slot
  | .errnoAddress => 8
  | .socket => 31
  | .setOption => 43
  | .bind => 52
  | .name => 59
  | .close => 68

def linkSlot : Operation → Slot
  | .errnoAddress => 9
  | .socket => 32
  | .setOption => 44
  | .bind => 53
  | .name => 60
  | .close => 69

omit host in
theorem imported (op : Operation) : op ∈ imports := by cases op <;> simp [imports]

end Discv5.ShellOpen.ARM64.MacOS
