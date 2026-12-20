import ImportedProofs.Secp256k1Sign.RecordWindowRISCV64
import ImportedProofs.Secp256k1Sign.RecordStartRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RLPBytes.RISCV64 (inputValue source pointer)

set_option maxRecDepth 40000
set_option maxHeartbeats 2500000

def args (part : Part) : List Instruction :=
  [⟨.addi 11 20 (BitVec.ofNat 64 part.offset),4⟩,
   ⟨.load .byte 12 20 (BitVec.ofNat 64 part.metadata),4⟩]

def argIndex : Part → Nat
  | .key => 25
  | .value => 28

def argsBlock (l : LinkLayout) (part : Part) := ((sites l).drop (argIndex part)).take 2

def argsOffset : Part → Nat
  | .key => 0x42
  | .value => 0x4e

def prepared (part : Part) (s : CPU) := (args part).foldl (fun q op => op.step q) s

def fieldCall (l : LinkLayout) (part : Part) (s : CPU) :=
  entryState part.edge l (linkedAddress l) (prepared part s)

theorem args_decode (l : LinkLayout) (part : Part) :
    (argsBlock l part).map (fun site => aesInstruction (site.encoding.width, site.instr)) =
      (args part).map (some ∘ ordinary) ∧ straight (argsOffset part) (argsBlock l part) (args part) = true ∧
      argsOffset part + 8 = (callSite l part.edge).offset := by
  cases l <;> cases part <;> exact ⟨rfl,rfl,rfl⟩

theorem args_data (part : Part) (s : CPU) :
    Reseed.RISCV64.dataTrace (args part) s = [.read (part.sizeAddress (s.reg 20)) .byte] := by
  simp (config := {decide := true}) [Reseed.RISCV64.dataTrace,args,Instruction.step,Op.accesses,CPU.advance,
    CPU.put,CPU.reg,Part.sizeAddress]

theorem prepare_field {l : LinkLayout} {s : CPU} (part : Part)
    (load : CallerCode l s) (pc : s.pc = linkedAddress l + BitVec.ofNat 64 (argsOffset part))
    (read : (Access.read (part.sizeAddress (s.reg 20)) .byte).permitted s.mem = true) :
    LogicalLocalPath l (linkedAddress l) s (argsBlock l part) (prepared part s) ∧
    (prepared part s).pc = linkedAddress l + BitVec.ofNat 64 (callSite l part.edge).offset := by
  obtain ⟨proj,linear,off⟩ := args_decode l part
  constructor
  · apply straight_path load pc _ proj linear
    · rw [args_data]
      simpa using read
    · intro site member
      exact List.mem_of_mem_drop (List.mem_of_mem_take member)
  · rw [← off,BitVec.ofNat_add,← BitVec.add_assoc,← pc]
    change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl

structure FieldArgs (l : LinkLayout) (part : Part) (s t : CPU) : Prop where
  pc : t.pc = linkedAddress l + relative l part.edge
  link : t.reg 1 = s.pc + 12
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  state : t.reg 9 = s.reg 9
  index : t.reg 19 = s.reg 19
  slot : t.reg 20 = s.reg 20
  pointer : t.reg 10 = s.reg 10
  source : t.reg 11 = part.dataAddress (s.reg 20)
  size : t.reg 12 = (s.mem.read8 (part.sizeAddress (s.reg 20))).zeroExtend 64

theorem field_args (l : LinkLayout) (part : Part) (s : CPU) :
    FieldArgs l part s (fieldCall l part s) := by
  constructor <;> simp (config := {decide := true})
    [fieldCall,prepared,entryState,args,Width.load,Instruction.step,CPU.advance,CPU.put,CPU.reg,
      Part.dataAddress,Part.sizeAddress,BitVec.add_assoc]

theorem FieldArgs.position {l : LinkLayout} {part : Part} {s t : CPU} {m : RegisterMachine}
    {layout : TranslatedMemory} {state work x sk i e} (args : FieldArgs l part s t)
    (view : VirtualState layout m t)
    (table : StateInput s.mem state x sk) (it : Iteration x i e)
    (slot : s.reg 20 = location state i)
    (cursor : s.reg 10 = work + BitVec.ofNat 64 (part.prefix x i e).length)
    (prior : Buffer s.mem work (part.prefix x i e)) :
    FieldPosition state work x sk i e part m t.mem := by
  have dst := view.regs.gprs 10
  have src := view.regs.gprs 11
  have len := view.regs.gprs 12
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl, Option.map_id, id_eq] at dst
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl, Option.map_id, id_eq] at src
  rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl, Option.map_id, id_eq] at len
  rw [args.memory]
  refine ⟨table,it,?_,?_,?_,prior⟩
  · simp only [Discv5.RLPBytes.RISCV64.source,src,Option.getD_some,args.source,slot]
  · simp only [inputValue,len,Option.getD_some,args.size,slot,BitVec.zeroExtend,BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [Discv5.RLPBytes.RISCV64.pointer,dst,Option.getD_some,args.pointer,cursor]

end Discv5.RecordBuild.RISCV64
