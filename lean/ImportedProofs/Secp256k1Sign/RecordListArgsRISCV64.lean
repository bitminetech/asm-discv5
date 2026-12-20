import ImportedProofs.Secp256k1Sign.RecordListRISCV64
import ImportedProofs.Secp256k1Sign.RecordGuardTraceRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RLPHeader.RISCV64 (pointer inputValue tag)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

def listArgs : Envelope → List Instruction
  | .content => [⟨.addi 10 2 1520,4⟩,⟨.add 11 0 18,2⟩,⟨.addi 12 0 192,4⟩]
  | .record => [⟨.addi 10 2 1920,4⟩,⟨.addi 11 18 66,4⟩,⟨.addi 12 0 192,4⟩]

def listIndex : Envelope → Nat
  | .content => 38
  | .record => 59

def listStart : Envelope → Nat
  | .content => 0x70
  | .record => 0xb4

def listBlock (l : LinkLayout) (kind : Envelope) := slice l (listIndex kind) 3

def listReady (kind : Envelope) (s : CPU) := (listArgs kind).foldl (fun a i => i.step a) s

def listCall (l : LinkLayout) (kind : Envelope) (s : CPU) :=
  entryState kind.edge l (linkedAddress l) (listReady kind s)

theorem list_decode (l : LinkLayout) (kind : Envelope) :
    (listBlock l kind).map (fun site => aesInstruction (site.encoding.width, site.instr)) =
      (listArgs kind).map (some ∘ ordinary) ∧
      straight (listStart kind) (listBlock l kind) (listArgs kind) = true := by
  cases kind <;> cases l <;> exact ⟨rfl,rfl⟩

def listExtra : Envelope → BitVec 64
  | .content => 0
  | .record => 66

def listWidth : Envelope → BitVec 64
  | .content => 14
  | .record => 16

structure ListArgs (l : LinkLayout) (kind : Envelope) (s t : CPU) : Prop where
  pc : t.pc = linkedAddress l + relative l kind.edge
  link : t.reg 1 = s.pc + listWidth kind
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  state : t.reg 9 = s.reg 9
  count : t.reg 18 = s.reg 18
  pointer : t.reg 10 = kind.dest (s.reg 2 + 112)
  size : t.reg 11 = s.reg 18 + listExtra kind
  tag : t.reg 12 = 192

theorem list_args (l : LinkLayout) (kind : Envelope) (s : CPU) :
    ListArgs l kind s (listCall l kind s) := by
  cases kind <;> constructor <;> simp (config := {decide := true})
    [listCall,listReady,entryState,listArgs,Instruction.step,CPU.advance,CPU.put,CPU.reg,
      Envelope.dest,Envelope.offset,listExtra,listWidth,BitVec.add_assoc]

variable {l : LinkLayout} {kind : Envelope} {s t : CPU} {m : RegisterMachine}
    {layout : TranslatedMemory} {x : Input}

theorem ListArgs.position (a : ListArgs l kind s t) (view : VirtualState layout m t)
    (early : (payload x).length ≤ 233) (len : s.reg 18 = BitVec.ofNat 64 (payload x).length) :
    HeaderPosition kind (s.reg 2 + 112) x m := by
  have dst := view.regs.gprs 10
  have count := view.regs.gprs 11
  have base := view.regs.gprs 12
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl,Option.map_id,id_eq] at dst
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl,Option.map_id,id_eq] at count
  rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl,Option.map_id,id_eq] at base
  refine ⟨early,?_,?_,?_⟩
  · simp only [RLPHeader.RISCV64.pointer,dst,Option.getD_some,a.pointer]
  · simp only [inputValue,count,Option.getD_some,a.size,len]
    cases kind <;> simp [listExtra,Envelope.amount,BitVec.ofNat_add]
  · simp only [RLPHeader.RISCV64.tag,base,Option.getD_some,a.tag];rfl

theorem list_path (code : CallerCode l s) (pc : s.pc = linkedAddress l + BitVec.ofNat 64 (listStart kind)) :
    LogicalLocalPath l (linkedAddress l) s (listBlock l kind) (listReady kind s) ∧
      (listReady kind s).pc = linkedAddress l + BitVec.ofNat 64 (callSite l kind.edge).offset := by
  obtain ⟨projection,linear⟩ := list_decode l kind
  constructor
  · apply straight_path code pc _ projection linear
    · cases kind <;> simp [Reseed.RISCV64.dataTrace,listArgs,Op.accesses]
    · intro site member
      exact List.mem_of_mem_drop (List.mem_of_mem_take member)
  cases kind
  · change s.pc + 4 + 2 + 4 = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · change s.pc + 4 + 4 + 4 = _
    simp [pc,BitVec.add_assoc,listStart,Envelope.edge,callSite,MsgFinish.RISCV64.scalarSite]

theorem list_events (l : LinkLayout) (kind : Envelope) (pc : s.pc = t.pc) :
    wrapperObservations s (listBlock l kind) = wrapperObservations t (listBlock l kind) := by
  have projection := (list_decode l kind).1
  have widths : (listBlock l kind).map (·.encoding.width) = (listArgs kind).map (·.bytes) := by
    cases kind <;> cases l <;> rfl
  rw [scalar_observations s projection widths,scalar_observations t projection widths]
  cases kind <;> simp [scalarTrace,listArgs,Instruction.step,Op.accesses,CPU.advance,CPU.put,pc]

end Discv5.RecordBuild.RISCV64
