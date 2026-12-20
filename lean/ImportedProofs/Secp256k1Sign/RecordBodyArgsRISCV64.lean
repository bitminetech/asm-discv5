import ImportedProofs.Secp256k1Sign.RecordTransferRISCV64
import ImportedProofs.Secp256k1Sign.RecordBody

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

def bodyArgs : List Instruction :=
  [⟨.addi 11 2 112,2⟩,⟨.add 12 0 18,2⟩]

def bodyIndex : Envelope → Nat
  | .content => 42
  | .record => 66

def bodyStart : Envelope → Nat
  | .content => 0x7e
  | .record => 0xd0

def bodyBlock (l : LinkLayout) (kind : Envelope) := slice l (bodyIndex kind) 2

def bodyReady (s : CPU) := (bodyArgs).foldl (fun a i => i.step a) s

def bodyCall (l : LinkLayout) (kind : Envelope) (s : CPU) :=
  entryState kind.bodyEdge l (linkedAddress l) (bodyReady s)

theorem body_decode (l : LinkLayout) (kind : Envelope) :
    (bodyBlock l kind).map (fun site => aesInstruction (site.encoding.width, site.instr)) =
      (bodyArgs).map (some ∘ ordinary) ∧
      straight (bodyStart kind) (bodyBlock l kind) (bodyArgs) = true := by
  cases kind <;> cases l <;> exact ⟨rfl,rfl⟩

structure BodyArgs (l : LinkLayout) (kind : Envelope) (s t : CPU) : Prop where
  pc : t.pc = linkedAddress l + relative l kind.bodyEdge
  link : t.reg 1 = s.pc + 8
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  state : t.reg 9 = s.reg 9
  count : t.reg 18 = s.reg 18
  pointer : t.reg 10 = s.reg 10
  source : t.reg 11 = s.reg 2 + 112
  size : t.reg 12 = s.reg 18

theorem body_args (l : LinkLayout) (kind : Envelope) (s : CPU) :
    BodyArgs l kind s (bodyCall l kind s) := by
  cases kind <;> constructor <;> simp (config := {decide := true})
    [bodyCall,bodyReady,entryState,bodyArgs,Instruction.step,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

variable {l : LinkLayout} {kind : Envelope} {s t : CPU} {m : RegisterMachine}
    {layout : TranslatedMemory} {x : Input}

theorem body_path (code : CallerCode l s) (pc : s.pc = linkedAddress l + BitVec.ofNat 64 (bodyStart kind)) :
    LogicalLocalPath l (linkedAddress l) s (bodyBlock l kind) (bodyReady s) ∧
      (bodyReady s).pc = linkedAddress l + BitVec.ofNat 64 (callSite l kind.bodyEdge).offset := by
  obtain ⟨projection,linear⟩ := body_decode l kind
  constructor
  · apply straight_path code pc _ projection linear
    · cases kind <;> simp [Reseed.RISCV64.dataTrace,bodyArgs,Op.accesses]
    · intro site member
      exact List.mem_of_mem_drop (List.mem_of_mem_take member)
  change s.pc + 2 + 2 = _
  rw [pc,BitVec.add_assoc,BitVec.add_assoc]
  cases kind <;> rfl

theorem body_events (l : LinkLayout) (kind : Envelope) (pc : s.pc = t.pc) :
    wrapperObservations s (bodyBlock l kind) = wrapperObservations t (bodyBlock l kind) := by
  have projection := (body_decode l kind).1
  have widths : (bodyBlock l kind).map (·.encoding.width) = (bodyArgs).map (·.bytes) := by
    cases kind <;> cases l <;> rfl
  rw [scalar_observations s projection widths,scalar_observations t projection widths]
  cases kind <;> simp [scalarTrace,bodyArgs,Instruction.step,Op.accesses,CPU.advance,CPU.put,pc]

end Discv5.RecordBuild.RISCV64
