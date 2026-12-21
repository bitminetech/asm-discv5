import ImportedProofs.Secp256k1Sign.InitLimitsPathRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.RISCV64 (ordinary StepOp Follows AccessReady projectAt expectedAt execute)
open Discv5.Reseed.RISCV64 (step_preserves_permission)

set_option maxRecDepth 54000
set_option maxHeartbeats 6000000

variable {l : LinkLayout} {base : Addr} {s : CPU}

def operands (s : CPU) : Block → List Access
  | .args .stage => savedRegs.map fun (_,i) =>
      Access.write (frameSP s + BitVec.ofNat 64 (i*8)) .double
  | .args .identity => [Access.read (s.reg 9 + 72) .double,
      Access.write (s.reg 18 + 152) .double,Access.write (s.reg 18 + 160) .double]
  | .exit => savedRegs.map fun (_,i) =>
      Access.read (s.reg 2 + BitVec.ofNat 64 (i*8)) .double
  | _ => []

theorem operand_trace (b : Block) (s : CPU) :
    Reseed.RISCV64.dataTrace (localOps b) s = operands s b := by
  cases b <;> try rename_i e; cases e
  all_goals
    simp (config := {decide := true}) [localOps,operands,Reseed.RISCV64.dataTrace,
      prepare,saves,savedRegs,arguments,timers,keyArgs,copyArgs,decompressArgs,hashArgs,identityArgs,
      publicArgs,endpointArgs,buildArgs,publishArgs,clearArgs,status,keyTest,ok,exitOps,
      Instruction.step,Op.accesses,CPU.advance,CPU.put,CPU.reg,CPU.write,
      frameSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]

def Allowed (s : CPU) (b : Block) :=
  ∀ a ∈ operands s b, a.permitted s.mem = true

def runBlock (s : CPU) (c : Config) (r : Block) : CPU :=
  if r = .args .reseed then runOps s (limitOps (cap4 c) (cap6 c))
  else evalArgs (localOps r) s

variable {f : Frame} {p : LeafPlan f} {c : Config} {t : CPU}

def AccessAt (f : Frame) (s : CPU) (b : Block) : Prop :=
  if b = .args .reseed then LimitRights s.mem f.config f.stage else Allowed s b

theorem Located.pc {r : Block} (h : Located p t c s r) (used : r ≠ .rejectKey) :
    s.pc = f.base + BitVec.ofNat 64 (offset r) := by
  cases r with
  | args e =>
    cases e <;> simp only [Located] at h
    case stage =>
      obtain ⟨rfl,entry⟩ := h
      rw [← entry.matchFrame,offset,frame,BitVec.add_zero]
    case reseed => exact h.1.pc
    case identity => exact h.1.pc
    all_goals exact h.pc
  | call | ok => simp only [Located] at h;exact h.pc
  | rejectKey => contradiction
  | _ => exact h.1.pc

theorem Located.execute {r : Block} (h : Located p t c s r)
    (installed : Installed p.link f.base s) (grant : AccessAt f s r)
    (localOnly : r.edge = none) :
    LogicalLocalPath p.link f.base s (block p.link (cap4 c) (cap6 c) r) (runBlock s c r) := by
  by_cases skip : r = .rejectKey
  · subst r; exact .nil s
  have pc := h.pc skip
  by_cases flag : r = .args .reseed
  · subst r
    rw [runBlock,if_pos rfl,block]
    simp only [Located] at h
    rw [AccessAt,if_pos rfl] at grant
    have input := h.2
    rw [← h.1.config,← h.1.stage] at input grant
    exact limits_path installed pc input grant
  rw [runBlock,if_neg flag]
  by_cases clear : r = .args .clear
  · subst r;exact clear_path installed pc _ _
  have valid : standard r := by
    cases r with
    | args e => cases e <;> first | contradiction | rfl
    | call => contradiction
    | _ => rfl
  apply common_path _ _ r valid installed pc
  rw [operand_trace]
  rwa [AccessAt,if_neg flag] at grant

end Discv5.Init.RISCV64
