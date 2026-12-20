import ImportedProofs.Secp256k1Sign.RecordEnclosedRISCV64
import ImportedProofs.Secp256k1Sign.RecordFinishRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState applyHistory applyHistory_regs PeerWrite)
open Discv5.Copy.RISCV64 (Placement)

set_option maxRecDepth 42000
set_option maxHeartbeats 3500000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {s t u initial : CPU} {entered m n k : RegisterMachine} {x : Input} {sk : Vector UInt8 32}
    {i tick : Nat} {e : EntrySet.Entry} {part : Part} {plan : Policy layout p}

theorem InPlace.lift {ram : Addr → Prop} {peers : List (Option (PeerWrite layout ram))}
    (pre : RegistersAgree m s) (post : RegistersAgree (applyHistory peers n) t)
    (gp : n.regs.get? .x3 = m.regs.get? .x3) (tp : n.regs.get? .x4 = m.regs.get? .x4)
    (s8 : n.regs.get? .x24 = m.regs.get? .x24) (s9 : n.regs.get? .x25 = m.regs.get? .x25) :
    InPlace s t := by
  have reg (r : Reg) (eq : readGpr n r = readGpr m r) : t.reg r = s.reg r := by
    have h := post.gprs r
    have same : readGpr (applyHistory peers n) r = readGpr n r := by
      simp only [readGpr,applyHistory_regs]
    exact Option.some.inj (h.symm.trans (same.trans (eq.trans (pre.gprs r))))
  exact ⟨reg 3 (congrArg (Option.map id) gp),reg 4 (congrArg (Option.map id) tp),
    reg 24 (congrArg (Option.map id) s8),reg 25 (congrArg (Option.map id) s9)⟩

private theorem std_step (i : Instruction) (s : CPU) : (ordinary i).step s = i.step s := rfl

private theorem scale_step (s : CPU) : scale.step s =
    (s.advance 4).put 5 (BitVec.ofNat 64 ((s.reg 19).toNat * (s.reg 5).toNat)) := rfl

theorem InPlace.gate (s : CPU) : InPlace s (execute RISCV64.gate s) := by
  let u := loadCount.step s
  change InPlace s (if Branch.taken .geu (u.reg 19) (u.reg 5) then {u with pc := u.pc + 48} else u.advance 4)
  split <;> constructor <;> simp (config := {decide := true}) [u,loadCount,std_step,Instruction.step,CPU.reg,CPU.put,CPU.advance]

theorem InPlace.locate (s : CPU) : InPlace s (execute RISCV64.locate s) := by
  constructor <;> simp (config := {decide := true}) [execute,RISCV64.locate,tableAddress,current,
    stride,scale_step,std_step,Instruction.step,CPU.advance,CPU.put,CPU.reg]

theorem InPlace.advance (s : CPU) : InPlace s (execute RISCV64.advance s) := by
  constructor <;> simp (config := {decide := true}) [execute,RISCV64.advance,increment,back,std_step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance]

theorem FieldRun.registers {peers peer mid v trace}
    (h : FieldRun layout p l initial entered state work x sk i e part s m peers peer plan tick mid n v trace t) :
    InPlace s t := by
  have prep : InPlace s (fieldCall l part s) := by
    constructor <;> simp (config := {decide := true}) [fieldCall,entryState,prepared,args,Instruction.step,
      CPU.reg,CPU.put,CPU.advance]
  obtain ⟨last,done,rfl⟩ := h.serial
  have kept := done.restored.2.2.2.protectedRegisters
  exact prep.trans (InPlace.lift h.view.regs h.next.ready.view.regs (kept _ rfl) (kept _ rfl)
    (kept _ rfl) (kept _ rfl))

theorem Round.registers {events : RoundEvents}
    (h : Round layout p l initial entered state work x sk i e plan tick s m events t n) :
    InPlace s t := by
  cases h with
  | pair _ _ _ _ first second _ =>
    exact (InPlace.gate s).trans ((InPlace.locate _).trans
      (first.registers.trans (second.registers.trans (InPlace.advance _))))

theorem Rounds.registers {history : List RoundEvents}
    (h : Rounds layout p l initial entered state work x sk plan tick s m i history t n) :
    InPlace s t := by
  induction h with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ _ _ one ih => exact ih.trans one.registers

end Discv5.RecordBuild.RISCV64
