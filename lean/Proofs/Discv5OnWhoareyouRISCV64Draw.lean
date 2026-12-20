import Models.Discv5OnWhoareyou
import ImportedProofs.Discv5HashRISCV64.Image
import Proofs.Secp256k1PublicKey.RISCVEqual

namespace Discv5.OnWhoareyou.RISCV64
open Crypto.Secp256k1.PublicKey
open Crypto.Secp256k1.PublicKey.RISCV64
open Crypto.Baseline (CallAccess)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.MsgFinish.RISCV64 (scalarSite)
open Crypto.RISCV64
open Crypto.RISCV64.SailPort (scalarOp)

def site : Site := scalarSite 0x6a 0x18051a63 (.BTYPE (0x194,.Regidx 0,.Regidx 10,.BNE))
def test : Instruction := ⟨.branch .ne 10 0 0x194,4⟩

theorem projected : site.encoding.bytes = gate.toList.map UInt8.toBitVec ∧
    (scalarOp site.instr).map (fun op : Op => Instruction.mk op site.encoding.width) =
      some test := by decide +kernel

private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]


theorem decoded (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [site,scalarSite,Encoding.decode]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decode_register, landingPads, pause_enabled, ↓reduceIte]
  rfl

def checkDraw (s : CPU) := test.step s

theorem effect (s : CPU) (start : Addr) (pc : s.pc = start + 0x6a#64) :
    (checkDraw s).pc = start + (if s.reg 10#5 = 0#64 then 0x6e#64 else 0x1fe#64) ∧
    (checkDraw s).mem = s.mem := by
  by_cases h : s.reg 10#5 = 0#64 <;>
    simp [checkDraw,test,Instruction.step,Branch.taken,h,show s.reg 0#5 = 0#64 from rfl,
      CPU.advance,pc,BitVec.add_assoc]

theorem one_draw {base : BitVec 64} (c : SailCall base) (env : ContractEnvironment c)
    (start : BitVec 64) (link : c.cpu.reg 1#5 = start + 0x6a#64) :
    ∃ out events, specification.scheduled c env events out ∧
      events.length ≤ specification.stepBound c ∧ specification.result c out ∧
      (∀ e ∈ events, ∀ a ∈ specification.accesses e, CallAccess (specification.scope c) a) ∧
      (checkDraw out).pc =
        start + (if (ethlibDerive (inputValue c.cpu)).isSome then 0x6e#64 else 0x1fe#64) ∧
      (checkDraw out).mem = out.mem := by
  have complete : specification.Complete := secp256k1_public_key.equal.referenceAndSafety
  obtain ⟨out,events,run,bound,post,safe⟩ := complete c env
  have result : Result c out := post
  have done := effect out start (result.pc.trans link)
  refine ⟨out,events,run,bound,post,safe,?_,done.2⟩
  rw [done.1,result.status,← derive_eq_ethlib]
  change start + (if (if (derive (inputValue c.cpu)).isSome then 0#64 else 4#64) = 0#64 then 0x6e#64 else 0x1fe#64) = _
  cases derive (inputValue c.cpu) <;> rfl

end Discv5.OnWhoareyou.RISCV64
