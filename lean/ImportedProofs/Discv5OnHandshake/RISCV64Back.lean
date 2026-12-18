import ImportedProofs.Discv5OnHandshake.RISCV64Call
import ImportedProofs.Discv5OnHandshake.RISCV64OpenSerial
import ImportedProofs.Discv5OnHandshake.OpenStable
import ImportedProofs.Discv5OnMessagePacket.RISCV64Projection

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout)
open OnMessagePacket (callSP resumeSP saveDepth resume_call)
open LogDistance.RISCV64 (Machine)
open Crypto.RISCV64.SailPort (readGpr)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

structure Back (s t : Machine) : Prop where
  pc : t.regs.get? .PC = s.regs.get? .x1
  sp : t.regs.get? .x2 = s.regs.get? .x2
  work : t.regs.get? .x26 = s.regs.get? .x26
  state : t.regs.get? .x19 = s.regs.get? .x19
  slot : t.regs.get? .x9 = s.regs.get? .x9
  key : t.regs.get? .x18 = s.regs.get? .x18
  flag : t.regs.get? .x21 = s.regs.get? .x21
  sender : t.regs.get? .x20 = s.regs.get? .x20

variable {s t : Machine} {l : Layout} {base : Word} {q : Pointers} {port : Port}

structure Resume (base : Word) (l : Layout) (q : Pointers) (port : Port) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC base (resumeSite port))
  sp : t.regs.get? .x2 = some (resumeSP l)
  ctx : Context q t

theorem Back.resume (abi : Back s t) (arch : l.isa = .riscv64)
    (entry : AtChild base l q port s) : Resume base l q port t := by
  refine ⟨abi.pc.trans entry.link,?_,
    ⟨⟨abi.work.trans entry.args.1.work,abi.state.trans entry.args.1.state,
      abi.slot.trans entry.args.1.slot,abi.key.trans entry.args.1.key,
      abi.flag.trans entry.args.1.flag⟩,abi.sender.trans entry.args.1.sender⟩⟩
  rw [abi.sp,entry.sp,(resume_call (l := l) (by rw [arch]; decide)).1]

theorem read1 (s : Machine) : readGpr s 1 = s.regs.get? .x1 := by
  change (s.regs.get? .x1).map id = _
  rw [Option.map_id]; rfl

theorem read2 (s : Machine) : readGpr s 2 = s.regs.get? .x2 := by
  change (s.regs.get? .x2).map id = _
  rw [Option.map_id]; rfl

theorem read26 (s : Machine) : readGpr s 26 = s.regs.get? .x26 := by
  change (s.regs.get? .x26).map id = _
  rw [Option.map_id]; rfl

theorem read19 (s : Machine) : readGpr s 19 = s.regs.get? .x19 := by
  change (s.regs.get? .x19).map id = _
  rw [Option.map_id]; rfl

theorem read9 (s : Machine) : readGpr s 9 = s.regs.get? .x9 := by
  change (s.regs.get? .x9).map id = _
  rw [Option.map_id]; rfl

theorem read18 (s : Machine) : readGpr s 18 = s.regs.get? .x18 := by
  change (s.regs.get? .x18).map id = _
  rw [Option.map_id]; rfl

theorem read21 (s : Machine) : readGpr s 21 = s.regs.get? .x21 := by
  change (s.regs.get? .x21).map id = _
  rw [Option.map_id]; rfl

theorem read20 (s : Machine) : readGpr s 20 = s.regs.get? .x20 := by
  change (s.regs.get? .x20).map id = _
  rw [Option.map_id]; rfl

theorem decrypt_back (abi : MessageDecrypt.RISCV64.MachineABI s t) : Back s t := by
  obtain ⟨pc,sp,saved,_⟩ := abi
  exact ⟨pc.trans (read1 s),(read2 t).symm.trans (sp.trans (read2 s)),
    (read26 t).symm.trans ((saved 11 (by decide)).trans (read26 s)),
    (read19 t).symm.trans ((saved 4 (by decide)).trans (read19 s)),
    (read9 t).symm.trans ((saved 2 (by decide)).trans (read9 s)),
    (read18 t).symm.trans ((saved 3 (by decide)).trans (read18 s)),
    (read21 t).symm.trans ((saved 6 (by decide)).trans (read21 s)),
    (read20 t).symm.trans ((saved 5 (by decide)).trans (read20 s))⟩

theorem projected_regs {p layout cpu}
    (proj : OnMessagePacket.RISCV64.Projection p l layout s cpu)
    (start : AtChild base l q port s) :
    cpu.pc = childPC base (targetChild port) ∧ cpu.reg 2 = callSP l ∧
      cpu.reg 1 = sitePC base (resumeSite port) := by
  have sp := proj.native.regs.gprs 2
  have ret := proj.native.regs.gprs 1
  rw [read2,start.sp] at sp
  rw [read1,start.link] at ret
  exact ⟨Option.some.inj (proj.native.regs.pc.symm.trans start.pc),
    Option.some.inj sp.symm,Option.some.inj ret.symm⟩

end Discv5.OnHandshake.RISCV64
