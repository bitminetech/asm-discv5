import ImportedProofs.Discv5ChallengeNew.RISCV64.Calls
import ImportedProofs.Discv5RandomRISCV64.VirtualLocal

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Encoding Site)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64
  (TranslatedMemory VirtualState UserDecodeProfile VirtualData FetchAuthority WrapperFetchPermission NativeEffects fetchGranules)

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

structure LocalSite (base : Addr) (s : CPU) (site : Site) : Prop where
  member : site ∈ sites
  atPC : s.pc = base + BitVec.ofNat 64 site.offset
  even : s.pc.toNat % 2 = 0
  executable : WrapperFetchPermission s
  bits : instructionBits s.mem s.pc = site.encoding.fetchResult

theorem LocalSite.of_loaded {base : Addr} {s : CPU} {site : Site}
    (member : site ∈ sites) (location : s.pc = base + BitVec.ofNat 64 site.offset)
    (extent : base.toNat + 220 ≤ 2^64) (align : base.toNat % 4 = 0)
    (loaded : WrapperLoaded base s.mem) (exec : s.mem.canExec base 220 = true) :
    LocalSite base s site := by
  obtain ⟨even, executable⟩ := localFetchPermissions member location extent align loaded exec
  exact ⟨member, location, even, executable, by rw [location, fetchWord member loaded]; cases site.encoding <;> rfl⟩

theorem LocalSite.decode {base : Addr} {s : CPU} {site : Site} (atSite : LocalSite base s site)
    {m : RegisterMachine} (profile : UserDecodeProfile m) :
    decodeFetched m (instructionBits s.mem s.pc) =
      some (site.encoding.width, .ok site.instr m) := by
  rw [atSite.bits]
  have fromImage := decoded m (run_currentlyEnabled_zca m profile.misa) profile.landing atSite.member
  cases shape : site.encoding <;>
    simpa [shape, Encoding.width, Encoding.decode, Encoding.fetchResult, decodeFetched] using fromImage

theorem retire_local {base : Addr} {s : CPU} {site : Site} {op : Op}
    {layout : TranslatedMemory} {m : RegisterMachine}
    (atSite : LocalSite base s site) (projection : scalarOp site.instr = some op)
    (valid : validOperands op = true) (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (fetch : FetchAuthority layout m s)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance site.encoding.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance site.encoding.width).pc) s) :
    ∃ out, stepScalar.run m = .ok (some site.instr) out ∧
      VirtualState layout out ((⟨op, site.encoding.width⟩ : Instruction).step s) ∧
      SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  have loaded := Discv5.Reseed.RISCV64.fetchWrapper view profile fetch atSite.even atSite.executable
  obtain ⟨next, retired, mapped, stable, framed, effects⟩ :=
    Discv5.Reseed.RISCV64.projectedVirtual view projection valid atSite.even nextProfile data permissions
  exact ⟨next, stepScalar_of_fetch loaded (atSite.decode profile)
    (run_currentlyEnabled_zca m profile.misa) retired, mapped, stable, framed, effects⟩

theorem retire_auipc {base : Addr} {s : CPU} {site : Site} {imm : BitVec 20} {rd : Reg}
    {layout : TranslatedMemory} {m : RegisterMachine}
    (atSite : LocalSite base s site) (opcode : site.instr = .UTYPE (imm, .Regidx rd, .AUIPC))
    (view : VirtualState layout m s) (profile : UserDecodeProfile m) (fetch : FetchAuthority layout m s) :
    let value := s.pc + (imm ++ 0#12).signExtend 64
    ∃ out, stepScalar.run m = .ok (some site.instr) out ∧
      VirtualState layout out ((s.advance site.encoding.width).put rd value) ∧
      SystemRegistersAgree m out ∧ out.mem = m.mem ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  dsimp only
  let prepared := setNextPC m (s.advance site.encoding.width).pc
  have pc : prepared.regs.get? .PC = some s.pc := (view.regs.next _).pc
  have readPC : (get_arch_pc ()).run prepared = .ok s.pc prepared := by
    unfold get_arch_pc
    exact Discv5.RISCV64.LinuxRAM.run_read _ _ _ pc
  have ran : (executeSupported site.instr).run prepared =
      .ok (.Retire_Success ()) (writeGpr prepared rd (s.pc + (imm ++ 0#12).signExtend 64)) := by
    rw [opcode]
    simp only [executeSupported, executeScalar, Option.getD_some, execute_UTYPE, run_bind, run_pure, readPC,
      show sign_extend (m := 64) (imm +++ 0#12) = (imm ++ 0#12).signExtend 64 from rfl]
    rw [run_writeGpr]
    rfl
  obtain ⟨out, retired, regs, mem, stable, effects⟩ :=
    Discv5.Reseed.RISCV64.retireGprEffects m s view.regs site.encoding.width site.instr rd _ ran
  have loaded := Discv5.Reseed.RISCV64.fetchWrapper view profile fetch atSite.even atSite.executable
  refine ⟨out, stepScalar_of_fetch loaded (atSite.decode profile)
    (run_currentlyEnabled_zca m profile.misa) retired, ⟨regs, ?_⟩, stable, mem, RAMFrame.same mem, effects⟩
  intro byte visit
  rw [mem]
  exact view.ram byte visit

end Discv5.ChallengeNew.RISCV64
