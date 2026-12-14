import ImportedProofs.Discv5ChallengeNew.RISCV64.Timeline

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

def setupCode (block : List Site) (i : Fin 8) :=
  block.map (·.instr) ++ [(edge i).instr]

theorem CallerState.setupAt {t : CPU} {obs}
    (before : CallerState layout ordinary linked s initial m current)
    (entry : Entry layout ordinary p linked s initial)
    (block : List Site) (i : Fin 8)
    (path : LocalPath (wrappedAddress linked) current (block.map (·.instr)) obs t)
    (next : StageResources linked s t) (pc : t.pc = callPC linked i)
    (plan : Timeline layout ordinary) (start : Nat) :
    ∃ out, ExecutionAt plan (s.reg 1) start m (setupCode block i) out ∧
      CallerState layout ordinary linked s initial out (enteredState linked i t) ∧ NativeEffects m out := by
  obtain ⟨n, head, mid, eff⟩ := before.blockAt entry path next plan start
  obtain ⟨out, tail, state, eff'⟩ := mid.callAt entry i pc plan (start + (block.map (·.instr)).length)
  exact ⟨_, head.append tail, state, eff.trans eff'⟩

structure SearchInputs (linked : LinkedImage) (s t : CPU) : Prop where
  pc : t.pc = wrappedAddress linked + 162#64
  sp : t.reg 2 = frame s
  ctx : t.reg 26 = s.reg 10
  temp : t.reg 20 = s.reg 10 + 136#64
  nonce : t.reg 18 = s.reg 11 + 111#64

theorem start_search (entry : Entry layout ordinary p linked s initial)
    (before : CallerState layout ordinary linked s initial m current)
    (args : SearchInputs linked s current) (plan : Timeline layout ordinary) (start : Nat) :
    ∃ child, ExecutionAt plan (s.reg 1) start m (setupCode findBlock 6) child ∧
      CallerState layout ordinary linked s initial child (beforeSearch linked current) ∧
      FindArgs linked s (beforeSearch linked current) ∧
      (beforeSearch linked current).reg 18 = s.reg 11 + 111#64 ∧
      (beforeSearch linked current).mem = current.mem ∧ NativeEffects m child := by
  obtain ⟨path, pc, mem, actual, nonce⟩ := prepare_search entry before.resources args.pc args.sp args.ctx args.temp
  obtain ⟨child, run, state, eff⟩ := before.setupAt entry findBlock 6 path (before.resources.unchanged mem) pc plan start
  exact ⟨_, run, state, actual, nonce.trans args.nonce, (entered_arguments linked 6 _).2.2.2.trans mem, eff⟩

theorem preserved_nonce {child last : RegisterMachine} {t : CPU}
    (before : VirtualState layout child current) (after : VirtualState layout last t)
    (saved : ∀ i < 13, savedGpr last i = savedGpr child i) : t.reg 18 = current.reg 18 := by
  have left := before.regs.gprs 18
  have right := after.regs.gprs 18
  change (child.regs.get? .x18).map id = some (current.reg 18#5) at left
  change (last.regs.get? .x18).map id = some (t.reg 18#5) at right
  rw [show last.regs.get? .x18 = child.regs.get? .x18 from saved 3 (by decide), left] at right
  exact (Option.some.inj right).symm

def finishSearchCode (t : CPU) := lookupCode t ++ setupCode sequenceBlock 7

theorem end_search (entry : Entry layout ordinary p linked s initial)
    (align : (cpuRoot s).toNat % 8 = 0)
    (before : CallerState layout ordinary linked s initial m current)
    (pc : current.pc = wrappedAddress linked + 172#64)
    (result : current.reg 10 = ((selected s).map (cpuNode s)).getD 0#64)
    (sp : current.reg 2 = frame s) (nonce : current.reg 18 = s.reg 11 + 111#64)
    (plan : Timeline layout ordinary) (start : Nat) :
    ∃ out, ExecutionAt plan (s.reg 1) start m (finishSearchCode current) out ∧
      CallerState layout ordinary linked s initial out (beforeStore linked current) ∧
      SequenceArgs linked s (beforeStore linked current) (s.reg 11 + 127#64) ∧
      (beforeStore linked current).mem = current.mem ∧ NativeEffects m out := by
  obtain ⟨branch, value, ip, next⟩ := sequence_path entry align before.resources pc result
  obtain ⟨n, head, mid, first⟩ := before.blockAt entry branch next plan start
  obtain ⟨path, call, mem, args⟩ := prepare_store entry next ip
    ((lookup_saves current 2 (by decide) (by decide)).trans sp) value
  obtain ⟨out, tail, state, second⟩ := mid.setupAt entry sequenceBlock 7 path (next.unchanged mem) call plan
    (start + (lookupCode current).length)
  have dst : (lookupOut current).reg 18 + 16#64 = s.reg 11 + 127#64 := by
    rw [lookup_saves _ _ (by decide) (by decide), nonce, BitVec.add_assoc]
    rfl
  rw [dst] at args
  refine ⟨_, head.append tail, state, args, (entered_arguments linked 7 _).2.2.2.trans (mem.trans ?_),
    first.trans second⟩
  unfold lookupOut
  split <;> simp [branchInstruction, loadInstruction, Instruction.step, CPU.advance,
    memory_put] <;> split <;> rfl

end Discv5.ChallengeNew.RISCV64
