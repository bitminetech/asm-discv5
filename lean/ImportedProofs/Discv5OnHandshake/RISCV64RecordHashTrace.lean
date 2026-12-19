import ImportedProofs.Discv5OnHandshake.RISCV64RecordHashSetup

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.ENRDecode.RISCV64 (Retired Quiet Covered retired_move)
open Discv5.IDVerify.RISCV64 (hashSetupSteps)

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

variable {linked : LinkedImage} {layout : TranslatedMemory} {ram : Addr → Prop}
  {s t : CPU} {m mid out : RegisterMachine} {base stop : Addr}
  {peers : List (Option (PeerWrite layout ram))} {es : List Access}
  {p : Discv5.Copy.RISCV64.Placement}

open Discv5.ENRDecode.RISCV64.HashCall (cost digestSteps)

private theorem fetch_seen (op : Crypto.Keccak256.RISCV64.Op) (s : CPU) :
    Access.fetch s.pc op.width ∈ op.observations s := by
  cases op <;> try exact List.mem_cons_self
  next item =>
    cases item <;> exact List.mem_cons_self

theorem VirtualKeccakTrace.retired {P : Addr → Prop} {sched : MemorySchedule P}
    {env : Nat → Option (PeerWrite layout ram)} {tick n : Nat}
    (run : VirtualKeccakTrace layout sched env tick n m s es out t)
    (idle : ∀ k, env k = none) (outside : ¬layout.observed stop) :
    Retired stop m n out := by
  induction run with
  | nil => exact .nil
  | @cons tick m peer _ _ s _ _ op _ _ view actual _ _ _ _ _ _ step _ _ _ grants _ ih =>
    rw [actual,idle] at step
    have code : Covered (· ≠ stop) (fetchGranules s.pc op.width) := by
      intro a ha j hj eq
      apply outside
      rw [← eq]
      exact Discv5.IDVerify.RISCV64.observation_within (grants a (List.mem_flatMap.mpr
        ⟨_,fetch_seen op (s.write (sched.advance tick s)),ha⟩)) j hj
    exact .cons (fun bad => code.pc (Option.some.inj (view.regs.pc.symm.trans bad))) step ih

theorem HashNativeRun.keccak_retired {schedule : HashSchedule layout ram linked s}
    (entry : NativeEntry layout ram p linked s m)
    (run : HashNativeRun layout ram linked s schedule m es out)
    (selected : s.reg 13 ≠ 0) (outside : ¬layout.observed stop)
    (safe : Covered (· ≠ stop) es)
    (setup : schedule.setup.QuietAt) (idle : ∀ k, schedule.keccak k = none)
    (finish : Quiet schedule.finish.restore) (ret : schedule.finish.ret = none) :
    Retired stop m (cost linked s) out := by
  cases run with
  | performed prefixRun child _ last =>
    obtain ⟨prior,lastPC⟩ := safe.split
    obtain ⟨prior,restore⟩ := prior.split
    obtain ⟨prior,_⟩ := prior.split
    have first := prefixRun.retired entry setup prior.split.1
    rw [show digestKind (s.reg 13) = .keccak from if_neg selected] at last
    cases child with
    | sha eq => exact (selected eq).elim
    | keccak k _ msg path _ _ _ _ _ =>
      have body := path.retired idle outside
      rw [KeccakVirtualCall.code,msg] at body
      cases last with
      | complete jump clear leave =>
        change _ = _ at jump
        cases jump
        have restored := clear.retired finish restore
        rw [schedule.finish.restoreLength] at restored
        have returned := leave.retired (by simpa only [Quiet,List.mem_singleton,forall_eq] using ret) lastPC
        exact ((first.append body).append restored).append returned

end Discv5.Hash.RISCV64
