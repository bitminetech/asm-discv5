import Proofs.Discv5IDVerifyRISCV64ExitPath
import Proofs.Discv5IDVerifyRISCV64Reference

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite PeerPlatform SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported

def TailBlock (linked : LinkLayout) (s : CPU) :=
  statusSites linked (decide (s.reg 10#5 = 0#64)) ++ exitSuffix linked

theorem LogicalLocalPath.append {linked : LinkLayout} {base : Addr} {s middle out : CPU}
    {a b : List Discv5.LogDistance.RISCV64.Site}
    (first : LogicalLocalPath linked base s a middle)
    (last : LogicalLocalPath linked base middle b out) :
    LogicalLocalPath linked base s (a ++ b) out := by
  induction first with
  | nil => exact last
  | cons step _ ih => exact .cons step (ih last)

theorem tail_path {linked : LinkLayout} {base : Addr} {s : CPU} (pc : s.pc = base + 0x74#64)
    (statusGrants : FetchForBlock s (statusSites linked (decide (s.reg 10#5 = 0#64))))
    (exitGrants : FetchForBlock (statusExit s) (exitSuffix linked)) :
    LogicalLocalPath linked base s (TailBlock linked s) (exitState (statusExit s)) := by
  have atExit : (statusExit s).pc = base + 0x78#64 := by
    rw [status_effect]
    simp [CPU.advance, CPU.put, pc, BitVec.add_assoc]
  exact (status_path linked base s pc statusGrants).append
    (exit_path linked base (statusExit s) atExit exitGrants)

theorem tail_run {linked : LinkLayout} {base : Addr} {s initial : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (pc : s.pc = base + 0x74#64)
    (statusGrants : FetchForBlock s (statusSites linked (decide (s.reg 10#5 = 0#64))))
    (exitGrants : FetchForBlock (statusExit s) (exitSuffix linked))
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = (TailBlock linked s).length) :
    let out := exitState (statusExit s)
    ∃ final,
      ScheduledLocal layout ordinary linked base m peers (TailBlock linked s)
        (wrapperObservations s (TailBlock linked s)) final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      Returned (statusExit s) out := by
  obtain ⟨final, ran, projected, stable, frame⟩ :=
    (tail_path pc statusGrants exitGrants).scheduled platform view system permissions metadata peers ticks
  exact ⟨final, ran, projected, stable, frame, exit_effect (statusExit s)⟩

theorem tail_reference {input : Input} {entry returned : CPU}
    (same : Secp256k1Verify.reference (Secp256k1Verify.RISCV64.nativeInput entry) = reference input)
    (native : Secp256k1Verify.RISCV64.UserResult entry returned) :
    let final := exitState (statusExit returned)
    final.reg 10 = BitVec.ofNat 64 (status (reference input)) ∧
    match reference input with
    | .invalidKey => ∀ p, (Secp256k1Verify.RISCV64.destination entry).Contains p →
        final.mem.read8 p = entry.mem.read8 p
    | .checked valid => final.mem.read64 (entry.reg 13) = if valid then 1#64 else 0#64 := by
  obtain ⟨_, status, memory⟩ := returned_reference same native
  have restored := exit_effect (statusExit returned)
  refine ⟨restored.status.trans status, ?_⟩
  rw [restored.memory]
  exact memory

end Discv5.IDVerify.RISCV64
