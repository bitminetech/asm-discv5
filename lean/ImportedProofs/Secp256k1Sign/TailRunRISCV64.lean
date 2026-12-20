import ImportedProofs.Secp256k1Sign.TailLoaderRISCV64

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite PeerPlatform SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported

def TailBlock (linked : LinkLayout) (s : CPU) :=
  statusSites linked (decide (s.reg 10#5 = 4#64)) ++ exitSuffix linked

theorem LogicalLocalPath.append {linked : LinkLayout} {base : Addr} {s middle out : CPU}
    {a b : List Discv5.LogDistance.RISCV64.Site}
    (first : LogicalLocalPath linked base s a middle)
    (last : LogicalLocalPath linked base middle b out) :
    LogicalLocalPath linked base s (a ++ b) out := by
  induction first with
  | nil => exact last
  | cons step _ ih => exact .cons step (ih last)

theorem tail_path {linked : LinkLayout} {base : Addr} {s : CPU} (pc : s.pc = base + 0x68#64)
    (statusGrants : FetchForBlock s (statusSites linked (decide (s.reg 10#5 = 4#64))))
    (exitGrants : FetchForBlock (translate s) (exitSuffix linked)) :
    LogicalLocalPath linked base s (TailBlock linked s) (exitState (translate s)) := by
  have atExit : (translate s).pc = base + 0x70#64 := by
    rw [(status_effect s).2.1,pc,BitVec.add_assoc]
    rfl
  exact (status_path linked base s pc statusGrants).append
    (exit_path linked base (translate s) atExit exitGrants)

theorem tail_run {linked : LinkLayout} {base : Addr} {s initial : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (pc : s.pc = base + 0x68#64)
    (statusGrants : FetchForBlock s (statusSites linked (decide (s.reg 10#5 = 4#64))))
    (exitGrants : FetchForBlock (translate s) (exitSuffix linked))
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = (TailBlock linked s).length) :
    let out := exitState (translate s)
    ∃ final,
      ScheduledLocal layout ordinary linked base m peers (TailBlock linked s)
        (wrapperObservations s (TailBlock linked s)) final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      Returned (translate s) out := by
  obtain ⟨final, ran, projected, stable, frame⟩ :=
    (tail_path pc statusGrants exitGrants).scheduled platform view system permissions metadata peers ticks
  exact ⟨final, ran, projected, stable, frame, exit_effect (translate s)⟩

end Discv5.IDSign.RISCV64
