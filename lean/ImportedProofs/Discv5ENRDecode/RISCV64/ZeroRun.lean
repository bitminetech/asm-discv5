import ImportedProofs.Discv5ENRDecode.RISCV64.ZeroEntry
import ImportedProofs.Discv5ReseedRISCV64.WholeSchedule

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Discv5.StoreBE.RISCV64 (Placement pointer link)
open Discv5.Zero.RISCV64 (Entry Completed count output publicTrace Kept Backing LinuxBoundary Granted)
open Discv5.SendWhoareyou.RISCV64 (ScheduledZero schedule_zero)

variable {layout : TranslatedMemory} {m out : RegisterMachine} {s initial : CPU}
  {linked : LinkedImage} {p : Placement} {ram : Addr → Prop}

def zeroTrace (linked : LinkedImage) (s : CPU) :=
  publicTrace (zeroAddress linked) (s.reg 10) (s.reg 11).toNat

def ZeroRun (layout : TranslatedMemory) (ram : Addr → Prop) (linked : LinkedImage) (s : CPU)
    (m : RegisterMachine) (peers : List (Option (PeerWrite layout ram))) (out : RegisterMachine) : Prop :=
  ∃ p serial, Entry p ram (zeroAddress linked) m ∧ VirtualState layout m s ∧
    Completed (zeroAddress linked) m serial (zeroTrace linked s) ∧
    (∀ a ∈ zeroTrace linked s, Granted p (zeroAddress linked) m a) ∧
    RAMFrame layout.owned m serial ∧ out = applyHistory peers.reverse serial ∧
    ScheduledZero layout ram (zeroAddress linked) (s.reg 1) m peers (zeroTrace linked s) out

theorem zero_schedule (call : AtZero linked initial s) (v : VirtualState layout m s)
    (lease : ZeroLease linked initial p) (geo : ZeroMap layout p (zeroAddress linked) s)
    (loaded : ZeroLoaded linked s.mem)
    (env : LinuxBoundary p ram m (zeroAddress linked))
    (peers : List (Option (PeerWrite layout ram))) (ticks : peers.length = 16042) :
    ∃ out, ZeroRun layout ram linked s m peers out ∧ VirtualState layout out (cleared s) ∧
      SystemRegistersAgree m out ∧ RAMFrame ram m out := by
  have entry := zero_entry call v lease geo loaded env
  obtain ⟨serial, events, done, steps, _⟩ :=
    _root_.RISCV64.discv5_zero.equal.termination _ _ _ _ entry
  obtain ⟨ptr, n, ra⟩ := zero_params v
  have trace : events = zeroTrace linked s := by
    rw [(zero_completion entry done).1, ptr, n]
    rfl
  subst events
  have countEq : peers.length = (zeroTrace linked s).length := by
    rw [steps, n, call.count]
    exact ticks
  have path := schedule_zero entry done (zero_peer v geo) peers [] countEq
  rw [List.append_nil, ra] at path
  obtain ⟨grants, frame, _⟩ := _root_.RISCV64.discv5_zero.equal.memorySafety _ _ _ _ _ _ entry done
  have kept := (_root_.RISCV64.discv5_zero.equal.abi _ _ _ _ _ _ entry done).1
  exact ⟨_, ⟨p, serial, entry, v, done, grants, zero_owned v entry done geo, rfl, path⟩,
    applyHistory_view peers.reverse (zero_view v entry done geo),
    (zero_sys kept).trans (applyHistory_system _ _), frame.trans (applyHistory_frame _ _)⟩

end Discv5.ENRDecode.RISCV64
