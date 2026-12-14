import ImportedProofs.Discv5SendWhoareyouRISCV64.Bound
import ImportedProofs.Discv5SendWhoareyouRISCV64.Unique
import ImportedProofs.Discv5SendWhoareyouRISCV64.Safety
import ImportedProofs.Discv5SendWhoareyouRISCV64.Public

namespace Discv5.SendWhoareyou.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Baseline (Requirements Equal)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

structure Entry (g : Program) (s : CPU) (m : RegisterMachine) (actual : Nat) (c : Challenge) : Prop where
  native : NativeEntry g s m actual c
  loan : Loan g s actual

def requirements : Requirements where
  image := archiveBytes.map UInt8.ofBitVec
  reference := (∀ c : Challenge, c.packet.encode c.peer = .ok c.wireBytes) ∧
    (∀ cap used c, reference cap used c =
      Discv5.SendPacket.reference cap used c.destination c.padding c.wireBytes) ∧
    (∀ cap used c, reference cap used c = none ↔ cap - Action.bufferHeader - used < 120) ∧
    ∀ g s m actual c (plan : Schedule g) n tr,
      Entry g s m actual c → Execution plan s actual c m n tr → QueueResult g.place s actual c n
  abi := ∀ g s m actual c (plan : Schedule g) n tr,
    Entry g s m actual c → Execution plan s actual c m n tr → Restored m n ∧ SystemRegistersAgree m n
  memorySafety := (∀ g s m actual c (plan : Schedule g) n tr,
      Entry g s m actual c → Execution plan s actual c m n tr →
      Safe g s actual tr ∧ RAMFrame (MayChange plan s actual) m n ∧ RAMFrame g.place.ordinary m n) ∧
    ∀ g s m actual c n tr, Entry g s m actual c → Execution (serial g) s actual c m n tr →
      RAMFrame (writablePhysical g.layout s actual) m n
  termination := ∀ g s m actual c (plan : Schedule g), Entry g s m actual c →
    ∃ n tr, Execution plan s actual c m n tr ∧ tr.length ≤ stepBound ∧
      ∀ k other, Execution plan s actual c m k other → k = n ∧ other = tr
  concurrency := ∀ g s m actual c (plan : Schedule g), Entry g s m actual c →
    ∃ n tr, Execution plan s actual c m n tr ∧ QueueResult g.place s actual c n ∧
      Restored m n ∧ RAMFrame (MayChange plan s actual) m n
  publicTrace := ∀ g s t m n actual c d (left right : Schedule g) a b u v,
    Entry g s m actual c → Entry g t n actual d → SamePublic s t →
    Execution left s actual c m a u → Execution right t actual d n b v → u = v
  disclosure := ∀ g s m actual c (plan : Schedule g) n tr,
    Entry g s m actual c → Execution plan s actual c m n tr →
    QueueResult g.place s actual c n ∧ ∀ a, (challengeSlot s).Contains a →
      n.mem[(g.layout.backing a).toNat]? = m.mem[(g.layout.backing a).toNat]?
  timing := ∀ scalar copy queue g s t m n actual c d (left right : Schedule g) a b u v,
    Entry g s m actual c → Entry g t n actual d → SamePublic s t →
    Execution left s actual c m a u → Execution right t actual d n b v →
    u.cost scalar copy queue g.base = v.cost scalar copy queue g.base
  effects := ∀ g s m actual c (plan : Schedule g) n tr,
    Entry g s m actual c → Execution plan s actual c m n tr → NativeEffects m n

end Discv5.SendWhoareyou.RISCV64
