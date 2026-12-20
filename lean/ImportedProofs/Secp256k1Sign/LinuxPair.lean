import ImportedProofs.Secp256k1Sign.LinuxTransfer
import ImportedProofs.Secp256k1Sign.KeepRISCV64

namespace Discv5.IDSign.RISCV64.Linux
open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.RISCV64.SailPort
open Discv5.Imported.Secp256k1Sign.Supplier (status)
open Crypto.Secp256k1.Sign.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.Secp256k1.PointAdd.RISCV64 (fieldImage)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)
set_option maxRecDepth 40000
set_option maxHeartbeats 5200000

variable {base : Addr} {layout : TranslatedMemory} {ordinary : Addr → Prop}

variable {scope : BorrowScope} {c : Nested base} {env : MemorySchedule scope.protected}

structure Context (c : Nested base) {scope : BorrowScope} (env : MemorySchedule scope.protected)
    (layout : TranslatedMemory) (ordinary : Addr → Prop) (m : RegisterMachine) where
  entered : RegisterMachine
  initial : CPU
  loan : Loan c scope
  placement : LinuxText base initial
  code : Live base c.cpu
  scheduleRights : ∀ n q, SamePermission q (q.write (env.advance n q))
  seen : ∀ a, layout.observed a → scope.protected a
  platform : PeerPlatform layout ordinary entered initial
  view : VirtualState layout m c.cpu
  system : SystemRegistersAgree entered m
  rights : SamePermission initial c.cpu
  metadata : RAMFrame ordinary entered m

def Retires {m : RegisterMachine} (ctx : Context c env layout ordinary m)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
    ∃ final asts, Trace base layout ordinary m peers events asts final ∧
      PeerLocalPath layout ordinary m peers asts final ∧
      asts.length = events.length ∧ asts.length ≤ instructionBudget base ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      SamePermission ctx.initial out

theorem Context.retired {m tick events out} (ctx : Context c env layout ordinary m)
    (scheduled : Scheduled c env tick events out) : Retires ctx events out := by
  intro peers ticks
  obtain ⟨final, asts, trace, after⟩ := retire ctx.loan scheduled.1 ctx.placement ctx.code
    ctx.scheduleRights ctx.seen ctx.platform ctx.view ctx.system ctx.rights ctx.metadata peers ticks
  exact ⟨final, asts, trace, trace.path, trace.length.1,
    Nat.le_trans (Nat.le_of_eq trace.length.1) scheduled.2.2.2.1, after⟩

/-- The two native runs use one access trace with freely chosen peer
    schedules. The instruction budget counts the retired Sail instructions. -/
theorem launch_linux_pair {linked : LinkLayout} {start : Address} {s t : CPU} {x y : Input}
    {d : Nested base} {one two : BorrowScope} {m n : RegisterMachine}
    {other : TranslatedMemory} {ram : Addr → Prop}
    {left : MemorySchedule one.protected} {right : MemorySchedule two.protected}
    (a : Launch linked start s x c) (b : Launch linked start t y d)
    (l : Context c left layout ordinary m) (r : Context d right other ram n)
    (k j : Nat) (stack : s.reg 2 = t.reg 2) (key : s.reg 9 = t.reg 9)
    (dst : s.reg 22 = t.reg 22)
    (release : status (reference x) = status (reference y)) :
    ∃ u v events, Scheduled c left k events u ∧ Scheduled d right j events v ∧
      Retires l events u ∧ Retires r events v ∧
      Resumed start s x c u ∧ Resumed start t y d v ∧ u.reg 10 = v.reg 10 := by
  obtain ⟨u, v, events, first, second, post⟩ :=
    launch_pair a b l.loan r.loan k j left right stack key dst release
  exact ⟨u, v, events, first, second, l.retired first, r.retired second, post⟩

end Discv5.IDSign.RISCV64.Linux
