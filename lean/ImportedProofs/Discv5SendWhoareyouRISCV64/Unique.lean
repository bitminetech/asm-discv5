import ImportedProofs.Discv5SendWhoareyouRISCV64.UniqueLocal
import ImportedProofs.Discv5SendWhoareyouRISCV64.Public

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20 (atByte)
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendPacket.RISCV64 (Transcript TextLoan)
open Crypto.AES128CTR.RISCV64 (wrapperSuccessEvents)
open Discv5.Baseline (Region)

set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
attribute [local irreducible] Fragment.run Fragment.events Arm64.Memory.read64 Arm64.Memory.read8

variable {g : Program} {s t : CPU} {m n : RegisterMachine} {actual : Nat} {challenge : Challenge}

variable {plan : Schedule g} {k : RegisterMachine}

theorem LocalSteps.unique {f : Fragment} {a b : List (List Access)}
    (one : LocalSteps plan s f m n a) (two : LocalSteps plan s f m k b) : n = k ∧ a = b := by
  obtain ⟨_, left⟩ := one
  obtain ⟨_, right⟩ := two
  exact left.unique right

theorem Branch.unique {call : Callee} (one : Branch plan s call m n)
    (two : Branch plan s call m k) : n = k := by
  obtain ⟨_, left⟩ := one
  obtain ⟨_, right⟩ := two
  exact (ObservedPath.unique left right).1

theorem CopyPath.unique {seg : CopySegment} {a b : List Discv5.Copy.RISCV64.Access}
    (one : CopyPath plan s seg m n a) (two : CopyPath plan s seg m k b) : n = k ∧ a = b := by
  obtain ⟨_, _, _, _, _, _, _, x, rfl⟩ := one
  obtain ⟨_, _, _, _, _, _, _, y, rfl⟩ := two
  obtain ⟨rfl, same⟩ := Discv5.Copy.RISCV64.retires_first_unique x.retires y.retires x.returns
    y.returns x.first y.first
  exact ⟨rfl, same⟩

theorem FrontPath.unique {a b : FrontTrace} (one : FrontPath plan s m n a)
    (two : FrontPath plan s m k b) (ticks : a.mask.length = b.mask.length) : n = k ∧ a = b := by
  obtain ⟨_, _, _, _, _, _, setup, first, copied, args, second, aes⟩ := one
  obtain ⟨_, _, _, _, _, _, setup', first', copied', args', second', aes'⟩ := two
  obtain ⟨rfl, sameSetup⟩ := setup.unique setup'
  cases first.unique first'
  obtain ⟨rfl, sameCopy⟩ := copied.unique copied'
  obtain ⟨rfl, sameArgs⟩ := args.unique args'
  cases second.unique second'
  rw [ticks] at aes
  obtain ⟨final, sameAES⟩ := aes.unique aes'
  refine ⟨final, ?_⟩
  cases a; cases b
  exact FrontTrace.mk.injEq .. |>.mpr ⟨sameSetup, sameCopy, sameArgs, sameAES⟩

theorem MiddlePath.unique {a b : MiddleTrace} (one : MiddlePath plan s m n a)
    (two : MiddlePath plan s m k b) : n = k ∧ a = b := by
  obtain ⟨_, _, _, _, _, _, setup, first, iv, shift, second, masked, send⟩ := one
  obtain ⟨_, _, _, _, _, _, setup', first', iv', shift', second', masked', send'⟩ := two
  obtain ⟨rfl, sameSetup⟩ := setup.unique setup'
  cases first.unique first'
  obtain ⟨rfl, sameIV⟩ := iv.unique iv'
  obtain ⟨rfl, sameShift⟩ := shift.unique shift'
  cases second.unique second'
  obtain ⟨rfl, sameMask⟩ := masked.unique masked'
  obtain ⟨final, sameSend⟩ := send.unique send'
  refine ⟨final, ?_⟩
  cases a; cases b
  exact MiddleTrace.mk.injEq .. |>.mpr ⟨sameSetup, sameIV, sameShift, sameMask, sameSend⟩

theorem TailPath.unique {binary : Binary} {base : Addr} {layout : TranslatedMemory}
    {p : Placement} {peers : TailPeers layout p.ordinary}
    {j j' : instruction} {x y : Transcript} {ops ops' : List instruction} {a b : List (List Access)}
    (one : TailPath binary base layout p s actual peers m j x ops a n)
    (two : TailPath binary base layout p s actual peers m j' y ops' b k) :
    n = k ∧ x = y ∧ a = b := by
  obtain ⟨_, _, _, call, _, _, entry, _, _, _, done, rfl, _, _, restore⟩ := one
  obtain ⟨_, _, _, call', _, _, _, _, _, _, done', rfl, _, _, restore'⟩ := two
  cases (ObservedPath.unique call call').1
  obtain ⟨rfl, rfl⟩ := Discv5.SendPacket.RISCV64.Completed.unique
    RISCV64.discv5_action.equal entry done done'
  obtain ⟨same, events⟩ := restore.unique restore'
  exact ⟨same, rfl, events⟩

theorem Execution.unique {a b : Observation} (one : Execution plan s actual challenge m n a)
    (two : Execution plan s actual challenge m k b) : n = k ∧ a = b := by
  obtain ⟨_, _, _, _, h, ⟨_, site, count⟩, mid, tail⟩ := one
  obtain ⟨_, _, _, _, h', ⟨_, site', count'⟩, mid', tail'⟩ := two
  have ticks := count.trans ((congrArg List.length (site.same site' (.refl s))).trans count'.symm)
  obtain ⟨rfl, sameHead⟩ := h.unique h' ticks
  obtain ⟨rfl, samePacket⟩ := mid.unique mid'
  obtain ⟨final, sameQueue, sameReturn⟩ := tail.unique tail'
  refine ⟨final, ?_⟩
  cases a; cases b
  exact Observation.mk.injEq .. |>.mpr ⟨sameHead, samePacket, sameQueue, sameReturn⟩

end Discv5.SendWhoareyou.RISCV64
