import ImportedProofs.Discv5SendWhoareyouRISCV64.Access
import ImportedProofs.Discv5SendWhoareyouRISCV64.Effects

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

structure Safe (g : Program) (s : CPU) (actual : Nat) (tr : Observation) : Prop where
  setup : SafeTrace g s actual tr.front.setup
  headerLink : SafeJump g .copyHeader
  header : SafeCopy g s .header tr.front.header
  arguments : SafeTrace g s actual tr.front.arguments
  ctrLink : SafeJump g .ctr
  ctr : SafeTrace g s actual tr.front.mask
  init : SafeTrace g s actual tr.middle.init
  ivLink : SafeJump g .copyIV
  iv : SafeCopy g s .iv tr.middle.iv
  shift : SafeTrace g s actual tr.middle.shift
  maskLink : SafeJump g .copyMasked
  mask : SafeCopy g s .masked tr.middle.ciphertext
  send : SafeTrace g s actual tr.middle.send
  queueLink : SafeJump g .sendPacket
  queue : ∃ child,
    Discv5.SendPacket.RISCV64.TraceGrants g.place child
      (Callee.sendPacket.target g.binary g.base) tr.queue ∧
    (∀ a, Discv5.SendPacket.RISCV64.CanRead g.place child a → Readable g s actual a) ∧
    (∀ a, Discv5.SendPacket.RISCV64.CanWrite g.place child a → Writable s actual a)
  leave : SafeTrace g s actual tr.leave

theorem Execution.safe {tr} (run : Execution plan s actual challenge m n tr)
    (pre : NativeEntry g s m actual challenge) (loan : Loan g s actual) :
    Safe g s actual tr := by
  obtain ⟨_, _, _, _, front, _, middle, tail⟩ := run
  obtain ⟨_, _, _, _, _, _, header, first, copy, prepare, second, aes⟩ := front
  obtain ⟨_, _, _, _, _, _, start, third, iv, shift, fourth, mask, send⟩ := middle
  obtain ⟨child, _, _, jump, _, _, entry, ptr, q, len, done, _, _, _, leave⟩ := tail
  have last : Branch plan s .sendPacket _ child := ⟨_, jump⟩
  have write (a : Addr) (hit : Discv5.SendPacket.RISCV64.CanWrite g.place child a) :
      Writable s actual a := by
    rcases hit with frame | queue
    · exact .inr (.inl (ptr.stack_inside pre.space.lower frame).1)
    · exact .inr (.inr (q.region ▸ queue))
  have grants := (RISCV64.discv5_send_packet.equal.memorySafety _ _ _ _ _ _ entry done).1
  refine ⟨header.safe loan, first.safe loan, copy.safe, prepare.safe loan, second.safe loan,
    aes.safe loan, start.safe loan, third.safe loan, iv.safe, shift.safe loan, fourth.safe loan,
    mask.safe, send.safe loan, last.safe loan, ⟨child, grants, ?_, write⟩, leave.safe loan⟩
  intro a hit
  rcases hit with read | own
  · rcases ptr.read_inside pre.space.ctx pre.space.record len read with ctx | record
    · exact .inl (.inl ctx)
    · exact .inr (.inl record)
  · exact .inl (write a own)

theorem Execution.challenge_unchanged {tr} (run : Execution plan s actual challenge m n tr)
    (pre : NativeEntry g s m actual challenge) (loan : Loan g s actual) :
    ∀ a, (challengeSlot s).Contains a →
      n.mem[(g.layout.backing a).toNat]? = m.mem[(g.layout.backing a).toNat]? :=
  fun a hit => run.protected_frame pre a (pre.space.seeRecord a hit) (loan.separated a hit)

end Discv5.SendWhoareyou.RISCV64
