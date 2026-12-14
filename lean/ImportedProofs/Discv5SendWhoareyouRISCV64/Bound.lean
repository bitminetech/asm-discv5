import ImportedProofs.Discv5SendWhoareyouRISCV64.PublicMask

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

open Crypto.AES128CTR.RISCV64
open Crypto.Poly1305.RISCV64 (PublicFlow)
open EthLibPacket.Networking.Discv5 (maskingKey)
variable {h k : CPU} {other : Challenge}

attribute [local irreducible] wrapperReady ctrXorStart wrapperSuccessEvents

def maskBudget : Nat := 55 + expandBudget + (79 + (344 + encrypt4Budget))

/-- The 47-byte header takes one CTR batch. The five JAL instructions
    and all nested children are included. -/
def stepBound : Nat := 34 + 331 + 4 + maskBudget + 12 + 114 + 2 + 331 + 2 + 18000 + 15 + 5

theorem HeaderSite.bound (site : HeaderSite g s h challenge) :
    (wrapperSuccessEvents (maskCPU g h)).length ≤ maskBudget := by
  let cpu := maskCPU g h
  let base := Callee.ctr.target g.binary g.base
  have loan := site.loan
  have encoded := site.encoded
  have regions := loan.regions
  have atPC := (ctr_resumes g.binary g.base (Fragment.mask.run h)).1
  have access := site.grants
  obtain ⟨_, bound, _⟩ := wrapper_success_replay_of_regions base cpu (maskingKey challenge.peer)
    (maskInput challenge) regions.entry regions.expand regions.capacity regions.outputWrite
    atPC loan.aligned loan.returnAligned encoded.room encoded.length encoded.key encoded.input
    access regions.xor loan.code loan.executable
  have setup := wrapper_ready_effect base cpu (maskingKey challenge.peer) atPC loan.aligned
    encoded.room access.setup encoded.key
  have helper := ctr_xor_entry_effect base (wrapperReady cpu) setup.pc access.helper.counter
  have count : ctrRemaining (ctrXorStart (wrapperReady cpu)) = 47 :=
    congrArg BitVec.toNat ((helper.count.trans setup.count).trans encoded.count)
  unfold wrapperXorBudget ctrBatches at bound
  rw [count, show (47 + 63) / 64 = 1 from rfl, Nat.mul_one] at bound
  exact bound

theorem copy_length (g : Program) (seg : CopySegment) (s : CPU) :
    (copyEvents g seg s).length = 7 * seg.bytes + 2 :=
  Discv5.Copy.RISCV64.publicTrace_length _ _ _ _

theorem TraceShape.length_bound {tr : Observation} (shape : TraceShape g s actual challenge tr) :
    tr.length ≤ stepBound := by
  obtain ⟨h, site, setup, head, args, mask⟩ := shape.header
  obtain ⟨_, _, _, _, _, _, _, _, _, init, iv, shift, cipher, send⟩ := shape.packet
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, leave⟩ := shape.tail
  have maskBound := site.bound
  have queueBound := shape.bound
  simp only [Observation.length, setup, head, args, mask, init, iv, shift, cipher, send, leave,
    event_count, copy_length, Fragment.count, CopySegment.bytes, stepBound]
  omega

end Discv5.SendWhoareyou.RISCV64
