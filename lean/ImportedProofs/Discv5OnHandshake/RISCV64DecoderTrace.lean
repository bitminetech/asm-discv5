import ImportedProofs.Discv5OnHandshake.RISCV64Comparability

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver p linked l code d' b' other} {j : Input} {e f : Event}


def DecoderReport (image : ENRDecode.RISCV64.LinkedImage) (i : Input)
    (s t : Machine) (e : Event) (log : ENRDecode.RISCV64.Trace) : Prop :=
  ∃ (x : ENRDecode.RISCV64.Lane image (recordList i) 10240) (v : CPU),
    x.start = s ∧ Nonempty (ENRDecode.RISCV64.Entry x) ∧ (∀ k, x.env k = none) ∧
    e = .decode log.steps ∧ x.Scheduled 0 log t v ∧ ENRDecode.RISCV64.Finished x t v

theorem decode_trace (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j)
    (seen : Both c c' i j (.child .decode) s s')
    (first : Audit c i (.child .decode) s e t) (second : Audit c' j (.child .decode) s' f t') :
    ∃ log, DecoderReport c.record i s t e log ∧ DecoderReport c'.record j s' t' f log := by
  have regs := same.decode _ _ seen
  have wire : recordList j = recordList i := by
    unfold recordList
    rw [same.visible.record (Classical.choice a.decoded) (Classical.choice b.decoded)]
  cases first with
  | decode x _ _ start entry zero _ idle path _ raw _ =>
  cases second with
  | decode y _ _ start' entry' zero' _ idle' path' _ raw' _ =>
    clear * - x y start start' entry entry' zero zero' idle idle' path path' raw raw' regs wire same
    unfold DecoderReport
    revert y start' entry' zero' idle' path' raw'
    rw [← same.deployment.record,wire]
    intro y entry' zero' idle' start' path' raw'
    obtain ⟨left⟩ := entry
    obtain ⟨right⟩ := entry'
    have gprs (r : Crypto.RISCV64.Reg) : x.s.reg r = y.s.reg r := by
      apply Option.some.inj
      rw [← left.view.regs.gprs r,← right.view.regs.gprs r]
      simp only [Crypto.RISCV64.SailPort.readGpr,start,start',regs]
    have eq : x.s.regs = y.s.regs := by
      apply Vector.ext
      intro n hn
      by_cases hz : n = 0
      · subst n
        exact zero.trans zero'.symm
      have index : (BitVec.ofNat 5 n).toNat = n := Nat.mod_eq_of_lt hn
      have ne : BitVec.ofNat 5 n ≠ 0 := by
        intro h
        rw [h] at index
        exact hz index.symm
      simpa only [CPU.reg,if_neg ne,index] using gprs (BitVec.ofNat 5 n)
    obtain ⟨log,z,w,n,m,_,one,f1,two,f2⟩ :=
      left.common_report right eq idle idle' raw raw' path.2.2.1 path'.2.2.1
    exact ⟨log,⟨x,z,start,⟨left⟩,idle,congrArg Event.decode n,one,f1⟩,
      ⟨y,w,start',⟨right⟩,idle',congrArg Event.decode m,two,f2⟩⟩

end Discv5.OnHandshake.RISCV64
