import ImportedProofs.Discv5SendMessage.RISCV64Publish
import Equal.Discv5RandomRISCV64
import ImportedProofs.Discv5PacketEncode.RISCV64CipherReplay

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.Random.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine}

open Crypto.RISCV64 (CPU)
open Discv5.PacketEncode.RISCV64 (translation read_word)
open Discv5.Reseed.RISCV64 (VirtualState)

theorem random_result {t : Machine} {cpu : CPU} {held owned : Address → Prop}
    {ordinary layout linked history events} {start : Word}
    (generator : Generator (ramView p s) l i start)
    (state : cpu.reg 10 = l.state)
    (present : ∀ k : Fin 32, held (l.seed.base + BitVec.ofNat 64 k.val))
    (cursor : ∀ k < 8, held (l.cursor.base + BitVec.ofNat 64 k))
    (actual : VirtualState (translation p held owned) s cpu)
    (grant : Boundary (translation p held owned) ordinary layout linked cpu s)
    (run : ExactRun (translation p held owned) ordinary layout linked cpu s history events t) :
    (ramView p t).read64 l.cursor.base = Random.Reference.finalCounter start (cpu.reg 12).toNat ∧
    PacketEncode.Bytes (ramView p t) (cpu.reg 11) (draw i start (cpu.reg 12).toNat).toList := by
  have result : NativeResult (translation p held owned) cpu t :=
    RISCV64.discv5_random.equal.reference _ _ _ _ _ _ _ _ _ grant run
  have seed : initialKey cpu = i.seed := by
    funext k
    unfold initialKey
    rw [state,BitVec.ofNat_add,← BitVec.add_assoc]
    exact (actual.ram _ (present k)).symm.trans (generator.seed k)
  have count : initialCounter cpu = start := by
    unfold initialCounter
    rw [state]
    have matchWord : (ramView p s).read64 l.cursor.base = cpu.mem.read64 l.cursor.base :=
      PacketEncode.read64_agrees (fun k h => actual.ram _ (cursor k h))
    exact matchWord.symm.trans generator.cursor
  constructor
  · apply read_word
    intro k hk
    have next := result.counter ⟨k,hk⟩
    rw [state,count] at next
    exact next
  · apply draw_bytes
    intro k hk
    have byte := result.output k hk
    rw [seed,count] at byte
    exact byte

end Discv5.SendMessage.RISCV64
