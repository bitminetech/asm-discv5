import ImportedProofs.Discv5ChallengeNew.RISCV64.StoreDeployment

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.StoreBE.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "StoreMap" => Discv5.StoreBE.RISCV64.Placement
variable {store : StoreMap}

open Discv5.StoreBE.RISCV64 (output pointer inputValue count)

theorem store_output (state : VirtualState layout m current)
    (args : SequenceArgs linked s current (s.reg 11 + 127#64)) :
    output m = sequenceRegion s := by
  obtain ⟨dst, _, width, _⟩ := store_arguments state
  have size := width.trans (congrArg BitVec.toNat args.width)
  change (count m).toNat = 8 at size
  rw [output, dst, args.dst, size]
  rfl

theorem store_admission (entry : Entry layout ordinary p linked s initial)
    (platform : StorePlatform layout ordinary linked s initial store) (image : StoreImage linked s)
    (before : CallerState layout ordinary linked s initial m current)
    (args : SequenceArgs linked s current (s.reg 11 + 127#64)) :
    StoreGrant layout store (sequenceBase linked) m ∧
    (∀ peer : PeerWrite layout ordinary, StorePeerAuthority store (sequenceBase linked) m peer) := by
  have reg2 := before.native.regs.gprs 2
  have reg10 := before.native.regs.gprs 10
  have reg11 := before.native.regs.gprs 11
  have reg12 := before.native.regs.gprs 12
  have reg1 := before.native.regs.gprs 1
  change (m.regs.get? .x2).map id = some (current.reg 2#5) at reg2
  change (m.regs.get? .x10).map id = some (current.reg 10#5) at reg10
  change (m.regs.get? .x11).map id = some (current.reg 11#5) at reg11
  change (m.regs.get? .x12).map id = some (current.reg 12#5) at reg12
  change (m.regs.get? .x1).map id = some (current.reg 1#5) at reg1
  simp only [Option.map_id, id_eq] at reg2 reg10 reg11 reg12 reg1
  have shape := store_output before.native args
  have ret := (store_arguments before.native).2.2.2.trans args.link
  obtain ⟨fit, align, even, below, _⟩ := store_layout linked
  obtain ⟨valid, inside⟩ := sequence_region entry.slotFits
  have owned (a : Addr) (h : (output m).Contains a) : InLoans (writeLoans s) a :=
    ⟨slot s, by simp [writeLoans], inside a (shape ▸ h)⟩
  have callee : Discv5.StoreBE.RISCV64.Entry store (sequenceBase linked) m := by
    refine ⟨store_loaded entry platform image before, before.native.regs.pc.trans (congrArg some args.pc),
      ?_, ?_, ?_, ?_, ?_, fit, shape.symm ▸ valid, ?_, align,
      ⟨_, reg2.trans (congrArg some args.sp), (stack_geometry entry.stackDepth entry.stackAligned).2.2.1⟩,
      ?_, ?_, ?_, ?_⟩
    · simp only [pointer, reg10, Option.getD_some]
    · simp only [inputValue, reg11, Option.getD_some]
    · simp only [count, reg12, Option.getD_some]
    · simp only [Discv5.StoreBE.RISCV64.link, reg1, Option.getD_some]
    · rw [shape]
      exact Nat.le_refl 8
    · intro a code cell
      exact entry.separated a (owned a cell) (store_loan linked s code)
    · rw [ret]
      exact even
    · rw [ret]
      exact platform.executable
    · rw [ret]
      exact fun inside => Nat.not_lt_of_ge below inside.2
    · rw [shape]
      exact platform.ram _ before.system before.physical
  have grant := store_grant_from_caller entry platform.mapping callee owned
  exact ⟨grant, store_peer_from_caller entry grant (fun _ h => platform.backing ▸ h) owned⟩

end Discv5.ChallengeNew.RISCV64
